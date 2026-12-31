"""Exact distance heads for the reading layer (Qwen3 attention with QK-norm and rotary positions).

Design (the construction of paper 1's block kit, extended to 16 heads):
* The marker row has one anchor column (veto entry 0) holding 1.0 and zeros elsewhere; after RMSNorm its anchor entry is 32.
* Every key row is lamK * v (v = the certified veto).  Every ordinary token's key is then (k, ..., k) with k < 0, and QK-norm makes
  it exactly -1 in all 128 entries; the marker's own key is exactly 0.  This uses that identical weight rows give identical outputs
  inside one matrix product (a clause of the contract).
* Query rows read only the anchor.  Head j's score, as a function of the distance m >= 1 to the key, is a sum over the rotary pairs
  with amplitudes r_i and phases chosen so that it peaks at m = dists[j]; the lead of the peak over every other distance up to
  tmax (and over the marker's own score 0) is at least 200 after the contract's rotation error, so the softmax puts weight exactly
  1 on the token at distance dists[j] (exp(-200) is zero in float32).
"""
import math

import numpy as np

from bf16 import round_info, to_bf16, pow2_floor


def rope_freqs(theta, hd):
    """the rotary frequencies as the model computes them in float32: 1 / theta^(2i / hd)"""
    ex = np.arange(0, hd, 2).astype(np.float32) / np.float32(hd)
    return (np.float32(1.0) / np.power(np.float32(theta), ex)).astype(np.float32).astype(np.float64)


def softmax(x):
    z = x - x.max()
    e = np.exp(z)
    return e / e.sum()


def lp_profile(theta, tmax, iters=3000):
    """amplitudes r over the rotary pairs maximising g = min_{1<=m<=tmax} sum_i r_i (1 - cos(m theta_i)) (soft-min ascent, Adam)"""
    m = np.arange(1, tmax + 1, dtype=np.float64)
    C = 1 - np.cos(m[:, None] * theta[None, :])
    w = np.zeros(theta.size)
    mt = np.zeros_like(w)
    vt = np.zeros_like(w)
    for it in range(iters):
        fr = it / iters
        tau = 20 * (500 ** fr)
        lr = 0.05 * (1 - fr) + 0.002
        r = softmax(w)
        vals = C @ r
        p = softmax(-tau * vals)
        g_r = -(C.T @ p)
        g_w = r * (g_r - np.dot(r, g_r))
        mt = 0.9 * mt + 0.1 * g_w
        vt = 0.999 * vt + 0.001 * g_w * g_w
        mh = mt / (1 - 0.9 ** (it + 1))
        vh = vt / (1 - 0.999 ** (it + 1))
        w = w - lr * mh / (np.sqrt(vh) + 1e-8)
    r = softmax(w)
    r[r < 2e-3] = 0
    r = r / r.sum()
    return r, float((C @ r).min())


def distance_heads(v, anchor, dists, d=1024, H=16, G=8, hd=128, theta=1e6, eps=1e-6, tmax=40960, profile=None):
    """head j (j < len(dists) <= H) attends to the token at distance dists[j] before the marker.  Returns dict with Wq (H*hd x d),
    Wk (G*hd x d), qn, kn (float64, bf16-exact), the profile r, and per head: exact lead of the target over every other distance
    1..tmax, the lead after the contract's 3/256 rotation error (with the marker's own score 0 included), and the size sum|q k|."""
    assert len(dists) <= H
    mh = hd // 2
    za = 32.0
    th = rope_freqs(theta, hd)
    sumv = float(np.abs(v).sum())
    lamK = float(pow2_floor(2.0 ** 14 / sumv))
    Wq = np.zeros((H * hd, d))
    Wk = np.zeros((G * hd, d))
    Wk[:, :] = lamK * v[None, :].astype(np.float64)
    r, gap = profile if profile is not None else lp_profile(th, tmax)
    Khat = -np.ones(hd)
    dgrid = np.arange(0, tmax + 1, dtype=np.float64)
    ang = dgrid[:, None] * th[None, :]
    cosA, sinA = np.cos(ang), np.sin(ang)

    def profile_of(qv, kv):
        Qp = qv[:mh] + 1j * qv[mh:]
        Kp = kv[:mh] + 1j * kv[mh:]
        w_ = Qp * np.conj(Kp)
        s = (cosA @ w_.real - sinA @ w_.imag) / math.sqrt(hd)
        ea = 3 / 256 * (np.abs(qv[:mh]) + np.abs(qv[mh:])) + 2.0 ** -130
        eb = 3 / 256 * (np.abs(kv[:mh]) + np.abs(kv[mh:])) + 2.0 ** -130
        A_ = np.abs(Qp)
        Bm = np.abs(Kp)
        err = float((2 * (A_ * eb + ea * Bm + ea * eb)).sum()) / math.sqrt(hd)
        size = float(((A_ + math.sqrt(2) * ea) * (Bm + math.sqrt(2) * eb)).sum())
        return s, err, size

    qs = []
    for dj in dists:
        Qc = np.zeros(mh, dtype=np.complex128)
        for i in range(mh):
            if r[i] > 0:
                Qc[i] = -r[i] * np.exp(1j * (math.pi / 4 - dj * th[i]))
        q = np.zeros(hd)
        q[:mh] = Qc.real
        q[mh:] = Qc.imag
        q = to_bf16(q * (64.0 / float(np.abs(q).max())))
        for _ in range(60):                       # q / rms(q) must be safely rounded
            rq = math.sqrt(float((q * q).mean()) + eps)
            _, dist_ = round_info(q / rq)
            bad = (dist_ < 2.0 ** -14) & (q != 0)
            if not bool(bad.any()):
                break
            f0 = int(np.nonzero(bad)[0][0])
            q[f0] = float(to_bf16(np.array([float(q[f0]) * (1 + 2.0 ** -7)]))[0])
        qs.append(q)
    best = None
    for qe in range(0, 14):
        qnv = 2.0 ** qe
        rows = []
        ok = True
        for j, dj in enumerate(dists):
            q = qs[j]
            rq = math.sqrt(float((q * q).mean()) + eps)
            qh = round_info(q / rq)[0] * qnv
            s, err, size = profile_of(qh, Khat)
            others = np.concatenate([s[1:dj], s[dj + 1:]])
            lead = float(s[dj] - others.max())
            lead_c = min(lead - 2 * err, float(s[dj]) - err)
            if size > 4096 * math.sqrt(hd):
                ok = False
            rows.append(dict(head=j, dist=int(dj), lead_exact=lead, lead_contract=lead_c, size=size, err=err))
        if ok:
            best = (qnv, rows)
    qnv, rows = best
    for j in range(len(dists)):
        Wq[j * hd:(j + 1) * hd, anchor] = qs[j] / za
    return dict(Wq=Wq, Wk=Wk, qn=np.full(hd, qnv), kn=np.ones(hd), lamK=lamK, rows=rows, gap=gap, r=r, q=qs)


def score_bounds(qf, hd=128):
    """for a final query vector qf (keys -1 in every entry): the bound on the rotation error of one score (rope_ok: each rotated
    component within 3/256 (|x0| + |x1|) + 2^-130; Cauchy-Schwarz per rotary pair) and the size sum |q k| of attn_pick"""
    mh = hd // 2
    Qp = qf[:mh] + 1j * qf[mh:]
    A = np.abs(Qp)
    B = math.sqrt(2)
    ea = 3 / 256 * (np.abs(qf[:mh]) + np.abs(qf[mh:])) + 2.0 ** -130
    eb = 6 / 256 + 2.0 ** -130
    err = float((math.sqrt(2) * (A * eb + ea * B) + 2 * ea * eb).sum()) / math.sqrt(hd)
    size = float(((A + math.sqrt(2) * ea) * (B + math.sqrt(2) * eb)).sum())
    return err, size


def marker_fallback_heads(x, y, dists, L, theta=1e6, hd=128, eps=1e-6):
    """distance heads from ONE score profile f(k) = sum_i x_i cos(k th_i) + y_i sin(k th_i) (k = distance - d), shifted in phase per
    head.  Head d at the marker: if the token at distance d exists, it wins (lead >= 200 over every other distance up to L and over
    the marker's own score 0); if it does not exist, the marker itself wins (its score 0 leads every nearer token by >= 200), and the
    head copies the marker's value vector.  Returns q vectors (bf16, before QK-norm), the common qn, and every margin."""
    mh = hd // 2
    th = rope_freqs(theta, hd)
    x, y = np.asarray(x), np.asarray(y)
    qs = []
    for d in dists:
        w = math.sqrt(hd) * (x - 1j * y) * np.exp(-1j * d * th)
        Qp = w / (-1 + 1j)
        q = np.concatenate([Qp.real, Qp.imag])
        qs.append(to_bf16(q * (64.0 / float(np.abs(q).max()))))

    def normalised(q):
        return round_info(q / math.sqrt(float((q * q).mean()) + eps))[0]
    # the common qn: the largest bf16 number s with every head's size within 4096 sqrt(128) (the profile is the same up to phase)
    s = None
    for e in range(14, -1, -1):
        for mant in range(255, 127, -1):
            cand = mant * 2.0 ** (e - 7)
            if max(score_bounds(to_bf16(normalised(q) * cand), hd)[1] for q in qs) <= 4096 * math.sqrt(hd) * (1 - 2.0 ** -8):
                s = cand
                break
        if s:
            break
    # per head: q / rms(q) must be safely rounded (no midpoint within 2^-14), and no product with s may be an exact rounding tie
    # (a product of two bf16 numbers has at most 16 significant bits: it is a tie or at least about 2^-16 away from one); an entry
    # that violates either is moved by one unit in the last place, and the head is checked again
    finals = []
    for j in range(len(qs)):
        q = qs[j]
        for _ in range(500):
            rq = math.sqrt(float((q * q).mean()) + eps)
            _, dist_ = round_info(q / rq)
            h = round_info(q / rq)[0]
            bad = ((dist_ < 2.0 ** -14) | (round_info(h * s)[1] < 2.0 ** -30)) & (q != 0)
            if not bool(bad.any()):
                break
            f0 = int(np.nonzero(bad)[0][0])
            q[f0] = float(to_bf16(np.array([float(q[f0]) * (1 + 2.0 ** -7)]))[0])
        else:
            raise RuntimeError('head %d: no safely rounded query found' % j)
        qs[j] = q
        finals.append(to_bf16(normalised(q) * s))
    dgrid = np.arange(0, L + 1, dtype=np.float64)
    ang = dgrid[:, None] * th[None, :]
    cosA, sinA = np.cos(ang), np.sin(ang)
    Kp = (-1.0) * np.ones(mh) + 1j * (-1.0) * np.ones(mh)
    rows = []
    for j, d in enumerate(dists):
        f = finals[j]
        Qp = f[:mh] + 1j * f[mh:]
        w_ = Qp * np.conj(Kp)
        sc = (cosA @ w_.real - sinA @ w_.imag) / math.sqrt(hd)
        err, size = score_bounds(f, hd)
        others = np.concatenate([sc[1:d], sc[d + 1:]])
        lead_target = float(sc[d] - others.max()) - 2 * err
        lead_marker_beaten = float(sc[d]) - err
        lead_fallback = float(-(sc[1:d].max())) - err if d > 1 else float('inf')
        rows.append(dict(head=j, dist=int(d), lead_over_tokens=lead_target, lead_over_marker=lead_marker_beaten,
                         marker_lead_when_missing=lead_fallback, err=err, size=size))
    return dict(q=qs, qn=np.full(hd, s), rows=rows, L=L)


if __name__ == '__main__':
    import argparse
    import json
    import time
    ap = argparse.ArgumentParser()
    ap.add_argument('--veto', required=True)
    ap.add_argument('--dists', default='1-16')
    ap.add_argument('--tmax', type=int, default=40960)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    lo, hi = (int(x) for x in a.dists.split('-'))
    v = np.array([int(x) for x in open(a.veto).read().split()], dtype=np.int64)
    anchor = int(np.nonzero(v == 0)[0][0])
    t0 = time.time()
    att = distance_heads(v, anchor, list(range(lo, hi + 1)), tmax=a.tmax)
    print('profile gap %.4f; qn %g; lamK 2^%d; anchor column %d; %.0f s' % (att['gap'], att['qn'][0], math.log2(att['lamK']),
                                                                          anchor, time.time() - t0))
    for row in att['rows']:
        print('head %2d distance %2d: lead %.1f exact, %.1f after rotation error (err %.1f); size %.0f' % (
            row['head'], row['dist'], row['lead_exact'], row['lead_contract'], row['err'], row['size']))
    json.dump(dict(anchor=anchor, lamK=att['lamK'], qn=float(att['qn'][0]), gap=att['gap'], r=att['r'].tolist(),
                   q=[q.tolist() for q in att['q']], rows=att['rows'], tmax=a.tmax), open(a.out, 'w'))

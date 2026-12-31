"""Score profiles for distance heads that still copy one value exactly when their target position does not exist.

Head d at the marker of a text with T tokens before it (attn_pick of the second contract: the chosen score must lead every other
score, the marker's own exact 0 included, by 200 after the rotation error; err bounds the rotation error of one score):
  T >= d: the token at distance d wins:  s(d) >= s(m) + 200 + 2 err (every other m <= min(T, L)),  s(d) >= 200 + err;
  T <  d, fallback "marker":  the marker wins:  s(m) <= -(200 + err) for m <= d - 1;
  T <  d, fallback "near":    the token at distance 1 wins:  s(1) >= s(m) + 200 + 2 err (2 <= m <= d - 1),  s(1) >= 200 + err.
With s(m) = sum_i x_i cos(m theta_i) + y_i sin(m theta_i) over the 64 rotary pairs, the kit's error formula for keys -(1+i) per
pair gives err = sum_i 0.0331 |z_i| + 0.0337 max(|x_i|, |y_i|) and size = sum_i 11.58 |z_i| + 0.271 max(|x_i|, |y_i|) <= 46341,
z_i = x_i + i y_i; |z_i| is bounded linearly by a 16-gon (|z| <= r / cos(pi/16)).  The linear program maximises the margin M that
replaces 200.
"""
import math

import numpy as np
from scipy.optimize import linprog

K_POLY = 16
# err of one score, per pair: the rotated q and k differ from the exact rotations by vectors of length <= sqrt2 ea and sqrt2 eb
# (rope_ok bounds each of the two components), so by Cauchy-Schwarz the dot product of the pair moves by at most
# sqrt2 (A eb + ea B) + 2 ea eb (A = |Q_i|, B = |K_i| = sqrt2, ea = 3/256 (|Re Q_i| + |Im Q_i|), eb = 6/256), divided by sqrt(128).
CZ, CM = 0.02344, 0.02399            # err = sum CZ |z| + CM max(|x|, |y|)
if 'KIT_ERROR' in __import__('os').environ:
    CZ, CM = 0.0331, 0.0337          # the block kit's looser form 2 (A eb + ea B + ea eb)
SZ, SM = 11.58, 0.271                # size = sum SZ |z| + SM max(|x|, |y|)
SIZE_LIMIT = 4096 * math.sqrt(128)


def solve(theta, d, L, mode='marker', size_frac=0.99):
    n = theta.size
    ms = np.arange(1, L + 1, dtype=np.float64)
    Cs = np.cos(ms[:, None] * theta[None, :])
    Sn = np.sin(ms[:, None] * theta[None, :])
    # variables: x (n), y (n), r (n) >= |z| cos(pi/K), q (n) >= max(|x|, |y|), M
    nv = 4 * n + 1
    X, Y, R, Q, MI = 0, n, 2 * n, 3 * n, 4 * n
    kz = 1 / math.cos(math.pi / K_POLY)
    err = np.zeros(nv)
    err[R:R + n] = CZ * kz
    err[Q:Q + n] = CM
    siz = np.zeros(nv)
    siz[R:R + n] = SZ * kz
    siz[Q:Q + n] = SM

    def s(mi):
        r = np.zeros(nv)
        r[X:X + n] = Cs[mi]
        r[Y:Y + n] = Sn[mi]
        return r
    Mv = np.zeros(nv)
    Mv[MI] = 1
    rows = []
    sd = s(d - 1)
    rows.append(-sd + Mv + err)                                      # target beats the marker
    far = np.arange(d, L)                                            # distances d+1 .. L
    if far.size:
        B = np.zeros((far.size, nv))
        B[:, X:X + n] = Cs[far] - Cs[d - 1][None, :]
        B[:, Y:Y + n] = Sn[far] - Sn[d - 1][None, :]
        B += (Mv + 2 * err)[None, :]
    else:
        B = np.zeros((0, nv))
    near = []
    if mode == 'marker':
        for m in range(1, d):
            near.append(s(m - 1) + Mv + err)                          # the marker beats distance m
    else:
        if d > 1:
            s1 = s(0)
            near.append(-s1 + Mv + err)                               # distance 1 beats the marker
            near.append(s1 - sd + Mv + 2 * err)                       # target beats distance 1
            for m in range(2, d):
                near.append(s(m - 1) - s1 + Mv + 2 * err)             # distance 1 beats distance m
                near.append(s(m - 1) - sd + Mv + 2 * err)             # target beats distance m
    if mode == 'marker':
        for m in range(1, d):
            near.append(s(m - 1) - sd + Mv + 2 * err)                 # target beats distance m (implied, kept)
    absr = []
    for i in range(n):
        for k in range(K_POLY):
            ph = 2 * math.pi * k / K_POLY
            r = np.zeros(nv)
            r[X + i], r[Y + i], r[R + i] = math.cos(ph), math.sin(ph), -1
            absr.append(r)
        for sg in (1, -1):
            r = np.zeros(nv)
            r[X + i], r[Q + i] = sg, -1
            absr.append(r)
            r = np.zeros(nv)
            r[Y + i], r[Q + i] = sg, -1
            absr.append(r)
    A_ub = np.vstack([np.array(rows), B, np.array(near) if near else np.zeros((0, nv)), np.array(absr), siz[None, :]])
    b_ub = np.zeros(A_ub.shape[0])
    b_ub[-1] = size_frac * SIZE_LIMIT
    c = np.zeros(nv)
    c[MI] = -1
    bounds = [(None, None)] * (2 * n) + [(0, None)] * (2 * n) + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
    if res.status != 0:
        return None
    v = res.x
    return dict(x=v[X:X + n], y=v[Y:Y + n], M=float(v[MI]), err=float(err @ v), size=float(siz @ v))


def solve_shifted(theta, L, dmax=16, size_frac=0.99):
    """ONE profile f(k), k = m - d, for all heads d = 1..dmax at once (head d uses s_d(m) = f(m - d), which only shifts the phase
    of every rotary pair, so every head has the same pair magnitudes and therefore the same size and error):
      f(0) >= M + err;  f(k) <= -(M + err) for k = -(dmax-1) .. -1 (the marker beats the tokens nearer than a missing target);
      f(0) - f(k) >= M + 2 err for k = 1 .. L - 1 (the target beats every farther token)."""
    n = theta.size
    ks = np.concatenate([np.arange(-(dmax - 1), 0), np.arange(1, L)]).astype(np.float64)
    Cs = np.cos(ks[:, None] * theta[None, :])
    Sn = np.sin(ks[:, None] * theta[None, :])
    nv = 4 * n + 1
    X, Y, R, Q, MI = 0, n, 2 * n, 3 * n, 4 * n
    kz = 1 / math.cos(math.pi / K_POLY)
    err = np.zeros(nv)
    err[R:R + n] = CZ * kz
    err[Q:Q + n] = CM
    siz = np.zeros(nv)
    siz[R:R + n] = SZ * kz
    siz[Q:Q + n] = SM
    f0 = np.zeros(nv)
    f0[X:X + n] = 1.0                                  # f(0) = sum x_i
    Mv = np.zeros(nv)
    Mv[MI] = 1
    neg = ks < 0
    A1 = np.zeros((int(neg.sum()), nv))                # f(k) + M + err <= 0 for k < 0
    A1[:, X:X + n] = Cs[neg]
    A1[:, Y:Y + n] = Sn[neg]
    A1 += (Mv + err)[None, :]
    A2 = np.zeros((int((~neg).sum()), nv))             # f(k) - f(0) + M + 2 err <= 0 for k > 0
    A2[:, X:X + n] = Cs[~neg] - 1.0
    A2[:, Y:Y + n] = Sn[~neg]
    A2 += (Mv + 2 * err)[None, :]
    A0 = (-f0 + Mv + err)[None, :]                     # f(0) >= M + err
    absr = []
    for i in range(n):
        for k in range(K_POLY):
            ph = 2 * math.pi * k / K_POLY
            r = np.zeros(nv)
            r[X + i], r[Y + i], r[R + i] = math.cos(ph), math.sin(ph), -1
            absr.append(r)
        for sg in (1, -1):
            r = np.zeros(nv)
            r[X + i], r[Q + i] = sg, -1
            absr.append(r)
            r = np.zeros(nv)
            r[Y + i], r[Q + i] = sg, -1
            absr.append(r)
    A_ub = np.vstack([A0, A1, A2, np.array(absr), siz[None, :]])
    b_ub = np.zeros(A_ub.shape[0])
    b_ub[-1] = size_frac * SIZE_LIMIT
    c = np.zeros(nv)
    c[MI] = -1
    bounds = [(None, None)] * (2 * n) + [(0, None)] * (2 * n) + [(None, None)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
    if res.status != 0:
        return None
    v = res.x
    return dict(x=v[X:X + n], y=v[Y:Y + n], M=float(v[MI]), err=float(err @ v), size=float(siz @ v))


if __name__ == '__main__':
    import argparse
    import json
    import os
    import sys
    import time
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from read_heads import rope_freqs
    ap = argparse.ArgumentParser()
    ap.add_argument('--dists', default='2,8,16')
    ap.add_argument('--L', default='64,4096')
    ap.add_argument('--mode', default='marker')
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    th = rope_freqs(1e6, 128)
    out = {}
    if a.mode == 'shift':
        for L in [int(x) for x in a.L.split(',')]:
            t0 = time.time()
            r = solve_shifted(th, L)
            print('one shifted profile for d = 1..16, L %5d: margin M = %.1f (200 needed); err %.1f, size %.0f; %.1f s' % (
                L, r['M'], r['err'], r['size'], time.time() - t0), flush=True)
            out[str(L)] = {'x': r['x'].tolist(), 'y': r['y'].tolist(), 'M': r['M']}
        if a.out:
            json.dump(out, open(a.out, 'w'))
        sys.exit(0)
    for L in [int(x) for x in a.L.split(',')]:
        for d in [int(x) for x in a.dists.split(',')]:
            t0 = time.time()
            r = solve(th, d, L, a.mode)
            if r is None:
                print('mode %s d %2d L %d: LP failed' % (a.mode, d, L))
                continue
            print('mode %s d %2d L %5d: margin M = %.1f (200 needed); err %.1f, size %.0f; %.1f s' % (
                a.mode, d, L, r['M'], r['err'], r['size'], time.time() - t0), flush=True)
            out['%d_%d' % (d, L)] = {'x': r['x'].tolist(), 'y': r['y'].tolist(), 'M': r['M']}
    if a.out:
        json.dump(out, open(a.out, 'w'))

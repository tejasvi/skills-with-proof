"""Score margins of the reading layer's distance heads, computed from a layer-0 block file, under two bounds on the rotation error.

For every head of the file: the final query vector is reconstructed exactly as the network computes it (the query row times the
marker's normalised anchor entry 32, QK-norm: the bf16 rounding of q / rho_q, then times the gain qn, rounded), the keys of all
ordinary tokens are exactly -1 (lamK v rows, QK-norm of a constant vector), and the marker's own key is exactly 0.  The score at
distance m is s(m) = sum over the 64 rotary pairs of Re(Q_i conj(K_i) e^(i m theta_i)) / sqrt(128).  Margins (each needs >= 200 for
the contract's attn_pick clause, Kernel.Ok3.attn_pick in lean2/NetSem2/Contract3.lean):
  target over every other token:   s(d) - max_{m != d, 1 <= m <= L} s(m) - 2 err
  target over the marker:          s(d) - err
  marker over every nearer token, when the target lies before the start of the text:   min_{1 <= m < d} (0 - s(m)) - err
Two bounds on err, the rotation error of one score (rope_ok of the same structure bounds each rotated component by
ea_i = 3/256 (|x0| + |x1|) + 2^-130):
  lemma: sum_i [sqrt2 (A_i eb_i + ea_i B_i) + 2 ea_i eb_i] / sqrt(128)     (Cauchy-Schwarz on each 2-dimensional pair)
  kit:   sum_i 2 (A_i eb_i + ea_i B_i + ea_i eb_i) / sqrt(128)             (the block kit's form, sqrt2 looser)
with A_i = |Q_i|, B_i = |K_i| = sqrt2, eb_i = 6/256 + 2^-130.

make_attention_checked(layer0_path, lib_dir) = reading.make_attention after checking that every margin under the lemma is >= 200;
the returned function carries .margins (per head, both bounds) for the run record.
"""
import json
import math
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from bf16 import from_bits, round_info, to_bf16      # noqa: E402
from read_heads import rope_freqs                     # noqa: E402

HD = 128


def errors(qf):
    mh = HD // 2
    A = np.abs(qf[:mh] + 1j * qf[mh:])
    B = math.sqrt(2)
    ea = 3 / 256 * (np.abs(qf[:mh]) + np.abs(qf[mh:])) + 2.0 ** -130
    eb = 6 / 256 + 2.0 ** -130
    lemma = float((math.sqrt(2) * (A * eb + ea * B) + 2 * ea * eb).sum()) / math.sqrt(HD)
    kit = float((2 * (A * eb + ea * B + ea * eb)).sum()) / math.sqrt(HD)
    size = float(((A + math.sqrt(2) * ea) * (B + math.sqrt(2) * eb)).sum())
    return lemma, kit, size


def head_margins(layer0_path, lib_dir, eps=1e-6, theta=1e6):
    md = json.load(open(os.path.join(lib_dir, 'read_layer.json')))
    Bk = json.load(open(layer0_path))
    L = md['heads']['tmax']
    anchor = md['anchor']
    qn = from_bits(Bk['qn'])
    rows = {}
    for r in Bk['matrices']['q']:
        j, f = divmod(r['i'], HD)
        rows.setdefault(j, np.zeros(HD))
        assert len(r['rest']) == 1 and r['rest'][0][0] == anchor and r['veto_exp'] is None
        rows[j][f] = from_bits([r['rest'][0][1]])[0]
    th = rope_freqs(theta, HD)
    mh = HD // 2
    dgrid = np.arange(0, L + 1, dtype=np.float64)
    ang = dgrid[:, None] * th[None, :]
    cosA, sinA = np.cos(ang), np.sin(ang)
    Kp = -np.ones(mh) - 1j * np.ones(mh)
    out = []
    for j in sorted(rows):
        d = md['heads']['dists'][j]
        q = to_bf16(rows[j] * 32)                         # the query row times the marker's normalised anchor entry 32
        rq = math.sqrt(float((q * q).mean()) + eps)
        h, dist = round_info(q / rq)
        if bool(((dist < 2.0 ** -16) & (q != 0)).any()):
            raise ValueError('head %d: the normalised query is within 2^-16 of a rounding midpoint' % j)
        qf = to_bf16(h * qn)
        w_ = (qf[:mh] + 1j * qf[mh:]) * np.conj(Kp)
        sc = (cosA @ w_.real - sinA @ w_.imag) / math.sqrt(HD)
        e_lemma, e_kit, size = errors(qf)
        others = np.concatenate([sc[1:d], sc[d + 1:]]).max()
        near = sc[1:d].max() if d > 1 else -np.inf
        row = {'head': j, 'dist': d, 'size': size}
        for name, e in (('lemma', e_lemma), ('kit', e_kit)):
            row[name] = {'err': e, 'target_over_tokens': float(sc[d] - others - 2 * e), 'target_over_marker': float(sc[d] - e),
                         'marker_over_nearer_tokens': float(-near - e) if d > 1 else None}
        out.append(row)
    return {'L': L, 'heads': out}


def summary(m):
    lines = []
    for name in ('lemma', 'kit'):
        hs = m['heads']
        a = min(h[name]['target_over_tokens'] for h in hs)
        b = min(h[name]['target_over_marker'] for h in hs)
        cs = [h[name]['marker_over_nearer_tokens'] for h in hs if h[name]['marker_over_nearer_tokens'] is not None]
        c = ('%.1f' % min(cs)) if cs else 'not needed (only the head of place 1, which no text lacks)'
        lines.append('%s bound: target over every other token %.1f, over the marker %.1f, marker over nearer tokens when the target is '
                     'missing %s (200 needed); max err %.1f' % (name, a, b, c, max(h[name]['err'] for h in hs)))
    lines.append('coverage: texts of at most %d tokens (T <= Tmax, positions < Pmax, as in the contract); max size %.0f of 46341'
                 % (m['L'], max(h['size'] for h in m['heads'])))
    return lines


def make_attention_checked(layer0_path, lib_dir):
    import reading
    m = head_margins(layer0_path, lib_dir)
    for h in m['heads']:
        vals = [h['lemma']['target_over_tokens'], h['lemma']['target_over_marker']]
        if h['lemma']['marker_over_nearer_tokens'] is not None:
            vals.append(h['lemma']['marker_over_nearer_tokens'])
        if min(vals) < 200:
            raise reading.NotExact('head %d: a margin below 200 under the rotation lemma' % h['head'])
    fn = reading.make_attention(layer0_path, lib_dir)
    fn.margins = m
    fn.margins_summary = summary(m)
    return fn


if __name__ == '__main__':
    for line in summary(head_margins(sys.argv[1], sys.argv[2])):
        print(line)

"""Independent check of the "any other token" units, from the layer-0 file alone (not from the separator library):
for every unit whose gate reads an S column, reconstruct the value row that feeds that column, the o entry, and the gate weights;
then, for EVERY ordinary row t of the embedding table, bound the gate the network can compute when t sits at that place:
  value  S(t) in [S - E, S + E], E = (2^-7 + 2^-8 + 2^-40) P(t)  (one unit in the last place per stored entry, LinVal8, float64)
  then the bf16 rounding of the value and of the next norm: a further factor (1 + 2^-8) on the size;
  gate <= a0 * 32 + lam * 32 * 2^e * upper(S(t)) + 2^-8 (|a0| 32 + lam 32 2^e |S(t)|)   (LinVal8 of the gate row)
and report the largest such bound over all rows except the unit's own token (must be <= -128), and the exact gate of the own token
(must be 128).
  python3 check_any_gates.py EMBED LAYER0_FILE LIB_DIR
"""
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from bf16 import from_bits, round_info      # noqa: E402

V, D, EPS, HD = 151936, 1024, 1e-6, 128


def bf16_round32(x):
    b = x.astype(np.float32).view(np.uint32).astype(np.uint64)
    b = (b + 0x7FFF + ((b >> 16) & 1)) & 0xFFFF0000
    return b.astype(np.uint32).view(np.float32)


def main():
    embed, layer0, lib_dir = sys.argv[1:4]
    md = json.load(open(os.path.join(lib_dir, 'read_layer.json')))
    B = json.load(open(layer0))
    anchor, marker = md['anchor'], md['marker']
    vrow = {r['i']: r for r in B['matrices']['v']}
    orow = {r['i']: r for r in B['matrices']['o']}
    grow = {r['i']: r for r in B['matrices']['g']}
    raw = np.memmap(embed, dtype='<u2', mode='r', shape=(V, D))
    H = np.empty((V, D), dtype=np.float32)
    for r0 in range(0, V, 8192):
        x = (np.asarray(raw[r0:r0 + 8192]).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
        H[r0:r0 + 8192] = bf16_round32(x / np.sqrt((x * x).mean(1, keepdims=True) + EPS))
    cache = {}
    worst = None
    n = 0
    for u, g in grow.items():
        rest = {c: from_bits([b])[0] for c, b in g['rest']}
        sc = [c for c in rest if c != anchor]
        if len(sc) != 1:
            continue                                     # a renormalisation unit (gate from the anchor only)
        c = sc[0]
        a0 = rest.get(anchor, 0.0)
        lam = rest[c]
        o = orow[c]['rest']
        assert len(o) == 1
        (ci, ob), = o
        j, f = divmod(ci, HD)
        grp = j * B['G'] // B['H']
        vr = vrow[grp * HD + f]
        key = grp * HD + f
        if key not in cache:
            row = np.zeros(D)
            for cc, bb in vr['rest']:
                row[cc] = from_bits([bb])[0]
            S = np.empty(V)
            P = np.empty(V)
            for r0 in range(0, V, 8192):
                blk = H[r0:r0 + 8192].astype(np.float64)
                S[r0:r0 + 8192] = blk @ row
                P[r0:r0 + 8192] = np.abs(blk) @ np.abs(row)
            cache[key] = (row, S, P)
        row, S, P = cache[key]
        e2 = from_bits([ob])[0]                          # the o entry 2^e
        own = int(np.argmax(S))
        # exact gate of the own token: the value is the bf16 rounding of the exact sum (exact products, 24-bit sum)
        x = (np.asarray(raw[own]).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
        rnd, dist = round_info(x / math.sqrt(float((x * x).mean()) + EPS))
        cols = np.nonzero(row)[0]
        assert bool((dist[cols] > 2.0 ** -15).all())
        tot = sum(Fraction(float(row[cc])) * Fraction(float(rnd[cc])) for cc in cols)
        vr_, _ = round_info(np.array([float(tot)]))
        val = Fraction(float(vr_[0]))
        gate_own = Fraction(a0) * 32 + Fraction(lam) * 32 * Fraction(e2) * val
        up = (S + (2.0 ** -7 + 2.0 ** -8 + 2.0 ** -40) * P) * (1 + 2.0 ** -8)
        zs = 32 * e2 * up
        gate_up = a0 * 32 + lam * zs + 2.0 ** -8 * (abs(a0) * 32 + lam * np.abs(zs))
        gate_up[own] = -np.inf
        gate_up[marker] = -np.inf
        t = int(np.argmax(gate_up))
        n += 1
        if worst is None or gate_up[t] > worst[0]:
            worst = (float(gate_up[t]), u, own, t)
        if gate_own != 128 or gate_up[t] > -128:
            print('unit %d (token %d): own gate %s, largest foreign gate bound %.1f (row %d) FAILS' % (u, own, gate_own, gate_up[t], t))
    print('%s: %d separator units; own-token gates exactly 128; largest gate bound over all other rows %.1f (unit %d, token %d, '
          'row %d); needed <= -128: %s' % (os.path.basename(layer0), n, worst[0], worst[1], worst[2], worst[3],
                                          'OK' if worst[0] <= -128 else 'FAIL'))


if __name__ == '__main__':
    main()

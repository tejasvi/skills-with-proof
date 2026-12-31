"""Exact test of the 4B reading layer (reading_4b.py) on random texts with any tokens and earlier marks: for each of the 17 places,
the value vector of the token there is copied exactly (design A: the target leads every other position; a mark's values are 0),
every feature column holds 2^o h_t[c] (the stored normalised entry; an entry within 2^-16 of a rounding midpoint is carried as the
interval of its two neighbours), the next norm multiplies it by exactly 16, and every unit's gate sum is computed exactly (or bounded
for an interval): it must be exactly 128 for the token of its class and at most -128 otherwise, so the code column holds exactly
2^-14 for the class of the token at the place and exactly 0 for every other class.
  python3 test_reading_4b.py EMBED N
"""
import json
import math
import os
import random
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'compiler'))
from bf16 import round_info      # noqa: E402
import reading_4b as R4          # noqa: E402

V, MARK = 151936, 151669


def main():
    embed, n = sys.argv[1], int(sys.argv[2])
    R = R4.reading({}, {})
    md, vals, gates, names = R4.load()
    d = md['d']
    raw = np.memmap(embed, dtype='<u2', mode='r', shape=(V, d))
    an = Fraction(md['anchor_normalised'])
    o_of = {r['residual_column']: r['o_exp'] for r in vals['feature_columns']}
    src_of = {r['residual_column']: r['source_column'] for r in vals['feature_columns']}
    place_of = {r['residual_column']: r['place'] for r in vals['feature_columns']}
    anchors = set(md['anchors'])
    vocab = json.load(open(os.path.join(R4.LIB4B, 'classes.json'), encoding='utf-8'))
    tok = {c['text']: c['ids'][0] for c in vocab['classes'].values() if c.get('ids')}
    for r in json.load(open(os.path.join(R4.LIB4B, 'names_4b_table.json')))['names']:
        tok[r['text']] = r['token']
    cls_tok = {}
    for p, cp in R['codes'].items():
        for cls in cp['cols']:
            text = cls[5:] if cls.startswith('name_') else dict(R4.ALPHABET)[cls]
            cls_tok[(int(p), cls)] = tok[text]
    unit_of_col = {}
    for u in R['units']:
        (cc, _), = u['down'].items()
        unit_of_col[int(cc)] = u
    cache = {}

    def entries(t):
        if t not in cache:
            x = (np.asarray(raw[t]).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
            rnd, dist = round_info(x / math.sqrt(float((x * x).mean()) + 1e-6))
            cache[t] = (rnd, dist)
        return cache[t]
    rng = random.Random(20261231)
    alpha_toks = [tok[t] for _, t in R4.ALPHABET]
    name_toks = [tok[t] for t in names]
    bad = checks = 0
    for it in range(n):
        toks = [rng.randrange(0, 151643) for _ in range(17 + rng.randint(0, 8))]
        L = rng.randint(1, 15)
        op = [rng.choice(alpha_toks) if rng.random() < 0.8 else rng.randrange(0, 151643) for _ in range(L)]
        toks += [198] + op + [rng.choice(name_toks) if rng.random() < 0.8 else rng.randrange(0, 151643)]
        for _ in range(rng.randint(0, 2)):                       # earlier marks at reading places
            q = rng.randint(1, 17)
            if q < len(toks) - 17:
                toks[-q] = MARK
        for p in range(1, 18):
            t = toks[-p]
            for cls, cc in R['codes'][p]['cols'].items():
                u = unit_of_col[cc]
                lo = hi = Fraction(0)
                exact = True
                for c, wv in u['gate'].items():
                    c = int(c)
                    w = Fraction(*wv)
                    if c in anchors:
                        lo += w * an
                        hi += w * an
                        continue
                    assert place_of[c] == p
                    if t == MARK:
                        continue
                    rnd, dist = entries(t)
                    s = src_of[c]
                    hv = Fraction(float(rnd[s]))
                    z = an * Fraction(2) ** o_of[c] * hv
                    if dist[s] > 2.0 ** -16 + 2.0 ** -40:
                        lo += w * z
                        hi += w * z
                    else:
                        exact = False
                        ulp = Fraction(2) ** (math.floor(math.log2(abs(float(hv)))) - 7)
                        z1, z2 = an * Fraction(2) ** o_of[c] * (hv - ulp), an * Fraction(2) ** o_of[c] * (hv + ulp)
                        lo += min(w * z1, w * z2)
                        hi += max(w * z1, w * z2)
                own = (t == cls_tok[(p, cls)])
                checks += 1
                if own:
                    ok = exact and lo == 128
                else:
                    ok = hi <= -128
                if not ok:
                    bad += 1
                    if bad <= 5:
                        print('mismatch: text %d place %d class %s token %d: gate in [%s, %s]' % (it, p, cls, t, float(lo), float(hi)))
    print('%d random texts (any tokens, earlier marks): %d unit checks, %d mismatches' % (n, checks, bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

"""Exact integer features of a token alphabet (the construction of paper 1's block kit, as a library item built once per model).

A value dimension of the reading layer reads ONE column c of the normalised row with a power-of-two weight w_c, so its output
w_c * h[c] is exact.  For an alphabet (a known token set) we choose columns where every token's normalised entry is known exactly
(more than 2^-15 relative away from a bf16 rounding boundary, so every rounding the contract allows gives the same value) and spans
few binades.  Lattice reduction then finds short integer combinations A with  sum_c A_c * w_c * h_t[c] = U * f(t)  exactly for
every token t of the alphabet, for each target function f (for example the indicator of one token).  Every partial sum is a
multiple of U and the sum of absolute values stays below 2^24 U, so the sum is exact in float32 accumulation in any order.
"""
import os
import sys
import time

import numpy as np

from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'compiler'))


def lll_exact(Nm, f, K=2 ** 24, Lam=8):
    """short integer A with Nm A = f exactly (Nm: n x r integers, f: n integers); Kannan embedding + LLL (exact)."""
    n = len(Nm)
    r = len(Nm[0])
    rows = []
    for c in range(r):
        rows.append([1 if j == c else 0 for j in range(r)] + [K * int(Nm[i][c]) for i in range(n)] + [0])
    rows.append([0] * r + [-K * int(f[i]) for i in range(n)] + [Lam])
    M = DomainMatrix([[ZZ(x) for x in row] for row in rows], (r + 1, r + n + 1), ZZ)
    R = M.lll().to_Matrix()
    best = None
    for i in range(R.rows):
        row = [int(x) for x in R.row(i)]
        if any(row[r:r + n]) or abs(row[-1]) != Lam:
            continue
        sg = 1 if row[-1] == Lam else -1
        A = [sg * row[c] for c in range(r)]
        if [sum(int(Nm[i][c]) * A[c] for c in range(r)) for i in range(n)] != [int(x) for x in f]:
            continue
        l1 = sum(abs(x) for x in A)
        if best is None or l1 < best[0]:
            best = (l1, A)
    return best


def normalised_rows(E_rows, eps=1e-6):
    """exact normalised rows (float64) of float64 copies of stored bf16 rows"""
    x = np.asarray(E_rows, dtype=np.float64)
    return x / np.sqrt((x * x).mean(1, keepdims=True) + eps)[:, :]


def exact_features(hx, targets, anchor, max_spread=5, n_cand=None, exclude=()):
    """hx: exact normalised rows of the alphabet (n x d, float64); targets: dict name -> list of n integers.
    Returns dict(cols, units, Nm, A: name -> {col: int}, l1: name -> int, exact_sum: name -> largest sum_c |A_c| |Nm_tc|)."""
    from bf16 import round_info
    n, d = hx.shape
    rnd, dist = round_info(hx)
    safe = ((dist > 2.0 ** -15) & (hx != 0)).all(0)
    eh = np.floor(np.log2(np.where(rnd != 0, np.abs(rnd), 1.0)))
    spread = eh.max(0) - eh.min(0)
    minmag = np.abs(rnd).min(0)
    rr = n_cand or min(120, n + 85)
    reasons = []
    # column plans, tried in order until every target has a short exact combination with bf16 coefficients
    for spread_max, take in ((max_spread, 'top'), (max_spread + 1, 'top'), (max_spread + 2, 'top'), (max_spread + 1, 'odd'),
                             (max_spread + 2, 'even'), (max_spread + 3, 'top')):
        cand = [c for c in range(d) if safe[c] and spread[c] <= spread_max and c != anchor and c not in exclude]
        cand.sort(key=lambda c: (-minmag[c], c))
        if take == 'odd':
            cand = cand[1::2] + cand[0::2]
        elif take == 'even':
            cand = cand[0::2] + cand[1::2]
        pick = sorted(cand[:rr])
        if len(pick) < n + 10:
            reasons.append('spread %d: only %d usable columns for %d tokens' % (spread_max, len(pick), n))
            continue
        out = _solve(rnd, eh, pick, targets, n)
        if isinstance(out, str):
            reasons.append('spread %d %s: %s' % (spread_max, take, out))
            continue
        out['candidates'] = len(cand)
        out['plan'] = [spread_max, take]
        return out
    raise RuntimeError('; '.join(reasons))


def _bf16_int(a):
    a = abs(int(a))
    while a and a % 2 == 0:
        a //= 2
    return a < 256


def _solve(rnd, eh, pick, targets, n):
    units = {c: 2.0 ** (float(eh[:, c].min()) - 7) for c in pick}
    Nm = [[int(round(float(rnd[i, c]) / units[c])) for c in pick] for i in range(n)]
    for i in range(n):
        for j, c in enumerate(pick):
            assert Nm[i][j] * units[c] == rnd[i, c]
    out = dict(cols=pick, units=[units[c] for c in pick], Nm=Nm, A={}, l1={}, exact_sum={})
    for name, f in targets.items():
        s_ = None
        for lam in (8, 1, 64, 512, 4096):
            s_ = lll_exact(Nm, f, Lam=lam)
            if s_ and all(_bf16_int(x) for x in s_[1]):
                break
            s_ = None
        if not s_:
            return 'no exact combination with bf16 coefficients for target %s' % name
        A = s_[1]
        assert [sum(Nm[i][j] * A[j] for j in range(len(pick))) for i in range(n)] == [int(x) for x in f]
        es = max(sum(abs(Nm[i][j] * A[j]) for j in range(len(pick))) for i in range(n))
        if es >= 2 ** 24:
            return 'target %s: sum of absolute products %d not below 2^24' % (name, es)
        out['A'][name] = {pick[j]: A[j] for j in range(len(pick)) if A[j]}
        out['l1'][name] = s_[0]
        out['exact_sum'][name] = es
    return out


if __name__ == '__main__':
    import argparse
    import json
    ap = argparse.ArgumentParser()
    ap.add_argument('--embed', required=True)
    ap.add_argument('--tokenizer', required=True)
    ap.add_argument('--veto', required=True)
    ap.add_argument('--alphabet', required=True, help='characters of the alphabet; a token per character')
    ap.add_argument('--spread', type=int, default=5)
    ap.add_argument('--targets', default='indicators', help='indicators or index')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    V, d = 151936, 1024
    vocab = json.load(open(a.tokenizer, encoding='utf-8'))['model']['vocab']
    chars = list(a.alphabet.replace('SPACE', ' '))
    ids = [vocab['\u0120' if ch == ' ' else ch] for ch in chars]
    raw = np.memmap(a.embed, dtype='<u2', mode='r', shape=(V, d))
    E = (np.asarray(raw[ids]).astype(np.uint32) << 16).view(np.float32).astype(np.float64)
    hx = normalised_rows(E)
    v = np.array([int(x) for x in open(a.veto).read().split()])
    anchor = int(np.nonzero(v == 0)[0][0])
    n = len(ids)
    if a.targets == 'indicators':
        targets = {ch: [1 if j == i else 0 for j in range(n)] for i, ch in enumerate(chars)}
    else:
        targets = {'index': list(range(n))}
    t0 = time.time()
    F = exact_features(hx, targets, anchor, max_spread=a.spread)
    l1 = list(F['l1'].values())
    es = list(F['exact_sum'].values())
    print('alphabet of %d tokens: %d candidate columns, %d picked; targets %d; |A|_1 max %d mean %.0f; largest exact sum %d '
          '(limit 2^24 = %d); %.1f s' % (n, F['candidates'], len(F['cols']), len(targets), max(l1), sum(l1) / len(l1), max(es),
                                         2 ** 24, time.time() - t0))
    json.dump(dict(chars=chars, ids=ids, spread=a.spread, **{k: F[k] for k in ('cols', 'units', 'l1', 'exact_sum', 'candidates')},
                   A={k: {str(c): x for c, x in A.items()} for k, A in F['A'].items()}), open(a.out, 'w'))

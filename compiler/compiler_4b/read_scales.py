"""Scale of the class codes that the reading layer can write at the marker, and what a gate of the next MLP needs to read them.

The block check bounds every output row c of the attention: 10 * beta * L1(row) + 2^-50 <= thr_c / 1024 (beta = 2d times the
largest L1 norm of a value row).  With value dims w_f * h[c_f] and an output row 2^e * A (integers A), the code written at the
marker is 2^e * U * k for a token of code k, so the largest code step is 2^e * U with 2^e = pow2_floor((thr_c / 1024 - 2^-50) /
(10 * beta * |A|_1)).  After the next RMSNorm (the marker row holds 1.0 in the anchor column and tiny entries elsewhere) the step is
32 times larger.  A gate of the next MLP reads code columns c (veto entry 0) through the part of its row outside the veto; the block
check requires 200 + 2 d B <= 2^k Kv for the L1 norm B of that part, and 2^k sum|v| + B <= 2^83.
"""
import argparse
import json
import math


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--stats', required=True, help='table statistics (thr of the veto-zero columns)')
    ap.add_argument('--features', required=True, help='exact features of an alphabet')
    ap.add_argument('--target', default=None, help='target whose |A|_1 is used (default: the largest)')
    ap.add_argument('--K', type=int, default=10, help='classes per place for a pair gate S = K k_p + k_q')
    ap.add_argument('--n', type=int, default=16)
    ap.add_argument('--sumv', type=float, default=137200)
    ap.add_argument('--kv', type=float, default=27733.2)
    a = ap.parse_args()
    S = json.load(open(a.stats))
    F = json.load(open(a.features))
    U = 2.0 ** -30
    w = [U / u for u in F['units']]
    beta = 2 * 1024 * max(w)
    l1 = F['l1'][a.target] if a.target else max(F['l1'].values())
    kmax = math.floor(math.log2(2.0 ** 83 / (a.sumv + a.kv / 2048)))
    Bmax = (2.0 ** kmax * a.kv - 200) / 2048
    print('alphabet %d tokens, %d feature columns; |A|_1 = %d; beta = 2^%.1f; gate exponent k <= %d, so B <= 2^%.2f' % (
        len(F['ids']), len(F['cols']), l1, math.log2(beta), kmax, math.log2(Bmax)))
    rows = []
    for c, thr in S['veto_zero_columns_by_thr'][:a.n]:
        room = thr / 1024 - 2.0 ** -50
        e = math.floor(math.log2(room / (10 * beta * l1)))
        step = 2.0 ** e * U
        z = 32 * step
        alpha = 2.0 ** 7 / z
        rows.append((c, thr, step, z, alpha))
        print('column %4d thr %.3g: code step 2^%.0f at the marker, 2^%.0f after RMSNorm; gate weight for 2^7 per step 2^%.0f' % (
            c, thr, math.log2(step), math.log2(z), math.log2(alpha)))
    worst = max(r[4] for r in rows)
    B = worst * (a.K + 1)
    print('pair gate S = %d k_p + k_q on the worst two of these columns: B = 2^%.1f (limit 2^%.2f): %s' % (
        a.K, math.log2(B), math.log2(Bmax), 'fits' if B <= Bmax else 'DOES NOT FIT'))


if __name__ == '__main__':
    main()

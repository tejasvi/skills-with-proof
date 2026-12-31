#!/usr/bin/env python3
"""Self test of the unit format: the MLP of an existing block file is written as units ({gate, up, down} with exact
[num, den] values), turned back into rows by the driver, and must give the same rows and pass the block checker.
Also: a unit with a gate entry on a veto column, a nonzero gate without a veto part, and an inexact value must be refused.

  python3 -I test_units.py LIBRARY_DIR CHECKER BLOCK_JSON WORK_DIR
"""
import json, os, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kit, compile as C


def frac(b):
    x = kit.value(b)
    return [x.numerator, x.denominator]


def main():
    lib, checker, block, work = sys.argv[1:5]
    cert = os.path.join(lib, 'cert')
    m = kit.Model(cert)
    J = json.load(open(block))
    M = J['matrices']
    g = {r['i']: r for r in M['g']}
    u = {r['i']: r for r in M['u']}
    down = {}
    for r in M['dn']:
        for c, b in r['rest']:
            down.setdefault(int(c), {})[r['i']] = b
    n_units = max(list(g) + list(u) + list(down)) + 1
    units = []
    for j in range(n_units):
        un = {'gate': {c: frac(b) for c, b in g[j]['rest']} if j in g else {},
              'up': {c: frac(b) for c, b in u[j]['rest']} if j in u else {},
              'down': {ch: frac(b) for ch, b in down.get(j, {}).items()}}
        if j in g and g[j]['veto_exp'] is not None:
            un['veto_exp'] = g[j]['veto_exp']
        units.append(un)
    L = kit.Layer(m, 0)
    for nm in ('q', 'k', 'v', 'o'):
        for r in M[nm]:
            L.set_row(nm, r['i'], {c: b for c, b in r['rest']}, r['veto_exp'])
    L.need_beta(Fraction(*J['beta']))
    L.set_qk_norm(J['qn'], J['kn'])
    C.apply_units(L, units, None, 'test')
    K = L.to_block({int(t): r for t, r in J['designed_rows'].items()})
    fails = 0
    # [num, den] cannot express a negative zero (bits 32768); the block format keeps it, with the same value
    nz = sum(1 for nm in ('g', 'u', 'dn') for r in M[nm] for c, b in r['rest'] if b == 32768)
    for nm in kit.MATRICES:
        keep = (lambda b: b not in (0, 32768)) if nm in ('g', 'u', 'dn') else (lambda b: b != 0)
        a = {r['i']: (r['veto_exp'], sorted([c, b] for c, b in r['rest'] if keep(b))) for r in M[nm]}
        a = {i: v for i, v in a.items() if v[0] is not None or v[1]}
        b = {r['i']: (r['veto_exp'], r['rest']) for r in K['matrices'][nm]}
        if a != b:
            print('FAIL %s rows differ' % nm); fails += 1
    os.makedirs(work, exist_ok=True)
    p = os.path.join(work, 'units_roundtrip.json')
    kit.write_json(K, p)
    ok, last, _ = C.run_checker(checker, cert, 'Qwen3_06B', p)
    print('%d units from the block; rows %s after the round trip (negative zeros in the original MLP: %d); checker: %s' % (
        n_units, 'equal' if not fails else 'NOT equal', nz, last))
    fails += not ok

    vcol = next(c for c in range(m.d) if m.veto[c] != 0)
    zcol = next(c for c in range(m.d) if m.veto[c] == 0)
    bad = [([{'veto_exp': 10, 'gate': {vcol: [1, 1]}}], 'veto column'),
           ([{'gate': {zcol: [1, 1]}}], 'gate without veto part'),
           ([{'veto_exp': 10, 'gate': {zcol: [1, 3]}}], 'inexact value'),
           ([{'veto_exp': 10, 'up': {zcol: [257, 1]}}], 'not a bf16 number')]
    for un, what in bad:
        try:
            C.apply_units(kit.Layer(m, 1), un, None, 'test')
            print('FAIL accepted: %s' % what); fails += 1
        except C.Refused as e:
            print('refused as it should (%s): %s' % (what, e))
    print('failures', fails)
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()

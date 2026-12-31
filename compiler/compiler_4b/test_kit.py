#!/usr/bin/env python3
"""Self test of kit.py: exact bf16 conversion on every finite pattern; the model constants; a layer read from an existing
block file and written again through the kit must give the same rows and pass the block checker; an empty layer must pass.

  python3 -I test_kit.py LIBRARY_DIR CHECKER BLOCK_JSON WORK_DIR
"""
import json, os, subprocess, sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kit


def check(checker, cert, path):
    p = subprocess.run([sys.executable, '-I', checker, '--block', path, '--cert', cert, '--name', 'Qwen3_06B'],
                       capture_output=True, text=True)
    last = (p.stdout.strip().splitlines() or [''])[-1]
    return p.returncode == 0 and last.startswith('BLOCK PASSES'), last


def main():
    lib, checker, block, work = sys.argv[1:5]
    cert = os.path.join(lib, 'cert')
    fails = 0

    n = 0
    for b in range(65536):
        if (b >> 7) & 0xFF == 0xFF:
            continue
        x = kit.value(b)
        back = kit.bits(x)
        if back != (0 if b == 32768 else b):
            print('FAIL bits(value(%d)) = %d' % (b, back)); fails += 1
        n += 1
    for x in (Fraction(1, 3), Fraction(257), Fraction(2) ** 128, Fraction(1, 2 ** 134)):
        try:
            kit.bits(x); print('FAIL bits accepted %s' % x); fails += 1
        except ValueError:
            pass
    print('bf16: %d finite patterns round-trip; inexact values refused' % n)

    m = kit.Model(cert)
    print('model: d %d V %d Kv %.6g; veto nonzero %d; thr: min %.3g max %.3g; columns with v_c = 0 and thr_c >= 2^-10: %d' % (
        m.d, m.V, float(m.Kv), sum(1 for v in m.veto if v), float(min(m.thr)), float(max(m.thr)),
        sum(1 for c in range(m.d) if m.veto[c] == 0 and m.thr[c] >= Fraction(1, 1024))))

    J = json.load(open(block))
    L = kit.Layer(m, 0)
    for nm in kit.MATRICES:
        for r in J['matrices'].get(nm, []):
            L.set_row(nm, int(r['i']), {int(c): int(b) for c, b in r['rest']}, r.get('veto_exp'))
    bN, bD = J['beta']
    L.need_beta(Fraction(int(bN), int(bD)))
    L.set_qk_norm(J.get('qn'), J.get('kn'))
    K = L.to_block(J.get('designed_rows') and {int(t): r for t, r in J['designed_rows'].items()})
    for nm in kit.MATRICES:
        a = {r['i']: (r.get('veto_exp'), [[c, b] for c, b in r['rest'] if b != 0]) for r in J['matrices'].get(nm, [])}
        b = {r['i']: (r['veto_exp'], r['rest']) for r in K['matrices'][nm]}
        a = {i: (k, sorted(e)) for i, (k, e) in a.items()}
        if a != b:
            print('FAIL rows of %s differ after the round trip' % nm); fails += 1
    for key in ('d', 'veto_sha256', 'H', 'G', 'head_dim', 'F', 'qk_norm', 'grp', 'n1', 'n2', 'qn', 'kn'):
        if J.get(key) != K.get(key):
            print('FAIL field %s: %r != %r' % (key, J.get(key), K.get(key))); fails += 1
    os.makedirs(work, exist_ok=True)
    p1 = os.path.join(work, 'roundtrip_block.json')
    kit.write_json(K, p1)
    ok, last = check(checker, cert, p1)
    print('round-trip block: rows equal; checker: %s' % last)
    fails += not ok

    E = kit.Layer(m, 0).to_block()
    p2 = os.path.join(work, 'empty_block.json')
    kit.write_json(E, p2)
    ok, last = check(checker, cert, p2)
    print('empty layer: checker: %s' % last)
    fails += not ok
    print('failures', fails)
    sys.exit(1 if fails else 0)


if __name__ == '__main__':
    main()

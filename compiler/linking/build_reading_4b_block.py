"""Assembles the 4B reading layer (reading_4b.py) into a layer-0 block file with the 4B compiler's kit (marker row: the ten anchors
at 1.0), checks that the certificate's thr equals read_layer.json's, and runs the unchanged block checker on it.
  python3 build_reading_4b_block.py LIB4B CERT_DIR CHECKER OUT_BLOCK [READING_JSON_OUT]
"""
import json
import os
import subprocess
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'compiler_4b'))
sys.path.insert(0, HERE)


def main():
    lib4b, cert, checker, out = sys.argv[1:5]
    os.environ['READING_4B_LIB'] = lib4b
    import kit                       # noqa: E402  (the 4B compiler's kit)
    import compile as drv            # noqa: E402
    import reading_4b as R4          # noqa: E402
    R = R4.reading({}, {})
    m = kit.Model(cert, name='Qwen3_4B', model_id='Qwen/Qwen3-4B', revision='1cfa9a7208912126459214e8b04321603b3df60c')
    md = json.load(open(os.path.join(lib4b, 'read_layer.json')))
    assert [kit.bits(t) for t in m.thr] == md['thr_bits'], 'thr of the certificate and of read_layer.json differ'
    st = kit.Stack(m)
    row = [0] * m.d
    for c, v in R['marker_row'].items():
        row[int(c)] = kit.bits(Fraction(*v))
    st.set_marker_row(row, R['anchor'])
    L0 = st.layer(0)
    heads = set()
    for nm in ('q', 'k', 'v', 'o'):
        for r in R['layer'][nm]:
            L0.set_row(nm, int(r['i']), {int(c): int(b) for c, b in r['rest']}, r.get('veto_exp'), owner='reading')
            if nm == 'q':
                heads.add(int(r['i']) // m.head_dim)
    L0.take_heads(len(heads), 'reading', heads=sorted(heads))
    L0.need_beta(Fraction(*R['layer']['beta']))
    L0.set_qk_norm(R['layer']['qn'], R['layer']['kn'])
    drv.apply_units(L0, R['units'], R['veto_exp'], 'reading')
    blk = st.blocks()[0]
    kit.write_json(blk, out)
    if len(sys.argv) > 5:
        json.dump({k: v for k, v in R.items() if k != 'layer'}, open(sys.argv[5], 'w'))
    print(json.dumps(R['report']))
    p = subprocess.run([sys.executable, '-I', checker, '--block', out, '--cert', cert, '--name', 'Qwen3_4B'],
                       capture_output=True, text=True)
    print('\n'.join((p.stdout + p.stderr).strip().splitlines()[-6:]))


if __name__ == '__main__':
    main()

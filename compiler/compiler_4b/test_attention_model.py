"""Checks the exact attention model of layer 0 (reading.make_attention) against the codes the reading template promises:
for inputs of each program's format (left-padded with spaces to W tokens), the attention output at the marker must be exactly
step_attention in the column of the class of the token at each place and 0 in the other code columns of that place.

  python3 test_attention_model.py PROGRAM_DIR LIB_DIR BLOCK_DIR N NAME ...
"""
import json
import os
import random
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import reading as RD      # noqa: E402

UNPAD = os.environ.get('UNPAD') == '1'


def main():
    pdir, lib_dir, bdir, n = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
    tokmap = json.load(open(os.path.join(lib_dir, 'classes.json'), encoding='utf-8'))['tokens']
    bad_total = 0
    for name in sys.argv[5:]:
        prog, lib = RD.load(os.path.join(pdir, name + '.py'), lib_dir)
        R = RD.reading(prog, lib)
        att = RD.make_attention(os.path.join(bdir, name + '_layer0.json'), lib_dir)
        W = prog['W']
        seqs = list(prog['inputs'](random.Random(7), n))
        if callable(prog.get('structured')):
            st = prog['structured']()
            seqs += [st[i] for i in random.Random(8).sample(range(len(st)), min(n, len(st)))]
        bad = 0
        missing = 0
        for s in seqs:
            s = list(s)
            if UNPAD:                                   # the text exactly as the format writes it: one leading space at most
                while len(s) > 1 and s[0] == ' ' and s[1] == ' ':
                    s.pop(0)
            ids = [tokmap[x] for x in s]
            got = att(0, ids)
            for key, e in R['read'].items():
                p = int(next(iter(e['coeffs'])))
                k = next(iter(e['coeffs'][str(p)]))
                if p > len(ids):
                    missing += 1
                    want = Fraction(0)                  # a place before the start of the text reads as the implicit "other"
                else:
                    want = Fraction(*e['step_attention']) if ids[-p] in lib['classes'][k]['ids'] else Fraction(0)
                if got[e['column']] != want:
                    bad += 1
        bad_total += bad
        print('%s: %d inputs, %d code columns, %d checks at places before the text start, %d mismatches' % (
            name, len(seqs), len(R['read']), missing, bad), flush=True)
    print('ALL OK' if bad_total == 0 else 'MISMATCHES %d' % bad_total)


if __name__ == '__main__':
    main()

"""Renders the gate layers of a linked file's blocks (layer_01.json .. layer_NN.json) in the text form of the Lean
port's block lists (lean/vc/ref/*_blocks_frozen.txt), and compares the rendering with a given text file byte for byte.

  python3 -I -B blocks_text.py BLOCKS_DIR TEXT_FILE

One line per row of each non-empty matrix (in the order q, k, v, o, g, u, dn): "L<layer> <matrix> i<row> v<veto_exp or
none> [(column,code),...]", then "L<layer> qn <qn> kn <kn> beta <beta>". Layer 0 (the reading) and the marker row are not
part of the text form. Exit 0 iff the rendering equals the file.
"""
import hashlib, json, os, sys

MATS = ('q', 'k', 'v', 'o', 'g', 'u', 'dn')


def render(bdir):
    n = sorted(f for f in os.listdir(bdir) if f.startswith('layer_') and f.endswith('.json'))
    out = []
    for f in n:
        b = json.load(open(os.path.join(bdir, f)))
        L = b['layer']
        if L == 0:
            continue
        m = b['matrices']
        for k in MATS:
            for r in m.get(k, []):
                v = 'none' if r['veto_exp'] is None else str(r['veto_exp'])
                out.append('L%d %s i%d v%s [%s]' % (L, k, r['i'], v, ','.join('(%d,%d)' % (c, x) for c, x in r['rest'])))
        unknown = set(m) - set(MATS)
        if unknown:
            raise SystemExit('unknown matrices %s in %s' % (sorted(unknown), f))
        out.append('L%d qn %s kn %s beta %s' % (L, b['qn'], b['kn'], b['beta']))
    return ('\n'.join(out) + '\n').encode()


def main():
    bdir, text = sys.argv[1], sys.argv[2]
    mine = render(bdir)
    theirs = open(text, 'rb').read()
    same = mine == theirs
    print('%s: %d lines rendered, sha256 %s; %s: %d lines, sha256 %s; %s' % (
        bdir, mine.count(b'\n'), hashlib.sha256(mine).hexdigest(), text, theirs.count(b'\n'),
        hashlib.sha256(theirs).hexdigest(), 'EQUAL' if same else 'DIFFERENT'))
    if not same:
        a, b = mine.split(b'\n'), theirs.split(b'\n')
        for i, (x, y) in enumerate(zip(a, b)):
            if x != y:
                print('first difference at line %d:\n mine   %s\n theirs %s' % (i + 1, x[:150], y[:150]))
                break
    sys.exit(0 if same else 1)


if __name__ == '__main__':
    main()

"""Data links of the standard-axiom instances, checked independently of their maker: the gate-layer dumps of the
certificates' files (the data-link side's compiled-evaluation runs, text of VC.DataHelp.dumpBlocksB) compared byte for byte with
- the Lean side's text of the frozen blocks (lean/vc/ref/<X>_blocks_frozen.txt),
- the rendering of the frozen folder's gate layers in the same text form (the renderer of linking/stream1_link/blocks_text.py,
  first checked to give the same bytes as blocks_text.render on each frozen folder), and
- where a file is another file with its last programs taken out at the same places: the rendering of the frozen blocks with
  those programs' units taken out by the frozen linking/check_removal.py's remove() (rows of their slots dropped from g and u,
  their entries dropped from the down rows, a down row left empty dropped; every other unit keeps its index).
Writes the group's record (RECORD_OUT names another path, for a dry run); exit 0 iff every comparison gives the same bytes.

  LINK_COMPILER=compiler_4b python3 -I -B compare_dumps.py 4B DUMP_F25 DUMP_F23
  LINK_COMPILER=compiler_4b python3 -I -B compare_dumps.py S1 DUMP_S1 [DUMP_S1_FIRST14]
"""
import hashlib, importlib.util, json, os, sys, time

VC = os.environ.get('VC_ROOT', os.getcwd())
os.chdir(VC)
sys.path.insert(0, os.path.join(VC, 'linking/stream1_link'))
import blocks_text

MATS = ('q', 'k', 'v', 'o', 'g', 'u', 'dn')
GROUPS = {
    '4B': ('LINK_4B', 'LINK_4B_STD_LINK.txt', [
        dict(label='F25 (VC.Pc4B.F25.F)', frozen='linking/out_4b/F25_kc', ref='lean/vc/ref/F25_blocks_frozen.txt'),
        dict(label='F23 (VC.Pc4B.F23.F)', frozen='linking/out_4b/F23_kc', ref='lean/vc/ref/F23_blocks_frozen.txt',
             minus=('linking/out_4b/F25_kc', None, 2)),
    ]),
    'S1': ('LINK_S1', 'LINK_S1_STD_LINK.txt', [
        dict(label='S1 = F(15) (VC.Pc4B.S1.F)', frozen='work/link_s1/S1', ref='lean/vc/ref/S1_blocks_frozen.txt'),
        dict(label='the first 14 programs of S1 at the same places', minus=('work/link_s1/S1', None, 1)),
    ]),
}


def h(b):
    return hashlib.sha256(b).hexdigest()


def render_mem(blocks):
    out = []
    for b in blocks:
        L = b['layer']
        if L == 0:
            continue
        m = b['matrices']
        for k in MATS:
            for r in m.get(k, []):
                v = 'none' if r['veto_exp'] is None else str(r['veto_exp'])
                out.append('L%d %s i%d v%s [%s]' % (L, k, r['i'], v, ','.join('(%d,%d)' % (c, x) for c, x in r['rest'])))
        if set(m) - set(MATS):
            raise SystemExit('unknown matrices in layer %d' % L)
        out.append('L%d qn %s kn %s beta %s' % (L, b['qn'], b['kn'], b['beta']))
    return ('\n'.join(out) + '\n').encode()


def load(bdir):
    n = sorted(f for f in os.listdir(bdir) if f.startswith('layer_') and f.endswith('.json'))
    return [json.load(open(os.path.join(bdir, f))) for f in n]


def first_diff(a, b):
    x, y = a.split(b'\n'), b.split(b'\n')
    for i, (p, q) in enumerate(zip(x, y)):
        if p != q:
            return 'first difference at line %d: %r against %r' % (i + 1, p[:100], q[:100])
    return 'one is a prefix of the other (%d against %d lines)' % (len(x), len(y))


def cmpline(data, other_name, other):
    if data == other:
        return 'the dump and %s: the same bytes' % other_name
    return 'the dump and %s: DIFFERENT; %s' % (other_name, first_diff(data, other))


def main():
    man, record, entries = GROUPS[sys.argv[1]]
    dumps = sys.argv[2:]
    t = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    spec = importlib.util.spec_from_file_location('check_removal', 'linking/check_removal.py')
    cr = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cr)
    lines, ok = [], True
    for e, dump in zip(entries, dumps + [None] * len(entries)):
        if dump is None:
            lines.append('- %s: no dump given to this run.' % e['label'])
            continue
        d = open(dump, 'rb').read()
        parts = ['- %s: dump %s, %s lines, sha256 %s.' % (e['label'], dump, format(d.count(b'\n'), ','), h(d))]
        if 'frozen' in e:
            mine = render_mem(load(e['frozen'] + '/blocks'))
            if mine != blocks_text.render(e['frozen'] + '/blocks'):
                raise SystemExit('refused: the renderer here differs from blocks_text.render on ' + e['frozen'])
            ref = open(e['ref'], 'rb').read()
            parts.append('  ' + cmpline(d, e['ref'], ref) + '.')
            parts.append('  ' + cmpline(d, 'the rendering of the frozen %s gate layers (%s lines, sha256 %s)' % (
                e['frozen'], format(mine.count(b'\n'), ','), h(mine)), mine) + '.')
            ok = ok and d == ref == mine
        if 'minus' in e:
            fdir, _, k = e['minus']
            S = json.load(open(fdir + '/file_summary.json'))
            gone = S['programs'][-k:]
            slots = {}
            for p in gone:
                for L, (lo, hi) in S['per_program'][p]['slots'].items():
                    slots.setdefault(int(L), set()).update(range(lo, hi))
            minus = render_mem([cr.remove(json.loads(json.dumps(b)), slots.get(int(b['layer']), set())) for b in load(fdir + '/blocks')])
            parts.append('  ' + cmpline(d, 'the rendering of the frozen %s gate layers without the units of its last %s %s '
                                        '(%d units in %d layers; %s lines, sha256 %s)' % (
                                            fdir, 'program' if k == 1 else '%d programs' % k, ','.join(gone),
                                            sum(len(v) for v in slots.values()), len(slots), format(minus.count(b'\n'), ','),
                                            h(minus)), minus) + '.')
            ok = ok and d == minus
        lines.append('\n'.join(parts))
    txt = (f"{man}_STD_LINK: data links of the standard-axiom instance files on {man}, checked independently of their maker "
           f"(the data-link side): the gate layers of the certificates' files as the data-link run dump them, against the frozen {man} "
           f"({man}.sha256 sha256 {h(open(man + '.sha256', 'rb').read())}). A record beside the freeze; nothing frozen changes.\n"
           f"Written {t} (date -u) by linking/compare_dumps.py (sha256 {h(open('linking/compare_dumps.py', 'rb').read())[:16]}...); "
           f"frozen check_removal.py sha256 {h(open('linking/check_removal.py', 'rb').read())[:16]}..., blocks_text.py sha256 "
           f"{h(open('linking/stream1_link/blocks_text.py', 'rb').read())[:16]}....\n\n" + '\n'.join(lines) +
           f"\n\nverdict: {'AGREE: every comparison gives the same bytes' if ok else 'DIFFER (see above)'}.\n")
    open(os.environ.get('RECORD_OUT', record), 'w', encoding='utf-8').write(txt)
    print(txt)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

"""check_file_bounds.py with a refined check 1 (a new file beside the frozen one, which stays as it is).

  python3 -B check_file_bounds_zero.py LIBRARY_DIR READING_JSON BLOCKS_DIR PROGRAMS_DIR NAMES [--plant-nonzero]

An addition outside PLAN5's installation rule: PLAN5 installs a file by the block check of every added layer and validB.

The file is loaded exactly as check_file_bounds.main() loads it, and its checks() function runs unchanged. Check 1 there
rejects every gate or up row that reads a column which no earlier layer writes. The refined check 1 accepts such a read when
the column's table is identically 0 for the program the row belongs to, and keeps every other part of check 1:
- the row belongs to program P by the slots of the fresh build (gates_link.build_file, as in checks());
- the column is one of P's own columns (the build's per-program "columns", the pool columns the compiler gave P);
- no unit of P in a layer before the writer layer (the last) writes the column. The frozen compiler writes the units of an
  evaluated table exactly where its first value or a second difference is not 0 (compiler_4b/gates.py, evaluate: "a unit
  whose up is identically 0 is left out"), so a column of P that P's table units never write holds a table that is
  identically 0 on every value its integer can reach. (The writers of the last layer write the answer vectors; a pool column
  of P may also be a column of their support, which is written only there, after every read.);
- and no earlier layer writes it (that is what made the read fail), while layer 0 writes only reading columns and the
  constant (the first part of check 1, kept): the value read at every mark is exactly 0, which is what P's table says.
Every other read of an unwritten column still fails (a column that P writes itself later, a column that is not P's, a
separator), and so does every other failure of check 1.

Where the frozen check 1 passes, its line is printed unchanged, so the output is byte-identical to check_file_bounds.py's
(without --plant) on every file the frozen check passes. Where it fails only on accepted reads, the line says so and lists
them. --plant-nonzero adds, in a copy, a read of a column whose table is not identically 0 for the reading program (a
column that program writes itself only in a later layer, and no earlier layer writes) and reruns the refined check, which
must fail.
"""
import collections, copy, json, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_file_bounds as cfb


def owners(F, first):
    """(layer, unit index) -> program name, from the slots of the fresh build"""
    own = {}
    for name, v in F['summary']['per_program'].items():
        for k, (a, b) in v['slots'].items():
            for i in range(a, b):
                own[(int(k), i)] = name
    return own


def refined_check1(blocks, F, reading, lib, veto):
    """(ok, detail, accepted): check 1 of checks() with unwritten reads of identically-0 columns of the reading program accepted"""
    S = F['summary']
    first = int(reading['first_layer'])
    anchor = int(reading['anchor'])
    const = int(S['constant_column'])
    codes_r = {int(c) for e in reading['codes'].values() for c in e['cols'].values()}
    sep = {int(c) for c in reading['columns'].get('separator', [])}
    rcols = codes_r | {int(c) for cols in reading['columns'].values() for c in cols}
    last = max(int(L['layer']) for L in F['layers'])
    own = owners(F, first)
    mine = {name: {int(c) for c in v['columns']} for name, v in S['per_program'].items()}
    last_layer = max(int(L['layer']) for L in F['layers'])
    writes = collections.defaultdict(set)                      # program -> columns its table units write (before the writer layer)
    for (Li, i), name in own.items():
        if Li >= last_layer:
            continue
        u = blocks[Li]['units'].get(i)
        if u is not None:
            writes[name] |= {int(c) for c, w in u['down'].items() if w}
    bad, accepted = [], []
    others = codes_r | {int(c) for k, cols in reading['columns'].items() if k != 'constant' for c in cols}
    if const in others or veto[const] != 0 or const == anchor:
        bad.append('constant column %d is a code, read or separator column, the anchor or has a veto entry' % const)
    w0 = blocks[first - 1]['written']
    extra = sorted(w0 - rcols - {const})
    if extra:
        bad.append('layer 0 writes columns outside the reading columns: %s' % extra[:10])
    AN, shift = cfb.gates_link.anchor_norm()
    cu = [u for u in blocks[first - 1]['units'].values() if const in u['down']]
    if len(cu) != 1 or cu[0]['gate'] != {anchor: Fraction(128) / AN} or cu[0]['up'] != {anchor: 1 / Fraction(AN)} or \
            cu[0]['down'] != {const: cfb.TWO ** -21}:
        bad.append('the constant column is not filled by exactly one unit of the agreed form')
    supp = set()
    for u in lib['u'].values():
        supp |= {c for c, x in enumerate(u) if x}
    pool = {c for c in range(len(veto)) if veto[c] == 0 and c != anchor and c not in rcols and c != const}
    readable = {anchor, const} | codes_r
    for Li in range(first, last + 1):
        wr = blocks[Li]['written']
        allowed = supp if Li == last else pool
        if not wr <= allowed:
            bad.append('layer %d writes %d columns outside its allowed set (e.g. %s)' % (Li, len(wr - allowed), sorted(wr - allowed)[:5]))
        for i, u in blocks[Li]['units'].items():
            for part in ('gate', 'up'):
                cols = set(c for c, v in u[part].items() if v)
                if cols & sep:
                    bad.append('layer %d unit %d reads a separator column' % (Li, i))
                for c in sorted(cols - readable):
                    name = own.get((Li, i))
                    if name is not None and c in pool and c in mine[name] and c not in writes[name]:
                        accepted.append((Li, i, part, c, name))
                    else:
                        bad.append('layer %d unit %d: the %s row reads %d (program %s; %s)' % (
                            Li, i, part, c, name, 'not one of its columns' if name is None or c not in mine[name] else
                            'its own table units write this column' if c in writes[name] else 'not a pool column'))
        readable |= wr
    cols = sorted({a[3] for a in accepted})
    progs = sorted({a[4] for a in accepted})
    detail = ('; '.join(bad[:4]) if bad else
              'refined: layer 0 writes only reading columns and the constant; gate layers write fresh columns with veto 0 (the '
              'last: answer columns only); every row reads exact columns, or (%d reads) a column of its own program whose table '
              'is identically 0 there (no unit of its table writes it) and that no earlier layer writes: columns %s, programs %s'
              % (len(accepted), cols, progs))
    return not bad, detail, accepted


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    plant = '--plant-nonzero' in sys.argv
    lib_dir, reading_json, blocks_dir, prog_dir, names = args[:5]
    sys.path.insert(0, prog_dir)
    lib = cfb.driver.load_library(lib_dir)
    model = cfb.kit.Model(os.path.join(lib_dir, 'cert'))
    reading = json.load(open(reading_json))
    rd_path = os.path.join(lib_dir, 'read_layer.json')
    rd = json.load(open(rd_path)) if os.path.exists(rd_path) else None
    progs = [cfb.driver.load_program(os.path.join(prog_dir, n + '.py')) for n in names.split(',')]
    writer_layer = None
    sp = os.path.join(os.path.dirname(os.path.abspath(blocks_dir)), 'file_summary.json')
    if os.path.exists(sp):
        fs = json.load(open(sp))
        if str(fs.get('placement', '')).startswith('fixed depth'):
            writer_layer = int(fs['writer_layer'])
        if fs.get('layer0_lib'):
            rd = json.load(open(os.path.join(cfb.ROOT, fs['layer0_lib'], 'read_layer.json')))
    if rd is None:
        raise SystemExit('no read_layer.json in %s, and the file summary names no layer-0 library' % lib_dir)
    F = cfb.gates_link.build_file(progs, lib, reading, model, writer_layer)
    files = sorted(f for f in os.listdir(blocks_dir) if f.startswith('layer_') and f.endswith('.json'))
    blocks = {int(f[6:8]): cfb.load_block(os.path.join(blocks_dir, f)) for f in files}
    eps = Fraction(model.manifest.get('eps', '1/1000000'))
    res = cfb.checks(blocks, F, reading, rd, lib, model.veto, eps=eps)
    good = True
    for name, ok, detail in res:
        if name == '1 columns' and not ok:
            ok, detail, _ = refined_check1(blocks, F, reading, lib, model.veto)
        print('%s: %s; %s' % (name, 'pass' if ok else 'FAIL', detail), flush=True)
        good = good and ok
    if plant:
        first = int(reading['first_layer'])
        own = owners(F, first)
        L2 = [L for L in sorted(blocks) if L >= first and blocks[L]['units']][0]
        written_before = set()
        for L in sorted(blocks):
            if L < L2:
                written_before |= blocks[L]['written']
        done = None
        for i in sorted(blocks[L2]['units']):
            name = own.get((L2, i))
            if name is None:
                continue
            later = set()
            last_layer = max(blocks)
            for (Lj, j), n2 in own.items():
                if n2 == name and L2 < Lj < last_layer and j in blocks[Lj]['units']:
                    later |= {int(c) for c, w in blocks[Lj]['units'][j]['down'].items() if w}
            cand = sorted(c for c in later if c not in written_before)
            if cand:
                done = (i, name, cand[0])
                break
        if done is None:
            print('planted read: no unit found with a column its own program writes later (no plant)')
            good = False
        else:
            i, name, c = done
            b2 = copy.deepcopy(blocks)
            b2[L2]['units'][i]['up'][c] = Fraction(1)
            ok, detail, _ = refined_check1(b2, F, reading, lib, model.veto)
            print('planted read (layer %d unit %d of program %s reads column %d, which that program writes itself only later): '
                  'refined check 1 %s; %s' % (L2, i, name, c, 'PASSES (the check is blind)' if ok else 'fails, as it must',
                                             detail[:300]))
            good = good and not ok
    print('all checks pass' if good else 'NOT all checks pass')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()

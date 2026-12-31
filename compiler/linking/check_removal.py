"""Removal check of linking files: removing the programs installed last from the larger file gives back the smaller file,
byte for byte (gates_link installs the programs incrementally, in the order of the program list).

  python check_removal.py SMALL_DIR LARGE_DIR LETTERS [--plant]

SMALL_DIR and LARGE_DIR are folders written by "run_link.py build" (blocks/ and file_summary.json); LETTERS (comma list) are
the programs of the large file that the small file does not have. The check:
 1. the small file's program list is the beginning of the large file's list, the rest is LETTERS; both files were built from
    the same reading files, with the same number of layers and the same constant column;
 2. for every program of the small file: the same slots in every layer, the same code columns, the same largest values of its
    codes and the same veto sizes in both files;
 3. zeroing the slots of LETTERS in every block of the large file (their gate and up rows and their entries in the down rows,
    a down row left empty is dropped) and writing the block again gives the small file's block file byte for byte, for every
    layer; the marker row files are the same bytes.
The rewritten blocks are kept in LARGE_DIR/minus_<LETTERS>/. With --plant, one unit of LETTERS is left in place and check 3
must fail.
"""
import hashlib, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), os.environ.get('LINK_COMPILER', 'compiler')))
import kit


def digest(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def remove(J, slots):
    """the block J with the units in `slots` taken out"""
    M = J['matrices']
    for nm in ('g', 'u'):
        M[nm] = [r for r in M.get(nm, []) if int(r['i']) not in slots]
    rows = []
    for r in M.get('dn', []):
        rest = [[u, b] for u, b in r['rest'] if int(u) not in slots]
        if rest:
            rows.append(dict(r, rest=rest))
    M['dn'] = rows
    return J


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    plant = '--plant' in sys.argv
    small, large, letters = args[0], args[1], args[2].split(',')
    S = json.load(open(os.path.join(small, 'file_summary.json')))
    Lg = json.load(open(os.path.join(large, 'file_summary.json')))
    bad = []
    # 1. lists, reading files, layers, constant
    n = len(S['programs'])
    if Lg['programs'][:n] != S['programs'] or sorted(Lg['programs'][n:]) != sorted(letters):
        bad.append('program lists: small %s, large %s, removed %s' % (S['programs'], Lg['programs'], letters))
    for k in ('built_from', 'layers', 'constant_column', 'constant_from_reading'):
        if S.get(k) != Lg.get(k):
            bad.append('%s differs: %s against %s' % (k, S.get(k), Lg.get(k)))
    print('1 lists, reading files, layers, constant: %s' % ('same' if not bad else 'DIFFER'), flush=True)
    # 2. slots, columns, code values and veto sizes of the small file's programs
    diff = []
    for p in S['programs']:
        a, b = S['per_program'][p], Lg['per_program'].get(p, {})
        for k in ('slots', 'layers', 'columns', 'code_max', 'largest_K', 'stages'):
            if a.get(k) != b.get(k):
                diff.append('%s %s' % (p, k))
    print('2 slots, columns, code values, veto sizes of %s: %s' % (' '.join(S['programs']),
          'unchanged' if not diff else 'CHANGED: ' + ', '.join(diff)), flush=True)
    bad += diff
    # 3. the large file without LETTERS, written again, against the small file
    removed = {}
    for p in letters:
        for L, (lo, hi) in Lg['per_program'][p]['slots'].items():
            removed.setdefault(int(L), set()).update(range(lo, hi))
    if plant:
        L0 = min(removed)
        removed[L0].discard(min(removed[L0]))
    outd = os.path.join(large, 'minus_' + '_'.join(letters) + ('_planted' if plant else ''))
    os.makedirs(outd, exist_ok=True)
    sb, lb = os.path.join(small, 'blocks'), os.path.join(large, 'blocks')
    names = sorted(f for f in os.listdir(lb) if f.startswith('layer_') and f.endswith('.json'))
    if names != sorted(f for f in os.listdir(sb) if f.startswith('layer_') and f.endswith('.json')):
        bad.append('different block files')
    same = 0
    for f in names:
        J = json.load(open(os.path.join(lb, f)))
        kit.write_json(remove(J, removed.get(int(J['layer']), set())), os.path.join(outd, f))
        if os.path.exists(os.path.join(sb, f)) and digest(os.path.join(outd, f)) == digest(os.path.join(sb, f)):
            same += 1
        else:
            bad.append('%s differs' % f)
    mr_same = digest(os.path.join(lb, 'marker_row.json')) == digest(os.path.join(sb, 'marker_row.json'))
    if not mr_same:
        bad.append('marker_row.json differs')
    print('3 large file minus %s, written again: %d of %d block files byte-identical to the small file; marker row %s; '
          'units taken out: %d' % (','.join(letters), same, len(names), 'same' if mr_same else 'DIFFERS',
                                   sum(len(v) for v in removed.values())), flush=True)
    if plant:
        print('planted fault (one unit of %s left in): %s' % (','.join(letters), 'detected, as it must be' if bad else
                                                               'NOT detected (the check is blind)'))
        sys.exit(0 if bad else 1)
    print('removal check: %s' % ('pass' if not bad else 'FAIL: ' + '; '.join(bad[:6])))
    sys.exit(0 if not bad else 1)


if __name__ == '__main__':
    main()

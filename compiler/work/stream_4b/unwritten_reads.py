"""The columns that rows of a linked file read before any earlier layer writes them, and the layers that write them later.

  python3 -I -B unwritten_reads.py READING_JSON BLOCKS_DIR FILE_SUMMARY_JSON

The readable set of check 1 of check_file_bounds.py (the anchor, the constant column, the reading's code columns, then
every column written by an earlier layer), recomputed from the blocks with its load_block; per gate layer, every gate or
up row that reads a column outside it. Per program (file_summary per_program: the layers and columns of each program)
the columns it reads that, before its own layer, only other programs wrote.
"""
import collections, json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, 'linking'))
import check_file_bounds as cfb


def main():
    reading_json, blocks_dir, fs_json = sys.argv[1:4]
    reading = json.load(open(reading_json))
    fs = json.load(open(fs_json))
    first = int(reading['first_layer'])
    anchor = int(reading['anchor'])
    const = int(fs['constant_column'])
    codes_r = {int(c) for e in reading['codes'].values() for c in e['cols'].values()}
    files = sorted(f for f in os.listdir(blocks_dir) if f.startswith('layer_') and f.endswith('.json'))
    blocks = {int(f[6:8]): cfb.load_block(os.path.join(blocks_dir, f)) for f in files}
    last = max(blocks)
    readable = {anchor, const} | codes_r
    unread = collections.defaultdict(set)          # column -> {(layer, part)}
    for Li in range(first, last + 1):
        for i, u in blocks[Li]['units'].items():
            for part in ('gate', 'up'):
                for c, v in u[part].items():
                    if v and c not in readable:
                        unread[c].add((Li, part))
        readable |= blocks[Li]['written']
    writers = {c: sorted(L for L in blocks if L >= first and c in blocks[L]['written']) for c in unread}
    print('columns read before any earlier layer writes them: %d' % len(unread))
    for c in sorted(unread):
        print('  column %d: read in %s; written by layers %s' % (c, sorted(unread[c]), writers[c] or 'none'))
    by_part = collections.Counter(p for c in unread for _, p in unread[c])
    print('by row: %s' % dict(by_part))
    # per program: its units are slots [start, end) of each of its layers
    pp = fs['per_program']
    for L in blocks:
        if L < first:
            continue
        cover = sorted((a, b) for v in pp.values() for k, (a, b) in v['slots'].items() if int(k) == L and b > a)
        n = len(blocks[L]['units'])
        ok = all(cover[j][1] == cover[j + 1][0] for j in range(len(cover) - 1)) and (not cover or (cover[0][0] == 0 and
                                                                                                    cover[-1][1] == n))
        if not ok or sorted(blocks[L]['units']) != list(range(n)):
            print('slots do not tile layer %d' % L)
            sys.exit(2)
    owner = {}
    for name, v in pp.items():
        for k, (a, b) in v['slots'].items():
            for i in range(a, b):
                owner[(int(k), i)] = name
    base = {anchor, const} | codes_r
    masked = {}
    failing = {}
    for name, v in pp.items():
        own = set()
        anyone = set()
        mk, fl = set(), set()
        for L in range(first, last + 1):
            mine = [blocks[L]['units'][i] for (LL, i), o in owner.items() if LL == L and o == name]
            for u in mine:
                for part in ('gate', 'up'):
                    for c, x in u[part].items():
                        if x and c not in base and c not in own:
                            (mk if c in anyone else fl).add(c)
            for u in mine:
                own |= {c for c, x in u['down'].items() if x}
            anyone |= blocks[L]['written']
        if mk:
            masked[name] = mk
        if fl:
            failing[name] = fl
    cnt = sorted(len(x) for x in masked.values())
    print('programs: %d; reading pool columns that before their own layer only other programs wrote: %d programs, %s columns '
          'each (min %s, max %s)' % (len(pp), len(masked), cnt, cnt[0] if cnt else '-', cnt[-1] if cnt else '-'))
    print('programs reading columns that no earlier layer wrote: %s' % {k: sorted(v) for k, v in failing.items()})
    print('masked programs: %s' % ' '.join('%s:%d' % (k, len(masked[k])) for k in sorted(masked)))


if __name__ == '__main__':
    main()

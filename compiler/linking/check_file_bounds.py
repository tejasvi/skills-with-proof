"""Static check of a linking file: the conditions under which the per-program bounds of compiler/FORMAT.md (uniform bound 1,
RMSNorm exact at the mark; uniform bound 2, the certified form of the answer) hold for the file as a whole (linking/BOUNDS.md).

  python check_file_bounds.py LIBRARY_DIR READING_JSON BLOCKS_DIR PROGRAMS_DIR NAMES [--plant]

It reads the written block files, the reading and the library. The largest value of every gate code is the builder's own
(gates.stored records it); so the gate layers of the block files are first compared, unit by unit, with a fresh build of the
file, and the values are used only when the two agree. Checks:
 0. the gate layers of the blocks are exactly the units of a fresh build (same gate, up and down rows, same veto exponent);
 1. columns: layer 0 writes at the mark only reading columns (codes, read, separator) and the constant column, which one unit
    fills (gate 4 at the anchor, up 1/32 at the anchor, down 2^-21); every gate layer but the last writes only columns outside
    these with veto entry 0, the last layer only columns of answer vectors; a gate or up row reads only the anchor, the
    constant column, reading code columns and columns written by earlier gate layers (never a separator column);
 2. every gate unit: exactly one name column of place 1 (weight w > 0) and the constant column (weight -w), veto size
    V = w 2^-14 A (A the anchor entries' value after RMSNorm: 32 for Qwen3-0.6B with one anchor, 16 for Qwen3-4B with ten);
    with G = sum over the other entries of |weight| times the largest normalised entry (A at the anchor, 255 2^-14 A at a
    code), V >= G (1 + 2^-7) + 256; every product at the mark is a whole multiple of one 2^e and G + 2 V <= 2^24 2^e, so the
    contract's 24-bit sum gives the gate exactly before its one rounding;
 3. RMSNorm budget at the mark: e = (2^-28 Z + S + d eps) / k < 2 (2^-9 - 2^-16), k the anchor entries of 1.0 (rho^2 =
    (k / d)(1 + e)), Z the largest sum of squared codes at a call (one code for each reading place, the constant, the
    called program's codes at their largest values), S the sum of (thr_c / 1024)^2 over the separator columns (the
    reading's bound on them); for Qwen3-0.6B (k = 1, d = 1,024) e = 2^-28 Z + S + 1.024 10^-3;
 4. Held with Y = 1: every separator bound thr_c / 1024 and every code (at most 255 2^-14) is at most 1.
With --plant, each check is also run on a copy with one planted fault and must fail there.
"""
import collections, copy, json, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, os.environ.get('LINK_COMPILER', 'compiler')))   # compiler version
sys.path.insert(0, HERE)
import kit, gates, compile as driver
import gates_link

TWO = Fraction(2)


def v2(x):
    """exponent of the largest power of two dividing a nonzero rational"""
    x = abs(Fraction(x))
    n, d = x.numerator, x.denominator
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    while d % 2 == 0:
        d //= 2
        e -= 1
    return e


def load_block(path):
    J = json.load(open(path))
    M = J['matrices']
    rows = {nm: {int(r['i']): ({int(c): kit.value(b) for c, b in r['rest']}, r['veto_exp']) for r in M.get(nm, [])}
            for nm in ('o', 'g', 'u', 'dn')}
    units = {}
    for i, (ent, ve) in rows['g'].items():
        units.setdefault(i, {'gate': {}, 'up': {}, 'down': {}, 'veto_exp': None})
        units[i]['gate'], units[i]['veto_exp'] = ent, ve
    for i, (ent, _) in rows['u'].items():
        units.setdefault(i, {'gate': {}, 'up': {}, 'down': {}, 'veto_exp': None})['up'] = ent
    for c, (ent, _) in rows['dn'].items():
        for i, w in ent.items():
            units.setdefault(i, {'gate': {}, 'up': {}, 'down': {}, 'veto_exp': None})['down'][c] = w
    written = {c for c, (ent, _) in rows['o'].items() if any(ent.values())} | {c for c, (ent, _) in rows['dn'].items()
                                                                               if any(ent.values())}
    return {'units': units, 'written': written}


def key(u):
    return (tuple(sorted((int(c), Fraction(v)) for c, v in u['gate'].items() if v)),
            tuple(sorted((int(c), Fraction(v)) for c, v in u['up'].items() if v)),
            tuple(sorted((int(c), Fraction(v)) for c, v in u['down'].items() if v)), u['veto_exp'])


def built_key(u):
    f = lambda d: {int(c): Fraction(int(v[0]), int(v[1])) for c, v in d.items()}
    return key({'gate': f(u['gate']), 'up': f(u['up']), 'down': f(u['down']), 'veto_exp': u['veto_exp']})


def checks(blocks, F, reading, rd, lib, veto, plant=None, eps=Fraction(1, 10 ** 6)):
    """returns [(check, ok, detail)]; plant names one fault to put into a copy first"""
    out = []
    S = F['summary']
    AN, shift = gates_link.anchor_norm()          # anchor entries after RMSNorm (32 and 5 for Qwen3-0.6B)
    d = len(veto)
    k_anchors = len(reading.get('anchors', [reading['anchor']]))
    first = int(reading['first_layer'])
    anchor = int(reading['anchor'])
    const = int(S['constant_column'])
    codes_r = {int(c) for e in reading['codes'].values() for c in e['cols'].values()}
    names = {int(c) for k, c in reading['codes']['1']['cols'].items() if k.startswith(('letter_', 'name_'))}
    sep = {int(c) for c in reading['columns'].get('separator', [])}
    rcols = codes_r | {int(c) for cols in reading['columns'].values() for c in cols}
    last = max(int(L['layer']) for L in F['layers'])
    thr = {c: kit.value(rd['thr_bits'][c]) for c in sep}
    code_max = {}
    for p in S['per_program'].values():
        for c, v in p['code_max'].items():
            code_max[int(c)] = max(code_max.get(int(c), 0), int(v))
    Z = max(int(p['code_square_sum']) for p in S['per_program'].values())
    if plant == 'separator read':                         # a gate row of layer `first` reads a separator column
        blocks = copy.deepcopy(blocks)
        u0 = blocks[first]['units'][min(blocks[first]['units'])]
        u0['gate'][min(sep)] = Fraction(1)
    if plant == 'weak veto':                             # one unit's veto weights divided by 4 (K is the least power of two)
        blocks = copy.deepcopy(blocks)
        big = max(blocks[first]['units'].values(), key=lambda v: sum(abs(x) for x in v['gate'].values()))
        nb = [c for c in big['gate'] if c in names][0]
        big['gate'][nb] = big['gate'][nb] / 4
        big['gate'][const] = big['gate'][const] / 4
    if plant == 'big codes':                             # codes larger than the bound allows (k anchor entries: k times more)
        Z = 2 ** 23 * k_anchors

    # 0. the gate layers are the fresh build's units
    bad = []
    for L in F['layers']:
        Li = int(L['layer'])
        if Li < first:
            continue
        want = collections.Counter(built_key(u) for u in L['units'])
        have = collections.Counter(key(u) for u in blocks[Li]['units'].values())
        if want != have:
            bad.append('layer %d: %d units built, %d in the block, %d differ' % (Li, sum(want.values()), sum(have.values()),
                                                                               sum((want - have).values()) + sum((have - want).values())))
    out.append(('0 blocks = fresh build', not bad, '; '.join(bad) or '%d gate layers agree unit by unit' % (last - first + 1)))

    # 1. columns
    bad = []
    others = codes_r | {int(c) for k, cols in reading['columns'].items() if k != 'constant' for c in cols}
    if const in others or veto[const] != 0 or const == anchor:
        bad.append('constant column %d is a code, read or separator column, the anchor or has a veto entry' % const)
    w0 = blocks[first - 1]['written']
    extra = sorted(w0 - rcols - {const})
    if extra:
        bad.append('layer 0 writes columns outside the reading columns: %s' % extra[:10])
    cu = [u for u in blocks[first - 1]['units'].values() if const in u['down']]
    if len(cu) != 1 or cu[0]['gate'] != {anchor: Fraction(128) / AN} or cu[0]['up'] != {anchor: 1 / Fraction(AN)} or \
            cu[0]['down'] != {const: TWO ** -21}:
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
                if not cols <= readable:
                    bad.append('layer %d unit %d: the %s row reads %s' % (Li, i, part, sorted(cols - readable)[:5]))
                    break
                if cols & sep:
                    bad.append('layer %d unit %d reads a separator column' % (Li, i))
        readable |= wr
    out.append(('1 columns', not bad, '; '.join(bad[:4]) or 'layer 0 writes only reading columns and the constant; gate '
                'layers write fresh columns with veto 0 (the last: answer columns only); rows read only exact columns'))

    # 2. veto size and exact gate sums
    bad = []
    nunits, worst_ratio, emin_margin = 0, None, None
    for Li in range(first, last + 1):
        for i, u in blocks[Li]['units'].items():
            nunits += 1
            g = {c: v for c, v in u['gate'].items() if v}
            n = [c for c in g if c in names]
            if len(n) != 1 or g[n[0]] <= 0 or g.get(const) != -g[n[0]]:
                bad.append('layer %d unit %d: no single name column with its constant' % (Li, i))
                continue
            V = g[n[0]] * TWO ** (shift - 14)
            rest = {c: v for c, v in g.items() if c not in (n[0], const)}
            G = sum(abs(v) * (AN if c == anchor else Fraction(255, 2 ** 14) * AN) for c, v in rest.items())
            if V < G * (1 + TWO ** -7) + 256:
                bad.append('layer %d unit %d: veto %s below G (1 + 2^-7) + 256 = %s' % (Li, i, V, G * (1 + TWO ** -7) + 256))
            e = min([v2(AN * v) if c == anchor else v2(v * TWO ** (shift - 14)) for c, v in g.items()])
            if e < -126 or G + 2 * V > TWO ** (24 + e):
                bad.append('layer %d unit %d: products not within one 24-bit sum' % (Li, i))
            r = float(V / (G * (1 + TWO ** -7) + 256))
            worst_ratio = r if worst_ratio is None else min(worst_ratio, r)
            m = float(TWO ** (24 + e) / (G + 2 * V))
            emin_margin = m if emin_margin is None else min(emin_margin, m)
    out.append(('2 veto and exact sums', not bad, '; '.join(bad[:4]) or
                '%d units; smallest V / (G (1 + 2^-7) + 256) = %.3f; smallest 2^(24+e) / (G + 2V) = %.0f' %
                (nunits, worst_ratio, emin_margin)))

    # 3. RMSNorm budget
    Ssep = sum((t / 1024) ** 2 for t in thr.values())
    e_budget = (TWO ** -28 * Z + Ssep + d * eps) / k_anchors
    lim = 2 * (TWO ** -9 - TWO ** -16)
    out.append(('3 RMSNorm budget', e_budget < lim, 'e = (2^-28 Z + S + d eps) / k = (%.4e + %.4e + %.4e) / %d = %.4e < %.4e '
                '(Z = %d, %d separator columns, %d anchor entries)' % (float(TWO ** -28 * Z), float(Ssep), float(d * eps), k_anchors,
                                                                       float(e_budget), float(lim), Z, len(sep), k_anchors)))

    # 4. every entry before the writer at most 1
    big_sep = max(thr.values()) / 1024 if thr else Fraction(0)
    big_code = max(code_max.values()) if code_max else 0
    ok4 = big_sep <= 1 and big_code <= 255
    out.append(('4 entries before the writer <= 1', ok4, 'largest separator bound %.3e, largest code %d 2^-14'
                % (float(big_sep), big_code)))
    return out


def main():
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    plant = '--plant' in sys.argv
    lib_dir, reading_json, blocks_dir, prog_dir, names = args[:5]
    sys.path.insert(0, prog_dir)
    lib = driver.load_library(lib_dir)
    model = kit.Model(os.path.join(lib_dir, 'cert'))
    reading = json.load(open(reading_json))
    rd_path = os.path.join(lib_dir, 'read_layer.json')        # an answer library without it: the layer-0 library's (below)
    rd = json.load(open(rd_path)) if os.path.exists(rd_path) else None
    progs = [driver.load_program(os.path.join(prog_dir, n + '.py')) for n in names.split(',')]
    # a file built with fixed depth is rebuilt with the same writer layer (its file_summary.json beside blocks/)
    writer_layer = None
    sp = os.path.join(os.path.dirname(os.path.abspath(blocks_dir)), 'file_summary.json')
    if os.path.exists(sp):
        fs = json.load(open(sp))
        if str(fs.get('placement', '')).startswith('fixed depth'):
            writer_layer = int(fs['writer_layer'])
        if fs.get('layer0_lib'):                # the separator thresholds of the layer-0 model's own library
            rd = json.load(open(os.path.join(ROOT, fs['layer0_lib'], 'read_layer.json')))
    if rd is None:
        raise SystemExit('no read_layer.json in %s, and the file summary names no layer-0 library' % lib_dir)
    F = gates_link.build_file(progs, lib, reading, model, writer_layer)
    files = sorted(f for f in os.listdir(blocks_dir) if f.startswith('layer_') and f.endswith('.json'))
    blocks = {int(f[6:8]): load_block(os.path.join(blocks_dir, f)) for f in files}
    eps = Fraction(model.manifest.get('eps', '1/1000000'))
    res = checks(blocks, F, reading, rd, lib, model.veto, eps=eps)
    for name, ok, detail in res:
        print('%s: %s; %s' % (name, 'pass' if ok else 'FAIL', detail), flush=True)
    good = all(ok for _, ok, _ in res)
    if plant:
        for fault, which in (('separator read', '1 columns'), ('weak veto', '2 veto and exact sums'),
                             ('big codes', '3 RMSNorm budget')):
            r = dict((n, ok) for n, ok, _ in checks(blocks, F, reading, rd, lib, model.veto, plant=fault, eps=eps))
            seen = not r[which]
            print('planted fault "%s": check %s %s' % (fault, which, 'fails, as it must' if seen else 'PASSES (the check is blind)'))
            good = good and seen
    print('all checks pass' if good else 'NOT all checks pass')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()

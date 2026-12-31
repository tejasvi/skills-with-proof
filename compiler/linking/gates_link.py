"""Gate templates for a linking file: several programs in one model, side by side in the same added layers.

Built on the frozen gate templates (compiler/gates.py, imported unchanged), with three additions:
1. Name veto. Every unit of program P carries a term from P's name code at place 1, which the reading layer holds exactly
   (2^-14 when P's name is the token at place 1, exactly 0 for any other token or a missing place), and from a constant column
   that one unit of layer 0 fills with exactly 2^-14 at every mark (gate 128 from the anchor, up 1). With K a power of two, the
   term is 128 K (n - a), n = 1 or 0 the name code and a = 1 the constant, both scaled to whole numbers: it adds exactly 0 when
   P is called, and -128 K otherwise. (The anchor cannot carry the -128 K: the sum of two constants on one row entry would not
   be a bf16 number.) K is chosen per unit so that 128 K exceeds the largest size the rest of the gate can reach for ANY residual at
   the mark that the bounds allow (every code entry at most 255 2^-14, the anchor 1), with room for the rounding of the sum.
   So the gate of a unit of a program that is not called is at most -128, SiLU gives exactly 0, and the program writes exactly
   0 at the mark; at every ordinary position the veto part of the row already gives exactly 0 (block check).
2. End states without an answer first. The states after place 1 are renumbered (a fixed rule: states whose answer is None
   first, then the others, each in their order), so that for such an end state the final integer lies below every ramp of the
   answer writer that has a nonzero difference, and no writer unit fires: the writer adds exactly nothing.
3. Packing, incremental in the order of the file's program list. The units of all programs share the layers (at most 3,072
   units in a layer). The programs are installed one after another: a program's answer writer goes into the last layer, its
   earlier stages as late as they fit into the slots still free, and its units take the next free slots of each layer. So
   installing a program moves no unit placed before it, and a file whose program list begins with the list of another file,
   at the same number of layers, holds that file's units in the same slots (removing the later programs gives it back byte
   for byte: linking/check_removal.py). Two modes: for a small file the number of layers is the least one at which every
   program fits; with fixed depth the writer layer is fixed for the file in advance (for example 9 gate layers and the
   writer), every installation only fills free slots up to it, and a program that does not fit is refused with the
   reason, so a later installation can never move the writer layer.
   Code columns are shared between programs: each program takes its columns from the start of the same pool, whatever else
   the file holds; only the called program writes (the others write exactly 0), so a column holds at most one program's
   code at a time.
Exactly one program writes at a call, so the per-program bounds of compiler/FORMAT.md carry over to the file: the sum of squares
at the mark is the called program's own (its codes, the reading's codes and one name code, all of them at most 255 2^-14),
and Held for its answer follows as for one program; when no name is called, every entry stays at most 1.
"""
import os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
# the compiler version: compiler/ (frozen, Qwen3-0.6B) unless LINK_COMPILER names another, e.g. compiler_4b (shape and anchor
# norm as parameters; byte-identical to compiler/ at Qwen3-0.6B's shape)
sys.path.insert(0, os.path.join(os.path.dirname(HERE), os.environ.get('LINK_COMPILER', 'compiler')))
import kit, gates
from gates import Lin, Refused

UNITS_PER_LAYER = 3072                      # Qwen3-0.6B's MLP width; build_file uses the model's own width


def anchor_norm():
    """the anchor entries' value after RMSNorm and its log2 (32 and 5 for Qwen3-0.6B; set by the compiler version)"""
    return getattr(gates, 'ANCHOR_NORM', 32), getattr(gates, 'NORM_SHIFT', 5)


def h_code_max():
    """largest normalised code entry at the mark: 255 2^-14 times the anchor norm (255 2^-9 for Qwen3-0.6B)"""
    return Fraction(255, 2 ** 14) * anchor_norm()[0]


class VetoBuilder(gates.Builder):
    """the frozen Builder, with the name veto added to every unit it makes"""

    def __init__(self, model, anchor, pool, units_per_layer, name_col, name_exp, const_col):
        super().__init__(model, anchor, pool, units_per_layer)
        self.name_col, self.name_exp, self.const_col = name_col, name_exp, const_col
        self.veto_K = []

    def unit(self, gate_lin, up_lin, down):
        u = super().unit(gate_lin, up_lin, down)
        if self.name_col in u['gate'] or self.const_col in u['gate']:
            raise Refused('a gate reads the name column or the constant column')
        an, shift = anchor_norm()
        hmax = h_code_max()
        G = sum(abs(w) * (an if c == self.anchor else hmax) for c, w in u['gate'].items())
        K = 1
        while 128 * K < G * (1 + Fraction(1, 128)) + 256:
            K *= 2
        gate = dict(u['gate'])
        gate[self.name_col] = Fraction(128 * K) / Fraction(2) ** (self.name_exp + shift)
        gate[self.const_col] = -Fraction(128 * K) / Fraction(2) ** (gates.CODE_EXP + shift)
        B = sum(abs(x) for x in gate.values())
        k = 0
        while Fraction(200) + 2 * self.m.d * B > Fraction(2) ** k * self.m.Kv:
            k += 1
        u['gate'], u['veto_exp'] = gate, k
        self.veto_K.append(K)
        return u


def no_answer_first(prog):
    """the states after place 1 renumbered: states without an answer first (fixed rule)"""
    S, OUT, D = prog['S'], list(prog['OUT']), prog['DELTA']
    order = [s for s in range(S) if OUT[s] is None] + [s for s in range(S) if OUT[s] is not None]
    new = {old: i for i, old in enumerate(order)}
    p = dict(prog)
    D1 = []
    for row in D[1]:
        D1.append({k: new[v] for k, v in row.items()} if isinstance(row, dict) else [new[v] for v in row])
    p['DELTA'] = dict(D)
    p['DELTA'][1] = D1
    p['OUT'] = [OUT[old] for old in order]
    return p


def readable_classes(prog, codes):
    """classes the reading cannot tell apart at a place are left out there: where a place has an implicit digit class (no
    column for it, as at the reading's fixed-format places) and the program also lists "other", the reading's exact domain
    has no "other" at that place (its layer-0 model refuses such a text), so "other" is left out of that place's tables"""
    p = dict(prog)
    C = {q: list(v) for q, v in prog['CLASSES'].items()}
    dropped = {}
    for q in range(1, int(prog['W']) + 1):
        missing = [k for k in C[q] if k not in codes[q]['cols']]
        if len(missing) > 1 and 'other' in missing:
            C[q] = [k for k in C[q] if k != 'other']
            dropped[q] = ['other']
    p['CLASSES'] = C
    return p, dropped


def program_codes(reading, W):
    """the reading's code map for the operand: program place p is reading place p + 1"""
    codes = {}
    for p in range(1, W + 1):
        e = reading['codes'][str(p + 1)]
        codes[p] = {'exp': int(e['exp']), 'cols': {k: int(c) for k, c in e['cols'].items()}}
    return codes


def build_program(prog, lib, reading, model, pool, const_col):
    """the units of one program with its name veto, in its own layers from reading['first_layer'] on"""
    first = int(reading['first_layer'])
    names = reading['codes']['1']
    key = 'letter_' + prog['LETTER']
    if key not in names['cols'] and 'name_' + prog['LETTER'] in names['cols']:
        key = 'name_' + prog['LETTER']          # a name of several letters, one token (the Qwen3-4B reading)
    if key not in names['cols']:
        raise Refused('name %r has no code column at place 1' % prog['LETTER'])
    B = VetoBuilder(model, int(reading['anchor']), pool, int(model.F), int(names['cols'][key]), int(names['exp']), const_col)
    codes = program_codes(reading, int(prog['W']))
    prog, dropped = readable_classes(prog, codes)
    B.dropped = dropped
    p = no_answer_first(prog) if prog['TEMPLATE'] == 'automaton' else prog
    if p['TEMPLATE'] == 'automaton':
        z, labels, layer, counts = gates.automaton_units(B, p, codes, first)
    else:
        z, labels, layer, counts, extra = gates.sums_units(B, p, codes, first)
    wu = gates.writer_units(B, z, labels, lib)
    stages = [B.layers.get(L, []) for L in range(first, layer)] + [wu]
    return stages, B


def build_file(progs, lib, reading, model=None, writer_layer=None, depth=None):
    """all programs of a linking file: stages placed side by side, every writer in the last layer. Without writer_layer or
    depth: the least number of layers at which every program fits (small files). Fixed depth, a parameter of the file chosen
    in advance: depth = the number of added layers, the reading layer included (writer_layer = depth - 1 names the writers'
    layer directly); every installation only fills free slots up to it, and a program that does not fit is refused, with the
    reason. A program the templates refuse is counted as refused with their reason; the others are installed."""
    if depth is not None:
        if writer_layer is not None and writer_layer != int(depth) - 1:
            raise Refused('depth %s and writer layer %s disagree' % (depth, writer_layer))
        writer_layer = int(depth) - 1
    m = model or kit.Model(os.path.join(lib['dir'], 'cert'))
    F = int(m.F)                                # units per layer: the model's MLP width
    first = int(reading['first_layer'])
    if hasattr(gates, 'marker_anchors'):        # a compiler version with the anchor norm as a parameter
        anchor, anchors = gates.marker_anchors(reading, m)
    else:                                       # the frozen compiler: one anchor, normalised to 32
        mr = reading['marker_row']
        row = [0] * m.d
        if isinstance(mr, dict):
            for c, v in mr.items():
                row[int(c)] = Fraction(int(v[0]), int(v[1]))
        else:
            row = [kit.value(b) for b in mr]
        if row[int(reading['anchor'])] != 1 or any(row[c] for c in range(m.d) if c != int(reading['anchor'])):
            raise Refused('the marker row must hold 1 at the anchor and 0 elsewhere (the gates read the anchor as 32)')
        anchor = int(reading['anchor'])
        anchors = [anchor]
    for e in reading['codes'].values():
        if int(e['exp']) != gates.CODE_EXP:
            raise Refused('reading codes at scale 2^%s; the gates expect 2^%d' % (e['exp'], gates.CODE_EXP))
    rcols = {int(c) for e in reading['codes'].values() for c in e['cols'].values()}
    rcols |= {int(c) for cols in reading.get('columns', {}).values() for c in cols}
    pool = [c for c in range(m.d) if m.veto[c] == 0 and c not in anchors and c not in rcols]
    # the constant column: one unit of layer 0 writes exactly 2^-14 there at every mark (and nothing at ordinary positions);
    # the reading's own when it has one (its unit then stands in the reading's layer 0), otherwise one added here
    cb = gates.Builder(m, anchor, [], F)
    if reading.get('constant_column') is not None:
        cc = reading['constant_column']
        const_col = int(cc['column'])
        if Fraction(int(cc['value'][0]), int(cc['value'][1])) != Fraction(2) ** gates.CODE_EXP:
            raise Refused('the reading\'s constant column holds %s, not 2^%d' % (cc['value'], gates.CODE_EXP))
        if m.veto[const_col] != 0 or const_col in anchors or const_col in {
                int(c) for e in reading['codes'].values() for c in e['cols'].values()}:
            raise Refused('the reading\'s constant column %d is a code column, the anchor or has a veto entry' % const_col)
        const_unit = None
    else:
        const_col, pool = pool[0], pool[1:]
        const_unit = cb.unit(Lin(1), Lin(1), {const_col: Fraction(2) ** gates.CODE_EXP / 128})
    if len({p['LETTER'] for p in progs}) != len(progs):
        raise Refused('two programs of the file have the same letter')
    built = []
    sq = {}
    refused = {}
    for prog in progs:
        try:
            stages, B = build_program(prog, lib, reading, m, pool, const_col)
            # uniform bound 1 for the file (FORMAT.md, BOUNDS.md): at a call only the called program's codes are written,
            # so the sum of squares at the mark is one code for each reading place, the constant, and this program's codes
            q = len(reading['codes']) + 1 + sum(int(hi) ** 2 for hi in B.code_max.values())
            if q > gates.CODE_SQ_BOUND:
                raise Refused('codes at the mark up to %d units squared, above the bound %d' % (q, gates.CODE_SQ_BOUND))
        except Refused as e:
            refused[prog['LETTER']] = 'templates: %s' % e      # counted as refused, with the compiler's reason
            continue
        sq[prog['LETTER']] = q
        built.append((prog, stages, B))
    if not built:
        raise Refused('no program of the file could be built: %s' % refused)
    if writer_layer is None:
        # small files: the least number of layers at which every program fits
        longest = max(len(st) for _, st, _ in built)
        for L_total in range(first + longest - 1, first + 40):
            place = install(built, first, L_total, F)
            if place is not None:
                break
        else:
            raise Refused('the programs do not fit into 40 layers')
    else:
        # fixed depth: the writer layer is fixed for the file in advance; a program that does not fit is refused
        L_total = int(writer_layer)
        if L_total < first:
            raise Refused('writer layer %d lies before the first gate layer %d' % (L_total, first))
        place, left = install_fixed(built, first, L_total, F)
        refused.update(left)
        built = [t for t in built if t[0]['LETTER'] in place]
    # the units of every layer in the order of installation: each program takes the next free slots
    layers = {first - 1: [const_unit]} if const_unit is not None else {}
    slots = {}
    for prog, stages, B in built:
        sl = {}
        for j, L in enumerate(place[prog['LETTER']]):
            start = len(layers.setdefault(L, []))
            layers[L].extend(stages[j])
            sl[L] = [start, start + len(stages[j])]
        slots[prog['LETTER']] = sl
    out = []
    for L in sorted(layers):
        us = []
        for u in layers[L]:
            us.append({'gate': {str(c): ex(v) for c, v in sorted(u['gate'].items()) if v},
                       'up': {str(c): ex(v) for c, v in sorted(u['up'].items()) if v},
                       'down': {str(c): ex(v) for c, v in sorted(u['down'].items()) if v},
                       'veto_exp': u['veto_exp']})
        out.append({'layer': L, 'units': us})
    summary = {'programs': [p['LETTER'] for p, _, _ in built],
               'layers': L_total + 1, 'units_per_layer': {L: len(layers.get(L, [])) for L in range(first, L_total + 1)},
               'layer0_units_added': 0 if const_unit is None else 1, 'constant_column': const_col,
               'constant_from_reading': const_unit is None,
               'placement': ('incremental, in the order of the program list' if writer_layer is None else
                             'fixed depth (writer layer %d, fixed in advance), incremental in the order of the program list'
                             % L_total),
               'writer_layer': L_total,
               'refused': refused,
               'per_program': {p['LETTER']: {'stages': [len(s) for s in st], 'layers': place[p['LETTER']],
                                             'slots': {str(L): v for L, v in sorted(slots[p['LETTER']].items())},
                                             'columns': sorted(B.used),
                                             'code_columns': len(B.used), 'largest_K': max(B.veto_K) if B.veto_K else None,
                                             'code_square_sum': sq[p['LETTER']],
                                             'code_max': {str(c): int(v) for c, v in sorted(B.code_max.items())},
                                             'classes_left_out': B.dropped}
                               for p, st, B in built},
               'columns_shared_between_programs': True,
               'distinct_code_columns': len(set().union(*[B.used for _, _, B in built]))}
    kc = lib.get('kernel_certified') or {}
    if kc.get('development'):                   # compiler_4b's development option (a DEV list instead of the kernel list)
        summary['development_build'] = '%s (%s, sha256 %s)' % (kc['note'], kc['file'], kc['sha256'])
    return {'layers': out, 'summary': summary,
            'columns': {p['LETTER']: sorted(B.used) for p, _, B in built}}


def install(built, first, L_total, F=UNITS_PER_LAYER):
    """installs the programs one after another, in the order of the list: a program's writer goes into layer L_total, its
    earlier stages as late as they fit into the slots still free; nothing installed before is moved. None if one does not fit"""
    load = {}
    place = {}
    for prog, stages, B in built:
        n = len(stages)
        at = [None] * n
        at[n - 1] = L_total
        if load.get(L_total, 0) + len(stages[-1]) > F:
            return None
        limit = L_total - 1
        for j in range(n - 2, -1, -1):
            L = limit
            while L >= first + j and load.get(L, 0) + len(stages[j]) > F:
                L -= 1
            if L < first + j:
                return None
            at[j] = L
            limit = L - 1
        for j, L in enumerate(at):
            load[L] = load.get(L, 0) + len(stages[j])
        place[prog['LETTER']] = at
    return place


def install_fixed(built, first, L_total, F=UNITS_PER_LAYER):
    """fixed depth: installs the programs one after another, in the order of the list, into the slots still free in the
    layers first..L_total (writer in L_total, earlier stages as late as they fit); nothing installed before is moved, and a
    program that does not fit is refused with the reason. Returns (place, refused)"""
    load = {}
    place = {}
    refused = {}
    for prog, stages, B in built:
        letter = prog['LETTER']
        n = len(stages)
        if first + n - 1 > L_total:
            refused[letter] = 'placement: needs %d gate layers, the file has %d' % (n, L_total - first + 1)
            continue
        if load.get(L_total, 0) + len(stages[-1]) > F:
            refused[letter] = 'placement: writer layer %d full (%d units needed, %d free)' % (
                L_total, len(stages[-1]), F - load.get(L_total, 0))
            continue
        at = [None] * n
        at[n - 1] = L_total
        limit = L_total - 1
        why = None
        for j in range(n - 2, -1, -1):
            L = limit
            while L >= first + j and load.get(L, 0) + len(stages[j]) > F:
                L -= 1
            if L < first + j:
                why = 'placement: stage %d of %d (%d units) finds no layer with room among layers %d..%d' % (
                    j + 1, n, len(stages[j]), first + j, limit)
                break
            at[j] = L
            limit = L - 1
        if why:
            refused[letter] = why
            continue
        for j, L in enumerate(at):
            load[L] = load.get(L, 0) + len(stages[j])
        place[letter] = at
    return place, refused


def ex(x):
    x = Fraction(x)
    kit.bits(x)
    return [x.numerator, x.denominator]

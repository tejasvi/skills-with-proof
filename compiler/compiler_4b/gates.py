"""Gate templates of the compiler: the automaton, the bounded sums with their lookup, and the answer writer.

Every template is built from one kind of SwiGLU unit at the marker. Its gate is 128 times a whole number, so the contract's
SiLU clauses make the activation exact (0 at or below -128 and at 0, the gate itself at or above 128). Its up value is a
whole number, the product is a whole multiple of 128 with at most 8 significant bits, and the down rows add a few such
products exactly (the contract's 24-bit sums).

Evaluation of a table at an integer (the ramps of the earlier paper's sum design, "gates that pick one value of an
integer"). For an integer z in [0, n-1] and any g on [0, n-1]:
    g(z) = g(0) + sum_{x=0}^{n-2} max(z - x, 0) * D2g(x),   D2g(x) = g(x+1) - 2 g(x) + g(x-1),   g(-1) := g(0).
One unit per term: the constant unit (gate 128, up g(0)) and one ramp per x (gate 128 (z - x), up D2g(x)). A unit whose up
is identically 0 is left out. z and the values of g may both be linear in the codes at the marker, so one layer can
evaluate a table that is itself computed, for example the transition function picked by the classes that were read.

Template 1 (automaton): the transition at a place is linear in the one-hot class code of that place. Pairs of places are
composed by evaluation (S units for each state), the state is carried as one integer, and a tree of compositions reaches
the end state in ceil(log2 W) layers after the first layer that reads the codes; the answer writer adds one more.
Template 2 (sums): the sums are linear in the class codes. A joint index of the sums, or a tree of reductions modulo the
period of the lookup, is evaluated in the same way.
Answer writer: evaluates the answer vectors at the final integer; the down rows write 2^eZ u(label) exactly, which the
answer heads' certificates require at the marker (Held with eZ = 40; every other entry stays at most 1 in size).

Entry point for the driver: build(prog, lib, reading) -> {"layers": [...], "columns": {...}, "summary": {...}}.
"""
import math, os
from fractions import Fraction

import kit

CODE_EXP = -14             # my codes hold value * 2^CODE_EXP at the marker; small, so the norm factor stays near the anchor's
ANCHOR_NORM = 32           # an anchor entry of the marker row (1.0) after RMSNorm: sqrt(d / k) for k anchor entries (set_norm)
NORM_SHIFT = 5             # log2(ANCHOR_NORM): a column holding integer * 2^e is normalised to integer * 2^(e + NORM_SHIFT)
MAX_RANGE = 256            # an evaluated integer takes at most 256 values (gates 128 (z - x) stay bf16-exact)
CODE_SQ_BOUND = 2 ** 19    # sum over all codes at the marker of (largest value)^2: keeps RMSNorm exact (FORMAT.md)
SUM_UNITS = 2 ** 24        # 24-bit accumulation of the down rows


class Refused(Exception):
    pass


def set_norm(d, k):
    """the marker row holds 1.0 at k anchor entries and 0 elsewhere, so each anchor entry normalises to sqrt(d / k) (times
    1 - t, which rms_tight removes): that value must be a power of two (32 for Qwen3-0.6B with one anchor, 16 for Qwen3-4B
    with ten)"""
    global ANCHOR_NORM, NORM_SHIFT
    n = math.isqrt(d // k) if k > 0 and d % k == 0 else 0
    if n < 1 or n * n * k != d or n & (n - 1):
        raise Refused('%d anchor entries in %d columns do not normalise to a power of two' % (k, d))
    ANCHOR_NORM, NORM_SHIFT = n, n.bit_length() - 1


def marker_anchors(reading, m):
    """the anchor the gates read and every anchor entry of the marker row (reading["anchors"], else the anchor alone); the
    marker row must hold exactly 1.0 there and 0 elsewhere. Sets the norm of the anchor entries."""
    anchor = int(reading['anchor'])
    anchors = sorted({int(a) for a in reading.get('anchors', [anchor])})
    mr = reading['marker_row']
    row = [0] * m.d
    if isinstance(mr, dict):
        for c, v in mr.items():
            row[int(c)] = Fraction(int(v[0]), int(v[1]))
    else:
        row = [kit.value(b) for b in mr]
    if anchor not in anchors or any(row[c] != (1 if c in anchors else 0) for c in range(m.d)):
        raise Refused('the marker row must hold 1 at the %d anchor entries and 0 elsewhere' % len(anchors))
    set_norm(m.d, len(anchors))
    return anchor, anchors


def sigbits(n):
    """number of significant bits of a whole number"""
    n = abs(int(n))
    if n == 0:
        return 0
    while n % 2 == 0:
        n //= 2
    return n.bit_length()


# ------------------------------------------------------------------------------------------------ linear forms
class Lin:
    """a whole-number-valued linear form of the codes at the marker: const + sum coef * (integer held in a column).
    terms: {column: (coef, exp)}, where the column holds integer * 2^exp; coefficients are Fractions (whole numbers in use).
    vals: the set of values the form can take on the inputs of the program (None: unknown, then [lo, hi] is used)."""

    def __init__(self, const=0, terms=None, lo=None, hi=None, vals=None):
        self.const = Fraction(const)
        self.terms = {c: ke for c, ke in dict(terms or {}).items() if ke[0] != 0}
        if not self.terms and vals is None and lo is None:
            vals = {self.const}             # a constant
        self.vals = None if vals is None else frozenset(vals)
        if self.vals is not None:
            self.lo, self.hi = min(self.vals), max(self.vals)
        else:
            self.lo, self.hi = lo, hi

    def is_zero(self):
        return self.const == 0 and all(c == 0 for c, _ in self.terms.values())

    def scaled(self, a):
        if self.vals is not None:
            return Lin(self.const * a, {c: (k * a, e) for c, (k, e) in self.terms.items()}, vals={v * a for v in self.vals})
        if self.lo is None:
            return Lin(self.const * a, {c: (k * a, e) for c, (k, e) in self.terms.items()})
        if self.hi - self.lo <= 4096:
            return Lin(self.const * a, {c: (k * a, e) for c, (k, e) in self.terms.items()},
                       vals={v * a for v in range(int(self.lo), int(self.hi) + 1)})
        return Lin(self.const * a, {c: (k * a, e) for c, (k, e) in self.terms.items()},
                   lo=min(self.lo * a, self.hi * a), hi=max(self.lo * a, self.hi * a))

    def plus(self, other, vals=None, lo=None, hi=None):
        t = dict(self.terms)
        for c, (k, e) in other.terms.items():
            if c in t:
                assert t[c][1] == e
                t[c] = (t[c][0] + k, e)
            else:
                t[c] = (k, e)
        t = {c: ke for c, ke in t.items() if ke[0] != 0}
        if vals is None and lo is None and self.lo is not None and other.lo is not None:
            if self.vals is not None and other.vals is not None and len(self.vals) * len(other.vals) <= 4096 and not (
                    set(self.terms) & set(other.terms)):
                vals = {a + b for a in self.vals for b in other.vals}
            else:
                lo, hi = self.lo + other.lo, self.hi + other.hi
        if not t:
            vals, lo, hi = None, None, None
        return Lin(self.const + other.const, t, lo=lo, hi=hi, vals=vals)

    def weights(self, scale):
        """row entries {column: Fraction} so that the row times the normalised marker row = scale * (this form);
        a column holding integer * 2^e is normalised to integer * 2^(e + NORM_SHIFT), the anchor to ANCHOR_NORM"""
        w = {}
        for c, (k, e) in self.terms.items():
            if k:
                w[c] = Fraction(scale) * k / Fraction(2) ** (e + NORM_SHIFT)
        return w, Fraction(scale) * self.const / ANCHOR_NORM

    def values(self):
        if self.vals is not None:
            return sorted(self.vals)
        return list(range(int(self.lo), int(self.hi) + 1))


def stored(col, exp, lo, hi, B=None):
    if B is not None:
        B.code_max[col] = max(abs(int(lo)), abs(int(hi)))
    return Lin(0, {col: (Fraction(1), exp)}, lo=lo, hi=hi)


# ------------------------------------------------------------------------------------------------ units
class Builder:
    """collects MLP units per layer, hands out code columns, and keeps every unit within the exactness rules"""

    def __init__(self, model, anchor, pool, units_per_layer):
        self.m, self.anchor, self.pool = model, anchor, list(pool)
        self.units_per_layer = units_per_layer
        self.layers = {}              # layer -> list of units
        self.columns = {}             # owner -> columns
        self.used = set()
        self.code_max = {}            # column -> largest whole number it can hold
        self.and_units = 0            # AND units (only the tree variant of the sums lookup makes them)
        self.notes = []

    def take(self, n, owner):
        free = [c for c in self.pool if c not in self.used]
        if len(free) < n:
            raise Refused('%d code columns asked by %s, %d free' % (n, owner, len(free)))
        got = free[:n]
        self.used.update(got)
        self.columns.setdefault(owner, []).extend(got)
        return got

    def free_units(self, layer):
        return self.units_per_layer - len(self.layers.get(layer, []))

    def unit(self, gate_lin, up_lin, down):
        """one unit: gate = 128 * gate_lin (whole number) at the marker, up = up_lin, down = {column: Fraction}"""
        gw, ga = gate_lin.weights(128)
        uw, ua = up_lin.weights(1)
        gate = dict(gw)
        if ga:
            gate[self.anchor] = gate.get(self.anchor, 0) + ga
        up = dict(uw)
        if ua:
            up[self.anchor] = up.get(self.anchor, 0) + ua
        for c in gate:
            if c != self.anchor and self.m.veto[c] != 0:
                raise Refused('a gate reads column %d, where the veto is not 0' % c)
        B = sum(abs(x) for x in gate.values())
        # BlockOK for gate rows: 200 + 2 d B <= 2^k Kv
        k = 0
        while Fraction(200) + 2 * self.m.d * B > Fraction(2) ** k * self.m.Kv:
            k += 1
        return {'gate': gate, 'up': up, 'down': dict(down), 'veto_exp': k}

    def add(self, layer, units):
        self.layers.setdefault(layer, []).extend(units)

    def to_json(self):
        def ex(x):
            x = Fraction(x)
            kit.bits(x)       # refuses a value that is not a bf16 number
            return [x.numerator, x.denominator]
        out = []
        for L in sorted(self.layers):
            us = []
            for u in self.layers[L]:
                us.append({'gate': {str(c): ex(v) for c, v in sorted(u['gate'].items()) if v},
                           'up': {str(c): ex(v) for c, v in sorted(u['up'].items()) if v},
                           'down': {str(c): ex(v) for c, v in sorted(u['down'].items()) if v},
                           'veto_exp': u['veto_exp']})
            out.append({'layer': L, 'units': us})
        return out


def split8(n):
    """whole number -> parts with at most 8 significant bits each, adding up to it"""
    n = int(n)
    parts = []
    while n:
        s = -1 if n < 0 else 1
        a = abs(n)
        hb = a.bit_length()
        top = (a >> max(0, hb - 8)) << max(0, hb - 8)
        parts.append(s * top)
        n -= s * top
    return parts


def check_products(z, up_parts, n_on):
    """every product of a unit that is on: 128 * a * b with a in [1, n_on] and b a value of the up part; it must be a
    bf16 number (at most 8 significant bits)"""
    for part in up_parts:
        vals = part.values()
        for a in range(1, n_on + 1):
            for b in vals:
                if sigbits(a * b) > 8:
                    return False
    return True


def evaluate(B, z, table, out_col, out_exp, owner, scale_down=None):
    """units that write g(z) * 2^out_exp into out_col, for z (a Lin with values in [0, n-1]) and table = [g(0), ..., g(n-1)]
    (each a Lin). Returns the units (not yet placed)."""
    n = len(table)
    zl = z.lo if z.lo is not None else 0
    zh = z.hi if z.hi is not None else n - 1
    if zl < 0 or zh > n - 1:
        raise Refused('%s: an evaluated integer can take %s..%s, outside 0..%d' % (owner, zl, zh, n - 1))
    if n > MAX_RANGE:
        raise Refused('%s: an evaluated integer takes %d values (at most %d)' % (owner, n, MAX_RANGE))
    down_w = Fraction(2) ** out_exp / 128 if scale_down is None else scale_down
    units = []
    if all(not g.terms for g in table):
        # a fixed table: the ramps carry up = 1 and the table's second differences go into the down rows, so every unit's
        # product stays 128 * a (at most 8 significant bits) however large the differences are
        g = [int(x.const) for x in table]
        if g[0]:
            units += [B.unit(Lin(1), Lin(1), {out_col: down_w * part}) for part in split8(g[0])]
        for x in range(0, n - 1):
            if x >= zh:
                break
            d2 = g[x + 1] - 2 * g[x] + (g[x - 1] if x >= 1 else g[0])
            if d2:
                units += [B.unit(z.plus(Lin(-x)), Lin(1), {out_col: down_w * part}) for part in split8(d2)]
        return units
    if not table[0].is_zero():
        units.append(B.unit(Lin(1), table[0], {out_col: down_w}))
    for x in range(0, n - 1):
        if x >= zh:
            break              # z never exceeds zh, so ramps at x >= zh are always off
        gm1 = table[x - 1] if x >= 1 else table[0]
        d2 = table[x + 1].plus(table[x].scaled(-2)).plus(gm1)
        if d2.is_zero():
            continue
        gate = z.plus(Lin(-x))
        n_on = int(zh) - x
        parts = [d2]
        if not check_products(gate, parts, n_on):
            parts = [p for p in (table[x + 1], gm1, table[x].scaled(-2)) if not p.is_zero()]
            if not check_products(gate, parts, n_on):
                raise Refused('%s: a product of a ramp and its up value has more than 8 significant bits' % owner)
        for p in parts:
            units.append(B.unit(gate, p, {out_col: down_w}))
    return units


def onehot_units(B, z, n, cols, out_exp):
    """units that write [z = t] 2^out_exp into cols[t] for t = 0..n-1 (z a Lin with values in [0, n-1]):
    [z = t] = max(z-t+1, 0) - 2 max(z-t, 0) + max(z-t-1, 0), from the ramps x = -1..n-1 (up 1)"""
    w = Fraction(2) ** out_exp / 128
    units = []
    for x in range(-1, n):
        down = {}
        for t_, coef in ((x + 1, 1), (x, -2), (x - 1, 1)):
            if 0 <= t_ < n:
                down[cols[t_]] = w * coef
        if down:
            units.append(B.unit(z.plus(Lin(-x)), Lin(1), down))
    return units


def place_jobs(B, start_layer, jobs):
    """put the jobs (lists of units) of one level into layers from start_layer on; returns the last layer used"""
    L = start_layer
    last = start_layer
    for units in jobs:
        if len(units) > B.units_per_layer:
            raise Refused('one evaluation needs %d units, more than a layer has' % len(units))
        if B.free_units(L) < len(units):
            L += 1
        B.add(L, units)
        last = max(last, L)
    return last


# ------------------------------------------------------------------------------------------------ class codes
def place_forms(codes, p, classes, table_of_class):
    """Lin of a quantity that depends on the class at place p: table_of_class(k) for class index k.
    codes[p] = {"exp": e, "cols": {class name: column}}; a class without a column is the implicit one (at most one)."""
    cp = codes[p]
    implicit = [k for k, name in enumerate(classes) if name not in cp['cols']]
    if len(implicit) > 1:
        raise Refused('place %d: classes %s have no code column' % (p, [classes[k] for k in implicit]))
    base = table_of_class(implicit[0]) if implicit else 0
    terms = {}
    for k, name in enumerate(classes):
        if name in cp['cols']:
            c = table_of_class(k) - base
            if c:
                terms[int(cp['cols'][name])] = (Fraction(c), int(cp['exp']))
    vals = {table_of_class(k) for k in range(len(classes))}
    return Lin(base, terms, vals=vals)


def entry(row, k, name):
    """a table row indexed by class name (dict) or by class index (list)"""
    return row[name] if isinstance(row, dict) else row[k]


# ------------------------------------------------------------------------------------------------ Template 1: automaton
def automaton_units(B, prog, codes, first_layer):
    W, S, START = prog['W'], prog['S'], prog['START']
    C, D, OUT = prog['CLASSES'], prog['DELTA'], prog['OUT']

    def phi(p):
        """the transition function of place p: S forms, value s -> DELTA[p][s][class]"""
        return [place_forms(codes, p, C[p], (lambda k, s=s: entry(D[p][s], k, C[p][k]))) for s in range(S)]

    # text order: place W first; the state after place W is linear in its codes
    state = phi(W)[START]
    funcs = [('lin', phi(p)) for p in range(W - 1, 0, -1)]
    objs = [('state_lin', state)] + funcs
    layer = first_layer
    level = 0
    counts = []
    while len(objs) > 1:
        level += 1
        new, jobs = [], []
        i = 0
        while i < len(objs):
            if i + 1 >= len(objs):
                new.append(objs[i])
                i += 1
                continue
            a, b = objs[i], objs[i + 1]
            g = b[1]
            if a[0].startswith('state'):
                col = B.take(1, 'automaton state')[0]
                jobs.append(evaluate(B, a[1], g, col, CODE_EXP, 'automaton level %d' % level))
                new.append(('state', stored(col, CODE_EXP, 0, S - 1, B)))
            else:
                cols = B.take(S, 'automaton function')
                for s in range(S):
                    jobs.append(evaluate(B, a[1][s], g, cols[s], CODE_EXP, 'automaton level %d' % level))
                new.append(('fn', [stored(cols[s], CODE_EXP, 0, S - 1, B) for s in range(S)]))
            i += 2
        last = place_jobs(B, layer, jobs)
        counts.append(sum(len(j) for j in jobs))
        objs = new
        layer = last + 1
    kind, z = objs[0]
    if kind == 'state_lin':                # W = 1: store the state so that the writer reads one column
        col = B.take(1, 'automaton state')[0]
        ident = [Lin(s) for s in range(S)]
        last = place_jobs(B, layer, [evaluate(B, z, ident, col, CODE_EXP, 'automaton store')])
        counts.append(len(B.layers[last]))
        z = stored(col, CODE_EXP, 0, S - 1, B)
        layer = last + 1
    labels = [OUT[s] for s in range(S)]
    return z, labels, layer, counts


# ------------------------------------------------------------------------------------------------ Template 2: sums
def period(f, lo, hi):
    for M in range(1, hi - lo + 2):
        if all(f(s) == f(s - M) for s in range(lo + M, hi + 1)):
            return M
    return None


def sums_units(B, prog, codes, first_layer):
    W, C, VAL, LOOKUP = prog['W'], prog['CLASSES'], prog['VALUES'], prog['LOOKUP']
    val = lambda p, k: entry(VAL[p], k, C[p][k])
    m = len(val(1, 0))
    sums = []
    for i in range(m):
        tot = Lin(0, lo=0, hi=0)
        for p in range(1, W + 1):
            f = place_forms(codes, p, C[p], (lambda k, p=p, i=i: val(p, k)[i]))
            tot = tot.plus(f)
        sums.append(tot)
    P = lookup_plan_of(prog)
    extra = {'sum_classes': list(P['sum_classes']), 'stages': [list(s) for s in P['stages']]}
    counts = []
    if m > 1:
        if os.environ.get('GATES_LOOKUP') == 'tree':          # the tree-and-AND variant: an option, off for the bar
            z, labels, layer, c, x = lookup_tree(B, prog, codes, sums, val, first_layer)
            x.update(extra, variant='tree and AND units (not the fixed rule)')
            return z, labels, layer, c, x
        return plan_units(B, sums, P, first_layer, extra)
    lo, hi = int(sums[0].lo), int(sums[0].hi)
    if hi - lo + 1 <= MAX_RANGE:
        # one sum: the writer evaluates the labels at the sum itself (its classes and their labels in one table)
        cmap, final = P['sum_maps'][0], P['final_map']
        z = sums[0].plus(Lin(-lo, lo=-lo, hi=-lo))
        z.lo, z.hi, z.vals = 0, hi - lo, None
        labels = fill_reached([final[cmap[v]] if v in cmap else None for v in range(lo, hi + 1)],
                              [v in cmap for v in range(lo, hi + 1)])
        extra['kind'] = 'one sum'
        return z, labels, first_layer, counts, extra
    f = lambda s: LOOKUP((s,))
    M = period(f, lo, hi)
    if M is None or 2 * (M - 1) + 1 > MAX_RANGE:
        raise Refused('sums: range %d..%d (more than %d values) and the lookup has no period of at most %d'
                      % (lo, hi, MAX_RANGE, MAX_RANGE // 2))
    # groups of places whose partial sums take at most MAX_RANGE values, each reduced modulo M
    groups, cur, crange = [], [], 0
    for p in range(1, W + 1):
        # the lookup depends on the sum only modulo M, so each place may give its value modulo M
        fp = place_forms(codes, p, C[p], (lambda k, p=p: val(p, k)[0] % M))
        r = int(fp.hi - fp.lo)
        if cur and crange + r + 1 > MAX_RANGE:
            groups.append(cur)
            cur, crange = [], 0
        cur.append((p, fp))
        crange += r
    groups.append(cur)
    layer = first_layer
    jobs, residues = [], []
    for gi, g in enumerate(groups):
        tot = Lin(0, lo=0, hi=0)
        for _, fp in g:
            tot = tot.plus(fp)
        glo = int(tot.lo)
        z = tot.plus(Lin(-glo, lo=-glo, hi=-glo))
        n = int(tot.hi - tot.lo) + 1
        col = B.take(1, 'sums residue')[0]
        table = [Lin((x + glo) % M) for x in range(n)]
        jobs.append(evaluate(B, z, table, col, CODE_EXP, 'sums group %d' % gi))
        residues.append(stored(col, CODE_EXP, 0, M - 1, B))
    last = place_jobs(B, layer, jobs)
    counts.append(sum(len(j) for j in jobs))
    layer = last + 1
    rounds = []
    while len(residues) > 2:
        new, jobs = [], []
        for i in range(0, len(residues), 2):
            if i + 1 >= len(residues):
                new.append(residues[i])
                continue
            z = residues[i].plus(residues[i + 1], lo=0, hi=2 * M - 2)
            col = B.take(1, 'sums residue')[0]
            table = [Lin(x % M) for x in range(2 * M - 1)]
            jobs.append(evaluate(B, z, table, col, CODE_EXP, 'sums reduction'))
            new.append(stored(col, CODE_EXP, 0, M - 1, B))
        last = place_jobs(B, layer, jobs)
        counts.append(sum(len(j) for j in jobs))
        layer = last + 1
        residues = new
        rounds.append(len(residues))
    # the writer evaluates the labels at the sum of the last two residues (or at the one residue)
    if len(residues) == 2:
        z = residues[0].plus(residues[1], lo=0, hi=2 * M - 2)
        n = 2 * M - 1
    else:
        z = residues[0]
        n = M
    rep = {}
    for s in range(lo, hi + 1):
        rep.setdefault(s % M, s)
    labels = [f(rep[x % M]) if (x % M) in rep else None for x in range(n)]
    extra.update(kind='one sum, residues modulo %d' % M,
                 period={'M': M, 'groups': [[p for p, _ in g] for g in groups], 'rounds': rounds})
    return z, labels, layer, counts, extra


def lookup_plan_of(prog):
    """the fixed lookup rule's plan: given by the driver (prog['_LOOKUP_PLAN']) or computed with the same module"""
    P = prog.get('_LOOKUP_PLAN')
    if P is None:
        import lookup_plan
        try:
            P = lookup_plan.plan(prog['W'], prog['CLASSES'], prog['VALUES'], prog['LOOKUP'])
        except lookup_plan.PlanRefused as e:
            raise Refused('sums: %s' % e)
    return P


def fill(labels):
    """labels of values that no input reaches copy their neighbour (fewer units; never read)"""
    out, last = [], None
    for x in labels:
        last = x if x is not None else last
        out.append(last)
    first = next((x for x in out if x is not None), None)
    return [x if x is not None else first for x in out]


def fill_reached(labels, reached):
    """the writer's labels (rule fillR): at an index that some input reaches, its own label, None included (no answer: the
    writer writes the zero vector there); at an index that no input reaches, the label of the nearest reached index below it
    whose label is not None, else the first such label (fewer units; never read). When no reached index has the label
    None, this is fill() of the same list."""
    out, last = [], None
    for x, r in zip(labels, reached):
        if r:
            out.append(x)
            last = x if x is not None else last
        else:
            out.append(last)
    first = next((x for x, r in zip(labels, reached) if r and x is not None), None)
    return [x if (r or x is not None) else first for x, r in zip(out, reached)]


def plan_units(B, sums, P, first_layer, extra):
    """the fixed rule: each sum reduced to its classes, then the classes combined in mixed radix in the order of the sums,
    stage by stage (joint index a * n_b + b, at most MAX_RANGE values, then a fixed table of classes); the answer writer
    evaluates the labels at the joint index of the last stage"""
    m = len(sums)
    cls_codes = []
    for i, s in enumerate(sums):
        cmap, n = P['sum_maps'][i], P['sum_classes'][i]
        lo, hi = int(s.lo), int(s.hi)
        z = s.plus(Lin(-lo, lo=-lo, hi=-lo))
        z.lo, z.hi, z.vals = 0, hi - lo, None
        if n == hi - lo + 1 and all(cmap.get(v) == v - lo for v in range(lo, hi + 1)):
            cls_codes.append((z, n, first_layer))
            continue
        if hi - lo + 1 > MAX_RANGE:
            raise Refused('sums: sum %d takes %d values; its classes cannot be read in one evaluation (at most %d)'
                          % (i, hi - lo + 1, MAX_RANGE))
        table, last = [], 0
        for v in range(lo, hi + 1):
            last = cmap.get(v, last)
            table.append(Lin(last))
        col = B.take(1, 'sums classes')[0]
        layer = place_jobs(B, first_layer, [evaluate(B, z, table, col, CODE_EXP, 'sums classes of sum %d' % (i + 1))])
        cls_codes.append((stored(col, CODE_EXP, 0, n - 1, B), n, layer + 1))
    acc, n_acc, ready_acc = cls_codes[0]
    for i in range(1, m):
        b, n_b, ready_b = cls_codes[i]
        prod = n_acc * n_b
        if prod > MAX_RANGE:
            raise Refused('sums: stage %d joins %d x %d classes (at most %d values)' % (i, n_acc, n_b, MAX_RANGE))
        z = acc.scaled(n_b).plus(b, lo=0, hi=prod - 1)
        smap = P['stage_maps'][i - 1]
        ready = max(ready_acc, ready_b)
        if i == m - 1:
            labels = fill_reached([P['final_map'][smap[j]] if j in smap else None for j in range(prod)],
                                  [j in smap for j in range(prod)])
            extra['kind'] = 'stages in the order of the sums (the last one read by the answer writer)'
            return z, labels, ready, [], extra
        n_after = P['stages'][i - 1][2]
        table, last = [], 0
        for j in range(prod):
            last = smap.get(j, last)
            table.append(Lin(last))
        col = B.take(1, 'sums stage')[0]
        layer = place_jobs(B, ready, [evaluate(B, z, table, col, CODE_EXP, 'sums stage %d' % i)])
        acc, n_acc, ready_acc = stored(col, CODE_EXP, 0, n_after - 1, B), n_after, layer + 1
    raise Refused('sums: no stage')


def lookup_tree(B, prog, codes, sums, val, first_layer):
    """several sums with a joint lookup. Every node of a tree over the sums holds a class code: the classes of its partial
    tuples, merged greedily while they give the same answer on every reachable completion they share, so that the answer is
    always a function of the node's class and the raw values of the sums outside it (checked; refused otherwise). Leaves
    reduce one sum each; a pair of nodes is combined through its joint index (at most MAX_RANGE values) and a fixed table,
    or, when the joint index is larger, through one-hot codes of both and one AND unit for each reachable pair of classes."""
    W, C, LOOKUP = prog['W'], prog['CLASSES'], prog['LOOKUP']
    m = len(sums)
    reach = {tuple([0] * m)}
    for p in range(1, W + 1):
        opts = {tuple(val(p, k)) for k in range(len(C[p]))}
        reach = {tuple(a_ + b_ for a_, b_ in zip(r, o)) for r in reach for o in opts}
        if len(reach) > 2000000:
            raise Refused('sums: more than 2,000,000 reachable tuples of sums')
    reach = sorted(reach)
    # the classes are computed on a universe of tuples: the whole box of the sums' ranges when it is small (the lookup is a
    # function of every tuple there), else the reachable tuples only; equal answers on equal completions over the universe
    # make every merge exact and transitive, so a pair of classes always determines the class of the pair
    los = [int(s.lo) for s in sums]
    his = [int(s.hi) for s in sums]
    box = 1
    for lo_, hi_ in zip(los, his):
        box *= hi_ - lo_ + 1
    if box <= 2000000:
        import itertools
        universe = list(itertools.product(*[range(lo_, hi_ + 1) for lo_, hi_ in zip(los, his)]))
    else:
        universe = reach

    def look(r):
        try:
            return LOOKUP(r)
        except Exception:
            return None
    lab = {r: look(r) for r in universe}

    def merge(idx, key_of):
        """class index of every tuple of the universe: tuples with the same key form one candidate; two candidates are one
        class when they give the same answers on the same completions (raw values of the sums outside idx)"""
        rest = [i for i in range(m) if i not in idx]
        fun = {}
        for r in universe:
            k = key_of[r]
            comp = tuple(r[i] for i in rest)
            f = fun.setdefault(k, {})
            if comp in f and f[comp] != lab[r]:
                raise Refused('sums: the classes of sums %s do not determine the answer' % (idx,))
            f[comp] = lab[r]
        order, cls_of_key = {}, {}
        for k in sorted(fun, key=repr):
            sig = frozenset(fun[k].items())
            cls_of_key[k] = order.setdefault(sig, len(order))
        return {r: cls_of_key[key_of[r]] for r in universe}, len(order)

    nodes = []                       # (sums covered, code Lin with values 0..n-1, n, ready layer, class of each tuple)
    for i, s in enumerate(sums):
        lo, hi = int(s.lo), int(s.hi)
        if hi - lo + 1 > MAX_RANGE:
            raise Refused('sums: sum %d takes %d values (at most %d)' % (i, hi - lo + 1, MAX_RANGE))
        cls, n = merge((i,), {r: (r[i],) for r in universe})
        z = s.plus(Lin(-lo, lo=-lo, hi=-lo))
        z.lo, z.hi, z.vals = 0, hi - lo, None
        if n == hi - lo + 1 and all(cls[r] == r[i] - lo for r in universe):
            nodes.append(((i,), z, n, first_layer, cls))
            continue
        value_cls = {r[i]: cls[r] for r in universe}
        table, last = [], 0
        for v in range(lo, hi + 1):
            last = value_cls.get(v, last)
            table.append(Lin(last))
        col = B.take(1, 'sums classes')[0]
        layer = place_jobs(B, first_layer, [evaluate(B, z, table, col, CODE_EXP, 'sums classes of sum %d' % i)])
        nodes.append(((i,), stored(col, CODE_EXP, 0, n - 1, B), n, layer + 1, cls))
    while True:
        best = None
        for x in range(len(nodes)):
            for y in range(x + 1, len(nodes)):
                key = (nodes[x][2] * nodes[y][2], max(nodes[x][3], nodes[y][3]))
                if best is None or key < best[0]:
                    best = (key, x, y)
        (prod, ready), x, y = best
        A, Bn = nodes[x], nodes[y]
        idx = A[0] + Bn[0]
        rest_nodes = [nd for j, nd in enumerate(nodes) if j not in (x, y)]
        jkey = {r: A[4][r] + A[2] * Bn[4][r] for r in universe}
        if rest_nodes:
            cls, n = merge(idx, jkey)
            if n > MAX_RANGE:
                raise Refused('sums: %d classes for the sums %s (at most %d)' % (n, idx, MAX_RANGE))
            names = None
        else:
            names = sorted({lab[r] for r in reach if lab[r] is not None})
            cls = {r: (names.index(lab[r]) if lab[r] is not None else 0) for r in reach}
            n = max(1, len(names))
        j_cls = {}
        for r in reach:                       # only reachable tuples need units; they must agree on every joint value
            if j_cls.setdefault(jkey[r], cls[r]) != cls[r]:
                raise Refused('sums: the classes of sums %s do not determine the answer' % (idx,))
        if prod <= MAX_RANGE:
            z = A[1].plus(Bn[1].scaled(A[2]), lo=0, hi=prod - 1)
            if not rest_nodes:
                labels, last = [], names[0] if names else None
                for j in range(prod):
                    if j in j_cls:
                        last = names[j_cls[j]] if names else None
                    labels.append(last)
                return z, labels, ready, [], {'kind': 'lookup tree over %d sums' % m}
            table, last = [], 0
            for j in range(prod):
                last = j_cls.get(j, last)
                table.append(Lin(last))
            col = B.take(1, 'sums classes')[0]
            layer = place_jobs(B, ready, [evaluate(B, z, table, col, CODE_EXP, 'sums classes of sums %s' % (idx,))])
            nodes = rest_nodes + [(idx, stored(col, CODE_EXP, 0, n - 1, B), n, layer + 1, cls)]
            continue
        # one-hot codes of both, then one AND unit for every reachable pair of classes; at most one of them is on, so they may
        # be spread over several layers (the answer writer only when it fits one layer, since it must come last)
        oh, jobs = [], []
        for nd in (A, Bn):
            cols = B.take(nd[2], 'sums one-hot')
            for c in cols:
                B.code_max[c] = 1
            jobs.append(onehot_units(B, nd[1], nd[2], cols, CODE_EXP))
            oh.append(cols)
        l1 = place_jobs(B, ready, jobs)
        ca, cb = oh

        def and_gate(j):
            return Lin(-1, {ca[j % A[2]]: (Fraction(1), CODE_EXP), cb[j // A[2]]: (Fraction(1), CODE_EXP)})
        if not rest_nodes and len(j_cls) <= B.units_per_layer:
            units = [('and', and_gate(j), names[k]) for j, k in sorted(j_cls.items()) if names]
            B.and_units += len(units)
            return ('and_writer', units), None, l1 + 1, [], {'kind': 'lookup tree over %d sums (last pair by AND units)' % m}
        col = B.take(1, 'sums classes')[0]
        units = [B.unit(and_gate(j), Lin(1), {col: Fraction(2) ** CODE_EXP / 128 * k}) for j, k in sorted(j_cls.items()) if k]
        B.and_units += len(units)
        chunks = [units[i:i + B.units_per_layer] for i in range(0, len(units), B.units_per_layer)] or [[]]
        layer = place_jobs(B, l1 + 1, chunks)
        code = stored(col, CODE_EXP, 0, n - 1, B)
        if not rest_nodes:
            return code, list(names), layer + 1, [], {'kind': 'lookup tree over %d sums (AND units, then the label index)' % m}
        nodes = rest_nodes + [(idx, code, n, layer + 1, cls)]


# ------------------------------------------------------------------------------------------------ answer writer
def uncertified(L, lib):
    """the reason for an answer label without a usable answer vector (a Qwen3-4B library takes its certification from the
    separate file kernel_certified_4b.txt, see compile.kernel_certified)"""
    lab = lib['answers']['labels']
    kc = lib.get('kernel_certified')
    if kc is not None and L in lab:
        return 'answer label %r: answer token %s not kernel-certified (%s)' % (
            L, lab[L]['token'], 'no file kernel_certified_4b.txt beside the library folder' if not kc['file'] else
            'not listed in %s, sha256 %s' % (kc['file'], kc['sha256']))
    return 'answer label %r has no certified answer vector' % (L,)


def writer_units(B, z, labels, lib):
    """units that write 2^eZ u(label(z)) at the marker; z a Lin with values in [0, len(labels) - 1]"""
    eZ = int(lib['answers']['eZ'])
    lab = lib['answers']['labels']
    vecs = []
    for L in labels:
        if L is None:
            vecs.append([0] * B.m.d)
        elif L not in lab or lab[L]['token'] not in lib['u']:
            raise Refused(uncertified(L, lib))
        else:
            u = list(lib['u'][lab[L]['token']])
            if any(int(x) != x or sigbits(x) > 8 or abs(x) > 2 ** 15 for x in u):
                raise Refused('answer label %r: an entry of its answer vector is not a whole number of at most 8 '
                              'significant bits' % (L,))
            vecs.append(u)
    n = len(labels)
    zl = z.lo if z.lo is not None else 0
    zh = int(z.hi if z.hi is not None else n - 1)
    w = Fraction(2) ** (eZ - 7)
    units = []
    if any(vecs[0]):
        units.append(B.unit(Lin(1), Lin(1), {c: w * vecs[0][c] for c in range(B.m.d) if vecs[0][c]}))
    total = [0] * B.m.d
    for x in range(0, n - 1):
        if x >= zh:
            break
        gm1 = vecs[x - 1] if x >= 1 else vecs[0]
        d2 = [vecs[x + 1][c] - 2 * vecs[x][c] + gm1[c] for c in range(B.m.d)]
        if not any(d2):
            continue
        for c in range(B.m.d):
            total[c] += abs(d2[c]) * (zh - x)
        units.append(B.unit(z.plus(Lin(-x)), Lin(1), {c: w * d2[c] for c in range(B.m.d) if d2[c]}))
    if max(total) + max(abs(x) for v in vecs for x in v) > SUM_UNITS:
        raise Refused('answer writer: the down sums exceed 24 bits')
    return units


# ------------------------------------------------------------------------------------------------ the driver's entry point
def reading_codes(reading):
    """{p: {"exp": e, "cols": {class: column}}} from the reading template's output"""
    if 'codes' in reading:
        out = {}
        for p, e in reading['codes'].items():
            out[int(p)] = {'exp': int(e['exp']), 'cols': {k: int(c) for k, c in e['cols'].items()}}
        return out
    raise Refused('the reading template gives no code map ("codes")')


def build(prog, lib, reading, model=None):
    m = model or kit.Model(os.path.join(lib['dir'], 'cert'))
    anchor, anchors = marker_anchors(reading, m)
    codes = reading_codes(reading)
    rcols = {int(c) for e in codes.values() for c in e['cols'].values()}
    rcols |= {int(c) for cols in reading.get('columns', {}).values() for c in cols}
    pool = [c for c in range(m.d) if m.veto[c] == 0 and c not in anchors and c not in rcols]
    B = Builder(m, anchor, pool, m.F - len(reading.get('units', [])))
    tpl = prog['TEMPLATE']
    first = int(reading.get('first_layer', 0))
    for e in codes.values():
        if int(e['exp']) != CODE_EXP:
            raise Refused('reading codes at scale 2^%s; the gates expect 2^%d' % (e['exp'], CODE_EXP))
    if tpl == 'automaton':
        z, labels, layer, counts = automaton_units(B, prog, codes, first)
        extra = {}
    elif tpl == 'sums':
        z, labels, layer, counts, extra = sums_units(B, prog, codes, first)
    else:
        raise Refused('unknown template %r' % tpl)
    # the uniform bound on the codes at the marker: one-hot reading codes (at most one 1 per place) and the gates' own
    # integer codes (each at most its largest value), squared and summed, in units of 2^(2 CODE_EXP)
    sq = len(codes) + sum(int(hi) ** 2 for hi in B.code_max.values())
    if sq > CODE_SQ_BOUND:
        raise Refused('codes at the marker: sum of squares up to %d units, above the bound %d' % (sq, CODE_SQ_BOUND))
    if isinstance(z, tuple) and z[0] == 'and_writer':
        eZ = int(lib['answers']['eZ'])
        lab = lib['answers']['labels']
        wu = []
        for kind, gate, L in z[1]:
            if L not in lab or lab[L]['token'] not in lib['u']:
                raise Refused(uncertified(L, lib))
            u = lib['u'][lab[L]['token']]
            wu.append(B.unit(gate, Lin(1), {c: Fraction(2) ** (eZ - 7) * u[c] for c in range(m.d) if u[c]}))
        labels = sorted({L for _, _, L in z[1]})
    else:
        wu = writer_units(B, z, labels, lib)
    B.add(layer, wu)
    counts.append(len(wu))
    layers = B.to_json()
    summary = {'template': tpl, 'layers': 1 + max(B.layers), 'units_per_layer': [len(B.layers.get(L, [])) for L in range(1 + max(B.layers))],
               'units': sum(len(v) for v in B.layers.values()), 'code_columns': len(B.used), 'per_level': counts,
               'code_square_sum': sq, 'first_layer': first, 'and_units': B.and_units}
    summary.update(extra)
    return {'layers': layers, 'columns': B.columns, 'zmax': {str(c): v for c, v in sorted(B.code_max.items())},
            'summary': summary, 'final': {'labels': labels}}

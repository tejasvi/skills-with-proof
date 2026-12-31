"""The fixed rule for the lookup of a sums program (the same for every program; no per-program choice):
1. reachable tuples of the m sums, place by place (at most 2,000,000);
2. each sum's values are reduced to classes: two values are in one class when, for every combination of the other sums,
   both give a reachable tuple with the same answer or neither gives a reachable tuple;
3. the classes are combined in mixed radix in the order of the sums, in stages; a stage joins the classes of the combination
   so far (n_a of them) with those of the next sum (n_b), its joint index a * n_b + b takes n_a * n_b values, which must be at
   most 256, and the joint values are reduced to classes again (with respect to the sums still to come);
4. the classes of the last combination determine the answer.
Two values merged by step 2 or 3 give the same answer on every reachable input (proof: replace one coordinate at a time;
each replacement keeps the tuple reachable and the answer unchanged, by the definition of the classes).

An evaluated integer takes at most 256 values, so every sum's range (the sum over places of the smallest to the largest
value) must have at most 256 values, with one exception, the period rule (part of the written rule): a SINGLE sum with a
larger range is admitted when its lookup is periodic with a period M <= 128 (the smallest M with lookup(s) = lookup(s - M) on
the range). Each place then gives its value modulo M; places are grouped in order while a group's partial sum takes at most
256 values; each group's partial sum is reduced modulo M; the residues are added in pairs and reduced modulo M again, in
rounds, until at most two remain; the answer is looked up at their sum (at most 2M - 1 <= 255 values). Its classes follow
step 2 on the residues.

plan() returns the counts (sum_classes, stages as [n_a, n_b, classes after], and for the period rule the period, the places
of each group and the number of residues after each round) and the maps that a template needs to build the stages: for each
sum, value -> class; for each stage, joint index -> class; for the last classes, class -> answer label.
"""

MAX_TUPLES = 2_000_000
MAX_JOINT = 256
MAX_PERIOD = 128


def static_range(W, classes, values, i):
    lo = sum(min(values[p][k][i] for k in classes[p]) for p in range(1, W + 1))
    hi = sum(max(values[p][k][i] for k in classes[p]) for p in range(1, W + 1))
    return lo, hi


def period_of(f, lo, hi):
    """the smallest M with f(s) = f(s - M) for every s in lo + M .. hi"""
    for M in range(1, hi - lo + 2):
        if all(f(s) == f(s - M) for s in range(lo + M, hi + 1)):
            return M
    return None


def period_plan(W, classes, values, lookup, lo, hi):
    f = lambda s: lookup((s,))
    M = period_of(f, lo, hi)
    if M is None or M > MAX_PERIOD:
        raise PlanRefused('one sum of range %d..%d (more than %d values) and its lookup has no period of at most %d'
                          % (lo, hi, MAX_JOINT, MAX_PERIOD))
    groups, cur, crange = [], [], 0
    for p in range(1, W + 1):
        res = [values[p][k][0] % M for k in classes[p]]
        r = max(res) - min(res)
        if cur and crange + r + 1 > MAX_JOINT:
            groups.append(cur)
            cur, crange = [], 0
        cur.append(p)
        crange += r
    groups.append(cur)
    rounds, n = [], len(groups)
    while n > 2:
        n = (n + 1) // 2
        rounds.append(n)
    # classes of the residues (step 2 with one sum: residues with the same answer), over the residues of reachable sums
    m, reach = reachable(W, classes, values)
    rep = {}
    for (s,) in reach:
        rep.setdefault(s % M, s)
    by_label = {}
    for x in sorted(rep):
        by_label.setdefault(f(rep[x]), []).append(x)
    order = sorted(by_label.values(), key=lambda g: g[0])
    cmap = {x: i for i, g in enumerate(order) for x in g}
    final = {i: f(rep[g[0]]) for i, g in enumerate(order)}
    return {'m': 1, 'reachable_tuples': len(reach), 'sum_classes': [len(order)], 'stages': [], 'final_classes': len(order),
            'period': {'M': M, 'groups': groups, 'rounds': rounds}, 'sum_maps': [cmap], 'stage_maps': [], 'final_map': final}


class PlanRefused(Exception):
    pass


def reachable(W, classes, values):
    m = len(values[1][classes[1][0]])
    reach = {tuple([0] * m)}
    for p in range(1, W + 1):
        reach = {tuple(a + b for a, b in zip(s, values[p][k])) for s in reach for k in classes[p]}
        if len(reach) > MAX_TUPLES:
            raise PlanRefused('more than %d reachable tuples of sums' % MAX_TUPLES)
    return m, sorted(reach)


def _classes(var, others, reach, lab):
    """partition of the values of var: value -> class index (classes ordered by their smallest value)"""
    sig = {}
    for r in reach:
        sig.setdefault(var[r], {})[tuple(o[r] for o in others)] = lab[r]
    groups = {}
    for v in sorted(sig):
        key = tuple(sorted(sig[v].items(), key=repr))
        groups.setdefault(key, []).append(v)
    order = sorted(groups.values(), key=lambda g: g[0])
    return {v: i for i, g in enumerate(order) for v in g}, len(order)


def plan(W, classes, values, lookup):
    m = len(values[1][classes[1][0]])
    ranges = [static_range(W, classes, values, i) for i in range(m)]
    wide = [i for i, (lo, hi) in enumerate(ranges) if hi - lo + 1 > MAX_JOINT]
    if wide:
        if m == 1:
            return period_plan(W, classes, values, lookup, *ranges[0])
        raise PlanRefused('sum %d takes %d values (at most %d; the period rule is for a single sum only)'
                          % (wide[0], ranges[wide[0]][1] - ranges[wide[0]][0] + 1, MAX_JOINT))
    m, reach = reachable(W, classes, values)
    lab = {r: lookup(r) for r in reach}
    var = [{r: r[i] for r in reach} for i in range(m)]
    sizes, sum_maps, red = [], [], []
    for i in range(m):
        cmap, n = _classes(var[i], [var[j] for j in range(m) if j != i], reach, lab)
        sum_maps.append(cmap)
        red.append({r: cmap[var[i][r]] for r in reach})
        sizes.append(n)
    stages, stage_maps = [], []
    acc, n_acc = red[0], sizes[0]
    for i in range(1, m):
        joint = n_acc * sizes[i]
        if joint > MAX_JOINT:
            raise PlanRefused('lookup stage %d joins %d x %d classes (joint index %d values, at most %d)'
                              % (i, n_acc, sizes[i], joint, MAX_JOINT))
        comb = {r: acc[r] * sizes[i] + red[i][r] for r in reach}
        cmap, n = _classes(comb, red[i + 1:], reach, lab)
        stages.append([n_acc, sizes[i], n])
        stage_maps.append(cmap)
        acc, n_acc = {r: cmap[comb[r]] for r in reach}, n
    final = {}
    for r in reach:
        if final.setdefault(acc[r], lab[r]) != lab[r]:
            raise AssertionError('a class with two answers: the rule is wrong')
    if n_acc > MAX_JOINT:
        raise PlanRefused('the last combination has %d classes (at most %d)' % (n_acc, MAX_JOINT))
    return {'m': m, 'reachable_tuples': len(reach), 'sum_classes': sizes, 'stages': stages, 'final_classes': n_acc,
            'sum_maps': sum_maps, 'stage_maps': stage_maps, 'final_map': final}


def counts(p):
    """the part of a plan that the built templates must match"""
    c = {'sum_classes': list(p['sum_classes']), 'stages': [list(s) for s in p['stages']]}
    if 'period' in p:
        c['period'] = {'M': p['period']['M'], 'groups': [list(g) for g in p['period']['groups']],
                       'rounds': list(p['period']['rounds'])}
    return c


def describe(p):
    s = 'classes per sum %s' % p['sum_classes']
    if p['stages']:
        s += '; stages ' + ', '.join('%dx%d=%d->%d' % (a, b, a * b, n) for a, b, n in p['stages'])
    if 'period' in p:
        P = p['period']
        s += '; period %d, groups of places %s, residues after each round %s' % (P['M'], P['groups'], P['rounds'])
    return s

"""The reading template: layer 0 of every compiled program (compiler/FORMAT.md, call 1).

reading(program, library[, requests]) returns the marker row, the attention rows of layer 0, the MLP units of layer 0, and the
class codes that the gate templates read from layer 1 on:

* Marker row: 1.0 in the anchor column (veto entry 0), 0 elsewhere.
* Attention: one exact distance head per place p = 1..W (head p-1 attends to the token p places before the marker; the score lead
  of the target over every other distance up to tmax, and over the marker itself, is at least 200 after the contract's rotation
  error, so the softmax weight is exactly 1).  Keys are lamK * v in every key-value group.
* Values: places 2g+1 and 2g+2 share key-value group g.  Its value dims read single columns of the normalised row with power-of-two
  weights, chosen where every token of the group's alphabet is exactly known; lattice reduction gives integer combinations that are
  exact on the alphabet (library/features.py).
* Output rows: for every place p and every class k of p except one implicit class, a code column (veto entry 0) that holds exactly
  2^e * U * [the token at place p is of class k] at the marker; 2^e is the largest power of two the block check allows for that
  column (10 beta L1(row) + 2^-50 <= thr_c / 1024).  The implicit class is "other" where it is allowed, else the last class.
* MLP units (layer 0): one per code column, gate 128 (the anchor; veto part 2^0 v), up = 2^(25-e) on the column, down 2^-21 on the
  same column: after layer 0 the column holds exactly 2^-14 * [class k] (the residual add absorbs the tiny attention write).
* Alphabet of a place: the tokens of its named classes, plus, where "other" is allowed, the tokens the program's format puts there
  (from its generators) and the space token.  Every place must hold a token: texts shorter than W are padded on the left with
  spaces, which are "other" there.
"""
import json
import math
import os
import random
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'library'))
from bf16 import from_bits, round_info            # noqa: E402
from features import exact_features                # noqa: E402

OTHER = 'other'
PAD = ' '
U = Fraction(1, 2 ** 30)
CODE_EXP = -14
FIRST_LAYER = 1
FORMAT_SEED = 20261231
FORMAT_SAMPLES = 5000
_MODEL = {}


class Refused(Exception):
    pass


def model_data(lib):
    key = lib['dir']
    if key not in _MODEL:
        _MODEL[key] = json.load(open(os.path.join(lib['dir'], 'read_layer.json')))
    return _MODEL[key]


def frac_bits(x):
    """bit pattern of an exact rational that is a bf16 number (no rounding)"""
    x = Fraction(x)
    if x == 0:
        return 0
    s = 0x8000 if x < 0 else 0
    a = abs(x)
    e = math.floor(math.log2(a.numerator) - math.log2(a.denominator))
    while Fraction(2) ** e > a:
        e -= 1
    while Fraction(2) ** (e + 1) <= a:
        e += 1
    m = a / Fraction(2) ** e * 128
    if m.denominator != 1 or not 128 <= m < 256 or not -126 <= e <= 127:
        raise Refused('%s is not a normal bf16 number' % x)
    return s | ((e + 127) << 7) | (int(m) - 128)


def pair(x):
    x = Fraction(x)
    return [x.numerator, x.denominator]


def format_tokens(prog, W):
    """({p: set of token texts at place p}, shortest sequence) of the program's format (its generators, a fixed seed); a place
    before the start of a sequence adds nothing (it is read as the marker, see the heads)"""
    seqs = []
    if callable(prog.get('structured')):
        seqs.extend(prog['structured']())
    if callable(prog.get('structured_extra')):
        seqs.extend(prog['structured_extra']())
    if callable(prog.get('inputs')):
        seqs.extend(prog['inputs'](random.Random(FORMAT_SEED), FORMAT_SAMPLES))
    seen = {p: set() for p in range(1, W + 1)}
    shortest = None
    for s in seqs:
        s = list(s)
        shortest = len(s) if shortest is None else min(shortest, len(s))
        for p in range(1, min(W, len(s)) + 1):
            seen[p].add(s[-p])
    return seen, shortest


def alphabets(prog, lib):
    """per place: (list of token ids, {token id: class name or OTHER}, implicit class)"""
    W, CL = prog['W'], prog['CLASSES']
    classes = lib['classes']
    tokmap = json.load(open(os.path.join(lib['dir'], 'classes.json'), encoding='utf-8'))['tokens']
    seen, shortest = format_tokens(prog, W)
    declared = prog.get('OTHER_TOKENS') or {}
    fallback = model_data(lib)['heads'].get('fallback')
    for p in range(1, W + 1):
        if shortest is not None and p > shortest:
            if fallback != 'marker':
                raise Refused('place %d can lie before the start of the text; these heads cannot read it' % p)
            if OTHER not in CL[p]:
                raise Refused('place %d can lie before the start of the text (read as "other"), but "other" is not a class there' % p)
    out = {}
    for p in range(1, W + 1):
        names = list(CL[p])
        cls = {}
        for k in names:
            if k == OTHER:
                continue
            ids = classes[k]['ids']
            if not ids:
                raise Refused('class %r has no tokens' % k)
            for t in ids:
                if t in cls:
                    raise Refused('place %d lists two classes of token %d' % (p, t))
                cls[t] = k
        if OTHER in names:
            texts = set(declared.get(p, [])) | set(seen[p])
            for text in sorted(texts):
                if text not in tokmap:
                    raise Refused('place %d: token text %r of the format is not a single token' % (p, text))
                t = tokmap[text]
                if t not in cls:
                    cls[t] = OTHER
            implicit = OTHER
        else:
            implicit = names[-1]
        out[p] = (sorted(cls), cls, implicit)
    return out


def exact_rows(md, ids, eps=1e-6):
    x = np.array([from_bits(md['token_rows_bits'][str(t)]) for t in ids], dtype=np.float64)
    return x / np.sqrt((x * x).mean(1, keepdims=True) + eps)


_FEATURES = {}


def features_for(md, lib, ids, wanted, anchor):
    """exact features of the alphabet ids with one indicator target per token in wanted (cached in memory and in the library's
    features folder, so each alphabet is solved once per model)"""
    key = (tuple(ids), tuple(sorted(wanted)))
    if key in _FEATURES:
        return _FEATURES[key]
    name = 'a%d_' % len(ids) + '_'.join(str(t) for t in ids) + '__w_' + '_'.join(str(t) for t in sorted(wanted))
    if len(name) > 200:
        import hashlib
        name = 'a%d_' % len(ids) + hashlib.sha256(name.encode()).hexdigest()[:32]
    path = os.path.join(lib['dir'], 'features', name + '.json')
    if os.path.exists(path):
        F = json.load(open(path))
        F['A'] = {k: {int(c): a for c, a in A.items()} for k, A in F['A'].items()}
    else:
        # the lattice search needs exact integer lattice reduction from python-flint (sympy's flint ground types); in pure Python
        # one reduction of a 30-token alphabet takes minutes and the search makes dozens, so a missing alphabet is refused at
        # once instead: library/build_features.py builds the cache once per model in an environment with python-flint
        from sympy.external.gmpy import GROUND_TYPES
        if GROUND_TYPES != 'flint' and not os.environ.get('COMPILER_SLOW_LATTICE'):
            raise Refused('the exact features of an alphabet of %d tokens are not in the library (%s); build them once with '
                          'library/build_features.py in an environment with python-flint' % (len(ids), name[:60]))
        targets = {str(t): [1 if s == t else 0 for s in ids] for t in sorted(wanted)}
        F = exact_features(exact_rows(md, ids), targets, anchor)
        F = {k: F[k] for k in ('cols', 'units', 'A', 'l1', 'exact_sum')}
        os.makedirs(os.path.dirname(path), exist_ok=True)
        json.dump({'ids': list(ids), 'wanted': sorted(wanted), 'cols': F['cols'], 'units': F['units'], 'l1': F['l1'],
                   'exact_sum': F['exact_sum'], 'A': {k: {str(c): a for c, a in A.items()} for k, A in F['A'].items()}},
                  open(path, 'w'))
    _FEATURES[key] = F
    return F


def class_combination(F, token_names):
    """integer combination of a class: the sum of the indicator combinations of its tokens (exact on the alphabet)"""
    A = {}
    for t in token_names:
        for c, a in F['A'][t].items():
            A[c] = A.get(c, 0) + a
    return {c: a for c, a in A.items() if a}


def reading(prog, lib, requests=None):
    md = model_data(lib)
    d, hd, H, G = md['d'], 128, 16, 8
    W = prog['W']
    if not 1 <= W <= H:
        raise Refused('W = %d; the reading layer has %d heads' % (W, H))
    anchor = md['anchor']
    veto = md['veto']
    al = alphabets(prog, lib)
    # code columns: one per (place, class) except the implicit class
    wanted = [(p, k) for p in range(1, W + 1) for k in prog['CLASSES'][p] if k != al[p][2]]
    pool = list(md['veto_zero_columns_by_thr'])
    if len(wanted) > len(pool):
        raise Refused('%d code columns needed, %d veto-zero columns available' % (len(wanted), len(pool)))
    col_of = {pk: pool[i] for i, pk in enumerate(wanted)}
    # features per key-value group
    groups = {}
    for g in range(G):
        places = [p for p in (2 * g + 1, 2 * g + 2) if p <= W]
        if not places:
            continue
        ids = sorted(set(t for p in places for t in al[p][0]))
        if not ids:
            raise Refused('place%s %s: no token can be read there (the only class is "other" and the format declares no '
                          'token for it), so the place reads nothing; leave it out (a smaller W) or declare its tokens '
                          '(OTHER_TOKENS)' % ('s' if len(places) > 1 else '', ' and '.join(str(p) for p in places)))
        tname, wanted = {}, set()
        for p in places:
            for k in prog['CLASSES'][p]:
                if k == al[p][2]:
                    continue
                ids_k = list(lib['classes'][k]['ids'])
                wanted.update(ids_k)
                tname[(p, k)] = [str(t) for t in ids_k]
        if wanted:
            try:
                F = features_for(md, lib, ids, wanted, anchor)
            except RuntimeError as e:
                raise Refused('group %d (places %s, alphabet of %d tokens): %s' % (g, places, len(ids), e))
        else:
            F = {'cols': [], 'units': [], 'A': {}, 'l1': {}, 'exact_sum': {}}
        if len(F['cols']) > hd:
            raise Refused('group %d needs %d value dims (at most %d)' % (g, len(F['cols']), hd))
        groups[g] = dict(places=places, ids=ids, F=F, tname=tname, hx=exact_rows(md, ids))
    wmax = max((U / Fraction(u) for gr in groups.values() for u in gr['F']['units']), default=U)
    beta = 2 * d * wmax
    rows = {'q': [], 'k': [], 'v': [], 'o': []}
    hq = md['heads']['q_bits']
    used_groups = sorted(groups)
    for j in range(W):
        q = from_bits(hq[j])
        for f in range(hd):
            if q[f] != 0:
                rows['q'].append({'i': j * hd + f, 'veto_exp': None, 'rest': [[anchor, frac_bits(Fraction(q[f]) / 32)]]})
    lamK = Fraction(md['heads']['lamK'])
    kexp = int(round(math.log2(lamK)))
    assert Fraction(2) ** kexp == lamK
    for g in used_groups:
        for f in range(hd):
            rows['k'].append({'i': g * hd + f, 'veto_exp': kexp, 'rest': []})
    for g in used_groups:
        F = groups[g]['F']
        for f, (c, u) in enumerate(zip(F['cols'], F['units'])):
            rows['v'].append({'i': g * hd + f, 'veto_exp': None, 'rest': [[c, frac_bits(U / Fraction(u))]]})
    thr = [from_bits([b])[0] for b in md['thr_bits']]
    units, codes, steps = [], {p: {'exp': CODE_EXP, 'cols': {}} for p in range(1, W + 1)}, {}
    for (p, k), c in col_of.items():
        g = (p - 1) // 2
        F = groups[g]['F']
        A = class_combination(F, groups[g]['tname'][(p, k)])
        l1 = sum(abs(a) for a in A.values())
        room = Fraction(thr[c]) / 1024 - Fraction(1, 2 ** 50)
        e = math.floor(math.log2(room / (10 * beta * l1)))
        while 10 * beta * Fraction(2) ** e * l1 > room:
            e -= 1
        while 10 * beta * Fraction(2) ** (e + 1) * l1 <= room:
            e += 1
        ent = []
        for col, a in sorted(A.items()):
            f = F['cols'].index(col)
            ent.append([(p - 1) * hd + f, frac_bits(Fraction(2) ** e * a)])
        rows['o'].append({'i': c, 'veto_exp': None, 'rest': ent})
        step = Fraction(2) ** e * U                   # the code step at the marker
        steps[c] = step
        codes[p]['cols'][k] = c
        upw = 1 / (32 * step)                         # after RMSNorm the column holds 32 * step * indicator
        units.append({'gate': {str(anchor): pair(4)}, 'up': {str(c): pair(upw)}, 'down': {str(c): pair(Fraction(2) ** CODE_EXP / 128)},
                      'veto_exp': 0})
    check_marker(md, prog, al, groups, col_of, steps, anchor)
    report = {'W': W, 'heads': W, 'groups': {g: {'places': gr['places'], 'alphabet': len(gr['ids']), 'value_dims': len(gr['F']['cols']),
                                                  'max_l1': max(gr['F']['l1'].values(), default=0)} for g, gr in groups.items()},
              'code_columns': len(col_of), 'step_exponents': sorted(set(int(math.log2(s)) for s in steps.values())),
              'beta': pair(beta)}
    read = {'p%d:%s' % (p, k): {'column': c, 'coeffs': {str(p): {k: 1}}, 'step_attention': pair(steps[c]),
                                'step': pair(Fraction(2) ** CODE_EXP)} for (p, k), c in col_of.items()}
    return {'marker_row': {str(anchor): [1, 1]}, 'anchor': anchor,
            'layer': {'q': rows['q'], 'k': rows['k'], 'v': rows['v'], 'o': rows['o'], 'qn': md['heads']['qn_bits'],
                      'kn': md['heads']['kn_bits'], 'beta': pair(beta)},
            'units': units, 'veto_exp': 0, 'codes': codes, 'columns': {'read': sorted(col_of.values())}, 'read': read,
            'first_layer': FIRST_LAYER, 'report': report,
            'alphabets': {p: {'ids': al[p][0], 'implicit': al[p][2]} for p in al}}


def check_marker(md, prog, al, groups, col_of, steps, anchor):
    """exact check in rationals: for every place p and every token t of its alphabet, the attention write of every code column of p
    is step * [class of t is k], every partial sum is a multiple of the step and below 2^24 steps (exact float32 sums), and the
    unit gives exactly 2^-14 * [class k] after layer 0"""
    for (p, k), c in col_of.items():
        g = (p - 1) // 2
        gr = groups[g]
        F = gr['F']
        A = class_combination(F, gr['tname'][(p, k)])
        step = steps[c]
        rnd, dist = round_info(gr['hx'])
        for t in al[p][0]:
            i = gr['ids'].index(t)
            tot = Fraction(0)
            absum = Fraction(0)
            for col, a in A.items():
                f = F['cols'].index(col)
                assert dist[i, col] > 2.0 ** -15
                val = U / Fraction(F['units'][f]) * Fraction(float(rnd[i, col]))
                term = step / U * a * val
                tot += term
                absum += abs(term)
            want = step if al[p][1][t] == k else 0
            if tot != want:
                raise Refused('marker check: place %d class %s token %d gives %s, not %s' % (p, k, t, tot, want))
            if (absum / step).denominator != 1 or absum / step >= 2 ** 24:
                raise Refused('marker check: place %d class %s token %d: sums not exact in float32' % (p, k, t))
            z = 32 * tot
            unit_out = 128 * (z / (32 * step)) * Fraction(2) ** CODE_EXP / 128
            if unit_out != (Fraction(2) ** CODE_EXP if want else 0) or step >= Fraction(2) ** (CODE_EXP - 8):
                raise Refused('marker check: renormalisation of column %d' % c)


class NotExact(Exception):
    """a contract clause that the exact model relies on does not apply to this input"""


def bf16_nearest(x):
    """nearest bf16 number to an exact rational (a tie, a subnormal or an overflow raises NotExact)"""
    x = Fraction(x)
    if x == 0:
        return x
    a = abs(x)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fraction(2) ** e > a:
        e -= 1
    while Fraction(2) ** (e + 1) <= a:
        e += 1
    if not -126 <= e <= 127:
        raise NotExact('%s is outside the normal bf16 range' % float(x))
    ulp = Fraction(2) ** (e - 7)
    q, r = divmod(a, ulp)
    if r * 2 == ulp:
        raise NotExact('%s is a rounding tie' % float(x))
    m = q + (1 if r * 2 > ulp else 0)
    return (1 if x > 0 else -1) * m * ulp


def _v2(x):
    """the exponent of the largest power of two that divides the dyadic rational x != 0"""
    n, d = x.numerator, x.denominator
    e = -(d.bit_length() - 1)
    while n % 2 == 0:
        n //= 2
        e += 1
    return e


def lin_exact24(products):
    """sum of exact products under the contract's clause lin_exact24 (else NotExact), rounded to the nearest bf16 number"""
    nz = [p for p in products if p != 0]
    if not nz:
        return Fraction(0)
    e = min(_v2(p) for p in nz)
    if e < -126 or sum(abs(p) for p in nz) > Fraction(2) ** 24 * Fraction(2) ** e:
        raise NotExact('sum of %d products not within 24 bits' % len(nz))
    return bf16_nearest(sum(nz))


def make_attention(layer0_path, lib_dir, eps=Fraction(1, 10 ** 6)):
    """exact model of the attention of layer 0 at the marker, for the simulator:
        attention(layer_index, token_ids) -> {column: Fraction}
    token_ids: the (padded) tokens before the marker in text order (a trailing marker is ignored).
    Model: every head of the file is checked to be the library's exact distance head j (query rows = the library's q_j / 32 on the
    anchor, keys lamK * v, qn and kn as in the library); by the contract's attn_pick clause (score lead >= 200 over every other
    position up to tmax and over the marker's own score 0, after rope_ok's 3/256 error; size within 4096 sqrt(128)) its output is
    exactly the value vector of the token at distance j + 1.  A value dim reads one column of the normalised row with one weight;
    the normalised entry is the bf16 rounding of the exact x_c / rho, which rms_tight fixes when no rounding midpoint lies within
    2^-16 (relative).  The o rows are applied under lin_exact24 and rounded to the nearest bf16 number."""
    import kit
    md = json.load(open(os.path.join(lib_dir, 'read_layer.json')))
    B = json.load(open(layer0_path))
    hd, d = B['head_dim'], B['d']
    anchor, marker = md['anchor'], md['marker']
    rows = {nm: {r['i']: r for r in B['matrices'][nm]} for nm in ('q', 'k', 'v', 'o')}
    lam_exp = int(round(math.log2(md['heads']['lamK'])))
    if B['qn'] != md['heads']['qn_bits'] or B['kn'] != md['heads']['kn_bits']:
        raise NotExact('qn or kn differ from the library heads')
    heads = sorted(set(i // hd for i in rows['q']))
    for j in heads:
        q = md['heads']['q_bits'][j]
        for f in range(hd):
            r = rows['q'].get(j * hd + f)
            want = Fraction(kit.value(q[f])) / 32
            got = Fraction(0) if r is None else (Fraction(kit.value(r['rest'][0][1])) if r['rest'] and r['rest'][0][0] == anchor
                                                  and len(r['rest']) == 1 and r['veto_exp'] is None else None)
            if got != want:
                raise NotExact('head %d: query row %d is not the library head' % (j, f))
        g = j * B['G'] // B['H']
        for f in range(hd):
            r = rows['k'].get(g * hd + f)
            if r is None or r['veto_exp'] != lam_exp or r['rest']:
                raise NotExact('group %d: key row %d is not lamK * v' % (g, f))
    vrows = {}
    for i, r in rows['v'].items():
        if r['veto_exp'] is not None or len(r['rest']) != 1:
            raise NotExact('value row %d does not read one column' % i)
        vrows[i] = (r['rest'][0][0], Fraction(kit.value(r['rest'][0][1])))
    orows = {i: [(c, Fraction(kit.value(b))) for c, b in r['rest']] for i, r in rows['o'].items() if r['veto_exp'] is None}
    rowcache = {}

    def normalised(t, col):
        if t not in rowcache:
            x = from_bits(md['token_rows_bits'][str(t)]) if str(t) in md['token_rows_bits'] else None
            if x is None:
                raise NotExact('token %d: no stored row in the library' % t)
            xf = [Fraction(float(v)) for v in x]
            rho2 = sum(v * v for v in xf) / d + eps
            rowcache[t] = (xf, rho2)
        xf, rho2 = rowcache[t]
        xc = xf[col]
        if xc == 0:
            raise NotExact('token %d column %d is 0' % (t, col))
        val = float(xc) / math.sqrt(float(rho2))                      # float64, relative error below 2^-50
        rnd, dist = round_info(np.array([val]))
        if not dist[0] > 2.0 ** -16 + 2.0 ** -40:
            raise NotExact('token %d column %d: normalised entry within 2^-16 of a rounding midpoint' % (t, col))
        return Fraction(float(rnd[0]))

    def attention(layer_index, token_ids):
        if layer_index != 0:
            raise NotExact('the reading model covers layer 0 only')
        toks = list(token_ids)
        if toks and toks[-1] == marker:
            toks = toks[:-1]
        if marker in toks:
            raise NotExact('a marker before the last position')
        if len(toks) + 1 > md['heads']['tmax']:
            raise NotExact('text longer than the heads cover')
        out_head = {}
        for j in heads:
            p = md['heads']['dists'][j]
            g = j * B['G'] // B['H']
            vec = {}
            if p > len(toks):
                # the target lies before the start of the text: with marker-fallback heads the marker itself wins (its score 0 leads
                # every nearer token by >= 200), and the head copies the marker's value vector; the marker's normalised row is 32 in
                # the anchor column and 0 elsewhere, and no value dim reads the anchor, so every value entry is exactly 0
                if md['heads'].get('fallback') != 'marker':
                    raise NotExact('place %d has no token and the heads have no marker fallback' % p)
                for f in range(hd):
                    if g * hd + f in vrows:
                        col, w = vrows[g * hd + f]
                        if col == anchor:
                            raise NotExact('a value dim reads the anchor')
                        vec[f] = Fraction(0)
                out_head[j] = vec
                continue
            t = toks[-p]
            for f in range(hd):
                if g * hd + f in vrows:
                    col, w = vrows[g * hd + f]
                    vec[f] = bf16_nearest(w * normalised(t, col))      # one product: exact
            out_head[j] = vec
        res = {}
        for c, ent in orows.items():
            prods = []
            for ci, wb in ent:
                j, f = divmod(ci, hd)
                if j not in out_head:
                    raise NotExact('o row %d reads head %d, which has no query' % (c, j))
                prods.append(wb * out_head[j].get(f, Fraction(0)))
            res[c] = lin_exact24(prods)
        return res

    return attention


def layer0_block(R, lib_dir):
    """the block file of layer 0 alone (attention and the renormalisation units), assembled with the driver's kit"""
    import kit
    import compile as drv
    m = kit.Model(os.path.join(lib_dir, 'cert'))
    md = json.load(open(os.path.join(lib_dir, 'read_layer.json')))
    assert [kit.bits(t) for t in m.thr] == md['thr_bits'], 'thr of the certificate and of read_layer.json differ'
    st = kit.Stack(m)
    row = [0] * m.d
    row[R['anchor']] = kit.bits(1)
    st.set_marker_row(row, R['anchor'])
    L0 = st.layer(0)
    heads = set()
    for nm in ('q', 'k', 'v', 'o'):
        for r in R['layer'][nm]:
            L0.set_row(nm, int(r['i']), {int(c): int(b) for c, b in r['rest']}, r.get('veto_exp'), owner='reading')
            if nm == 'q':
                heads.add(int(r['i']) // 128)
    L0.take_heads(len(heads), 'reading', heads=sorted(heads))
    L0.need_beta(Fraction(*R['layer']['beta']))
    L0.set_qk_norm(R['layer']['qn'], R['layer']['kn'])
    drv.apply_units(L0, R['units'], R['veto_exp'], 'reading')
    return st.blocks()[0]


def load(program_path, lib_dir):
    import runpy
    ns = runpy.run_path(program_path, run_name='program')
    prog = {k: v for k, v in ns.items() if not k.startswith('__')}
    lib = {'dir': lib_dir, 'classes': json.load(open(os.path.join(lib_dir, 'classes.json'), encoding='utf-8'))['classes']}
    return prog, lib


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('program')
    ap.add_argument('--lib', default=os.path.join(HERE, '..', 'library', 'qwen3_06b'))
    ap.add_argument('--out', required=True, help='block file of layer 0 (attention and the renormalisation units)')
    a = ap.parse_args()
    prog, lib = load(a.program, a.lib)
    R = reading(prog, lib)
    print(json.dumps(R['report']))
    import kit
    kit.write_json(layer0_block(R, a.lib), a.out)
    print('wrote', a.out)

"""The "any other token" reading template: layer 0 for texts in which a place that allows "other" may hold ANY token of the
vocabulary (the earlier paper's prefix protocol puts real text before the content).  A compile option, off for the bar:
    COMPILER_READING=reading_any  (library: library/<model>/separators.json, or the file named in COMPILER_SEPARATORS).
The returned dict has the same keys and code format as reading.reading (FORMAT.md): codes {p: {"exp": -14, "cols": ...}},
first_layer 1, so the gate templates are unchanged.

Places where "other" is not allowed are read exactly as in reading.py (exact integer features of their alphabet, renormalised in
place by layer 0's MLP).  At a place where "other" is allowed, every named class k gets
  * a separator value dim (library/build_separators.py): S_k(t) = sum_c B_c w_c h_t[c], exact for the token of k (theta_k), and
    below theta_k (1 - mu_k) for every other row of the table (mu_k certified over the whole table, at least 13.9%);
  * an S column: the attention copies S_k of the token at that place into it (one product with a power of two);
  * one unit of layer 0's MLP: gate = a0 * (anchor) + 2^l * (S column), with 2^l z_S(theta_k) = X in [2^12, 2^13) and
    a0 = (128 - X) / 32, so the gate is exactly 128 for the token of k and at most 128 - X mu_k + 2^-8 2^13 <= -128 for every
    other token and for the marker (a place before the start of the text gives S = 0); up = 1 from the anchor; down 2^-21 into the
    code column: the code column holds exactly 2^-14 for the token of k and exactly 0 otherwise.
The S columns keep, after layer 0, a value that is bounded (at most the block check's bound on that column) but not exactly
determined for foreign tokens; nothing reads them again (reading["columns"]["separator"]).
"""
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'library'))
import reading as RD                                   # noqa: E402  (read only: the bar's template is not changed)
from bf16 import from_bits, round_info                 # noqa: E402
from features import exact_features                    # noqa: E402

OTHER, U, CODE_EXP = RD.OTHER, RD.U, RD.CODE_EXP
Refused = RD.Refused
X_EXP = 12                                             # X in [2^12, 2^13)
GATE_ERR = Fraction(2) ** -8 * 2 ** (X_EXP + 2)        # LinVal8 bound on the gate sum (sizes at most 2^(X_EXP+2))
_FEAT = {}


def separators(lib):
    path = os.environ.get('COMPILER_SEPARATORS') or os.path.join(lib['dir'], 'separators.json')
    key = ('sep', path)
    if key not in _FEAT:
        _FEAT[key] = json.load(open(path))
    return _FEAT[key]


def features_any(md, lib, ids, wanted, anchor):
    """exact features (as reading.features_for), cached in the library's features_any folder (the bar's cache is not written)"""
    key = (tuple(ids), tuple(sorted(wanted)))
    if key in _FEAT:
        return _FEAT[key]
    name = 'a%d_' % len(ids) + '_'.join(str(t) for t in ids) + '__w_' + '_'.join(str(t) for t in sorted(wanted))
    if len(name) > 200:
        import hashlib
        name = 'a%d_' % len(ids) + hashlib.sha256(name.encode()).hexdigest()[:32]
    for folder in ('features', 'features_any'):
        path = os.path.join(lib['dir'], folder, name + '.json')
        if os.path.exists(path):
            F = json.load(open(path))
            F['A'] = {k: {int(c): a for c, a in A.items()} for k, A in F['A'].items()}
            _FEAT[key] = F
            return F
    targets = {str(t): [1 if s == t else 0 for s in ids] for t in sorted(wanted)}
    F = exact_features(RD.exact_rows(md, ids), targets, anchor)
    F = {k: F[k] for k in ('cols', 'units', 'A', 'l1', 'exact_sum')}
    path = os.path.join(lib['dir'], 'features_any', name + '.json')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    json.dump({'ids': list(ids), 'wanted': sorted(wanted), 'cols': F['cols'], 'units': F['units'], 'l1': F['l1'],
               'exact_sum': F['exact_sum'], 'A': {k: {str(c): a for c, a in A.items()} for k, A in F['A'].items()}}, open(path, 'w'))
    _FEAT[key] = F
    return F


def pow2_le(x):
    """largest power of two <= x (x > 0, exact)"""
    x = Fraction(x)
    e = x.numerator.bit_length() - x.denominator.bit_length()
    while Fraction(2) ** e > x:
        e -= 1
    while Fraction(2) ** (e + 1) <= x:
        e += 1
    return e


def reading(prog, lib, requests=None):
    md = RD.model_data(lib)
    SP = separators(lib)
    d, hd, H, G = md['d'], 128, 16, 8
    W, CL = prog['W'], prog['CLASSES']
    if not 1 <= W <= H:
        raise Refused('W = %d; the reading layer has %d heads' % (W, H))
    anchor = md['anchor']
    classes = lib['classes']
    mode = {p: ('sep' if OTHER in CL[p] else 'exact') for p in range(1, W + 1)}
    _, shortest = RD.format_tokens(prog, W)
    for p in range(1, W + 1):
        if mode[p] == 'exact' and shortest is not None and p > shortest:
            raise Refused('place %d can lie before the start of the text but has no class "other"' % p)
    # explicit classes and their tokens
    explicit = {}
    for p in range(1, W + 1):
        names = [k for k in CL[p] if k != OTHER]
        if mode[p] == 'exact':
            names = names[:-1]                      # the last class is implicit
        explicit[p] = names
        seen = set()
        for k in [x for x in CL[p] if x != OTHER]:
            for t in classes[k]['ids']:
                if t in seen:
                    raise Refused('place %d lists two classes of token %d' % (p, t))
                seen.add(t)
                if mode[p] == 'sep' and str(t) not in SP['tokens']:
                    raise Refused('token %d of class %r has no separator in the library' % (t, k))
    # value dims per group: exact features of the exact places, then one separator dim per named token of the sep places
    groups = {}
    for g in range(G):
        places = [p for p in (2 * g + 1, 2 * g + 2) if p <= W]
        if not places:
            continue
        ex = [p for p in places if mode[p] == 'exact']
        ids = sorted(set(t for p in ex for k in CL[p] for t in classes[k]['ids']))
        wanted, tname = set(), {}
        for p in ex:
            for k in explicit[p]:
                wanted.update(classes[k]['ids'])
                tname[(p, k)] = [str(t) for t in classes[k]['ids']]
        F = {'cols': [], 'units': [], 'A': {}, 'l1': {}, 'exact_sum': {}}
        if wanted:
            try:
                F = features_any(md, lib, ids, wanted, anchor)
            except RuntimeError as e:
                raise Refused('group %d (places %s): %s' % (g, ex, e))
        septoks = sorted(set(t for p in places if mode[p] == 'sep' for k in explicit[p] for t in classes[k]['ids']))
        if len(F['cols']) + len(septoks) > hd:
            raise Refused('group %d needs %d value dims (at most %d)' % (g, len(F['cols']) + len(septoks), hd))
        groups[g] = dict(places=places, ids=ids, F=F, tname=tname, septoks=septoks, hx=RD.exact_rows(md, ids) if ids else None)
    # scale of the value rows: features w_f = U / u_f; separator rows scaled by 2^-s so that their L1 norm does not exceed the
    # largest feature row (beta stays that of the features); with no feature rows the separators set beta at their own size
    wfeat = max((U / Fraction(u) for gr in groups.values() for u in gr['F']['units']), default=None)
    sep_shift = {}
    for gr in groups.values():
        for t in gr['septoks']:
            l1 = Fraction(SP['tokens'][str(t)]['row_l1'])
            sh = 0 if wfeat is None else max(0, math.ceil(math.log2(l1 / wfeat)))
            while wfeat is not None and l1 / Fraction(2) ** sh > wfeat:
                sh += 1
            sep_shift[t] = sh
    l1s = [Fraction(SP['tokens'][str(t)]['row_l1']) / Fraction(2) ** sep_shift[t] for t in sep_shift]
    beta = 2 * d * max([x for x in ([wfeat] if wfeat is not None else []) + l1s])
    # columns: S columns and the raw code columns of exact places take the largest thr; the MLP-written code columns of sep places
    # take the next ones
    pool = list(md['veto_zero_columns_by_thr'])
    need_thr = [('S', p, k) for p in range(1, W + 1) if mode[p] == 'sep' for k in explicit[p]] + \
               [('E', p, k) for p in range(1, W + 1) if mode[p] == 'exact' for k in explicit[p]]
    mlp_only = [('C', p, k) for p in range(1, W + 1) if mode[p] == 'sep' for k in explicit[p]]
    if len(need_thr) + len(mlp_only) > len(pool):
        raise Refused('%d columns needed, %d veto-zero columns available' % (len(need_thr) + len(mlp_only), len(pool)))
    col = {}
    for i, key in enumerate(need_thr + mlp_only):
        col[key] = pool[i]
    thr = [from_bits([b])[0] for b in md['thr_bits']]
    rows = {'q': [], 'k': [], 'v': [], 'o': []}
    hq = md['heads']['q_bits']
    for j in range(W):
        q = from_bits(hq[j])
        for f in range(hd):
            if q[f] != 0:
                rows['q'].append({'i': j * hd + f, 'veto_exp': None, 'rest': [[anchor, RD.frac_bits(Fraction(q[f]) / 32)]]})
    lamK = Fraction(md['heads']['lamK'])
    kexp = int(round(math.log2(lamK)))
    for g in sorted(groups):
        for f in range(hd):
            rows['k'].append({'i': g * hd + f, 'veto_exp': kexp, 'rest': []})
    sepdim = {}
    for g, gr in sorted(groups.items()):
        F = gr['F']
        for f, (c, u) in enumerate(zip(F['cols'], F['units'])):
            rows['v'].append({'i': g * hd + f, 'veto_exp': None, 'rest': [[c, RD.frac_bits(U / Fraction(u))]]})
        for i, t in enumerate(gr['septoks']):
            f = len(F['cols']) + i
            sepdim[(g, t)] = f
            st = SP['tokens'][str(t)]
            sc = Fraction(1, 2 ** sep_shift[t])
            ent = [[c, RD.frac_bits(Fraction(from_bits([b])[0]) * sc)] for c, b in zip(st['cols'], st['row_bits'])]
            rows['v'].append({'i': g * hd + f, 'veto_exp': None, 'rest': ent})
    units, codes, steps, sepinfo = [], {p: {'exp': CODE_EXP, 'cols': {}} for p in range(1, W + 1)}, {}, {}
    Kv = Fraction(md['Kn'], 2 ** md['Ks'])
    for (kind, p, k), c in col.items():
        if kind == 'C':
            continue
        g = (p - 1) // 2
        gr = groups[g]
        room = Fraction(thr[c]) / 1024 - Fraction(1, 2 ** 50)
        if kind == 'E':
            A = RD.class_combination(gr['F'], gr['tname'][(p, k)])
            l1 = sum(abs(a) for a in A.values())
            e = pow2_le(room / (10 * beta * l1))
            ent = [[(p - 1) * hd + gr['F']['cols'].index(cc), RD.frac_bits(Fraction(2) ** e * a)] for cc, a in sorted(A.items())]
            rows['o'].append({'i': c, 'veto_exp': None, 'rest': ent})
            step = Fraction(2) ** e * U
            steps[c] = step
            codes[p]['cols'][k] = c
            units.append({'gate': {str(anchor): RD.pair(4)}, 'up': {str(c): RD.pair(1 / (32 * step))},
                          'down': {str(c): RD.pair(Fraction(2) ** CODE_EXP / 128)}, 'veto_exp': 0})
            continue
        # kind 'S': the separator of the token(s) of class k at place p
        cc = col[('C', p, k)]
        codes[p]['cols'][k] = cc
        e = pow2_le(room / (10 * beta))                        # the o row has one entry 2^e
        for t in classes[k]['ids']:
            f = sepdim[(g, t)]
            st = SP['tokens'][str(t)]
            theta = Fraction(st['theta']) / Fraction(2) ** sep_shift[t]
            mu = Fraction(st['certified_relative_margin'])
            # one S column per class; a class with several tokens would need one per token
            if len(classes[k]['ids']) != 1:
                raise Refused('class %r has several tokens; the any-token reading takes single-token classes' % k)
            rows['o'].append({'i': c, 'veto_exp': None, 'rest': [[(p - 1) * hd + f, RD.frac_bits(Fraction(2) ** e)]]})
            zs = 32 * Fraction(2) ** e * theta                 # the S column of token t after the next RMSNorm (exact)
            lam = pow2_le(Fraction(2) ** X_EXP / zs)
            X = Fraction(2) ** lam * zs
            if X < Fraction(2) ** X_EXP:
                lam += 1
                X = Fraction(2) ** lam * zs
            assert Fraction(2) ** X_EXP <= X < Fraction(2) ** (X_EXP + 1)
            a0 = (128 - X) / 32
            if X * mu < 256 + GATE_ERR:
                raise Refused('place %d class %s: separator margin %.3f too small for the gate' % (p, k, float(mu)))
            B = abs(a0) + Fraction(2) ** lam
            kv = 0
            while 200 + 2 * d * B > Fraction(2) ** kv * Kv:
                kv += 1
            units.append({'gate': {str(anchor): RD.pair(a0), str(c): RD.pair(Fraction(2) ** lam)}, 'up': {str(anchor): RD.pair(Fraction(1, 32))},
                          'down': {str(cc): RD.pair(Fraction(2) ** CODE_EXP / 128)}, 'veto_exp': kv})
            sepinfo[c] = dict(place=p, cls=k, token=t, o_exp=e, theta=theta, X=X, a0=a0, lam=lam, mu=mu, veto_exp=kv, code_col=cc)
    check_any(md, prog, lib, groups, col, steps, sepinfo, sep_shift, anchor)
    report = {'variant': 'any_other_token', 'W': W, 'places_any_token': [p for p in range(1, W + 1) if mode[p] == 'sep'],
              'groups': {g: {'places': gr['places'], 'feature_dims': len(gr['F']['cols']), 'separator_dims': len(gr['septoks'])}
                         for g, gr in groups.items()},
              'code_columns': sum(len(codes[p]['cols']) for p in codes), 'separator_columns': len(sepinfo), 'units': len(units),
              'min_separator_margin': float(min((s['mu'] for s in sepinfo.values()), default=1)),
              'max_gate_veto_exp': max((s['veto_exp'] for s in sepinfo.values()), default=0), 'beta': RD.pair(beta)}
    read = {'p%d:%s' % (p, k): {'column': codes[p]['cols'][k], 'coeffs': {str(p): {k: 1}}, 'step': RD.pair(Fraction(2) ** CODE_EXP)}
            for p in codes for k in codes[p]['cols']}
    return {'marker_row': {str(anchor): [1, 1]}, 'anchor': anchor,
            'layer': {'q': rows['q'], 'k': rows['k'], 'v': rows['v'], 'o': rows['o'], 'qn': md['heads']['qn_bits'],
                      'kn': md['heads']['kn_bits'], 'beta': RD.pair(beta)},
            'units': units, 'veto_exp': 0, 'codes': codes,
            'columns': {'read': sorted(set(codes[p]['cols'][k] for p in codes for k in codes[p]['cols'])),
                        'separator': sorted(sepinfo)},
            'read': read, 'first_layer': RD.FIRST_LAYER, 'report': report,
            'coverage': 'texts of at most %d tokens (T <= Tmax, positions < Pmax); any token at the places %s' % (
                md['heads']['tmax'], report['places_any_token'])}


def check_any(md, prog, lib, groups, col, steps, sepinfo, sep_shift, anchor):
    """exact checks in rationals: exact places as in reading.check_marker; at a sep place, for the token of each class: the separator
    value is exactly theta (one rounding of an exact 24-bit sum), the S column after the norm is exactly 32 * 2^e * theta, and the gate
    is exactly 128 (so the unit writes exactly 2^-14)"""
    classes = lib['classes']
    for (kind, p, k), c in col.items():
        if kind != 'E':
            continue
        gr = groups[(p - 1) // 2]
        A = RD.class_combination(gr['F'], gr['tname'][(p, k)])
        rnd, dist = round_info(gr['hx'])
        for t in gr['ids']:
            i = gr['ids'].index(t)
            tot = Fraction(0)
            for cc, a in A.items():
                fidx = gr['F']['cols'].index(cc)
                assert dist[i, cc] > 2.0 ** -15
                tot += steps[c] / U * a * (U / Fraction(gr['F']['units'][fidx])) * Fraction(float(rnd[i, cc]))
            want = steps[c] if t in classes[k]['ids'] else 0
            if tot != want:
                raise Refused('marker check: place %d class %s token %d' % (p, k, t))
    SP = separators(lib)
    for c, s in sepinfo.items():
        st = SP['tokens'][str(s['token'])]
        x = from_bits(md['token_rows_bits'][str(s['token'])])
        hx = x / math.sqrt(float((x * x).mean()) + 1e-6)
        rnd, dist = round_info(hx)
        tot = Fraction(0)
        for cc, b in zip(st['cols'], st['row_bits']):
            assert dist[cc] > 2.0 ** -15
            tot += Fraction(from_bits([b])[0]) / Fraction(2) ** sep_shift[s['token']] * Fraction(float(rnd[cc]))
        val = RD.bf16_nearest(tot)
        if val != s['theta']:
            raise Refused('separator of token %d: value %s, expected %s' % (s['token'], val, s['theta']))
        zs = 32 * Fraction(2) ** s['o_exp'] * val
        gate = s['a0'] * 32 + Fraction(2) ** s['lam'] * zs
        if gate != 128:
            raise Refused('gate of column %d is %s for its own token' % (c, gate))
        if not (128 - s['X'] * s['mu'] + GATE_ERR <= -128 and s['a0'] * 32 <= -128):
            raise Refused('gate of column %d: margin' % c)


if __name__ == '__main__':
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('program')
    ap.add_argument('--lib', default=os.path.join(HERE, '..', 'library', 'qwen3_06b'))
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    prog, lib = RD.load(a.program, a.lib)
    R = reading(prog, lib)
    print(json.dumps(R['report']))
    import kit
    kit.write_json(RD.layer0_block(R, a.lib), a.out)
    print('wrote', a.out)

#!/usr/bin/env python3
"""check_validb_4b.py FILEDIR [PROGDIR]: the checks of the Lean progStages/validB, recomputed from a 4B file's frozen block files
(per program, by its slot ranges in file_summary.json): gate and up budgets, columns read, the block-check bounds of every unit,
the two uniform-bound sums. Prints a pass/fail line per check and the tightest values."""
import json, os, sys, glob, re
from fractions import Fraction as Fr

VC = os.environ.get('VC_ROOT') or os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
filedir = sys.argv[1]
progdir = sys.argv[2] if len(sys.argv) > 2 else None
R = json.load(open(VC + '/linking/library_4b/reading_4b.json'))
P = open(VC + '/library_4b/qwen3_4b_v2/cert/P.lean').read()
def expr(e):
    e = e.strip()
    mm = re.match(r'0x([0-9a-f]+)(?:\s*\+\s*2 \^ (\d+) \* \((.*)\))?$', e, re.S)
    lo = int(mm.group(1), 16)
    return lo if mm.group(2) is None else lo + (expr(mm.group(3)) << int(mm.group(2)))
vq = expr(re.search(r'^def vq : Nat := (.+)$', P, re.M).group(1))
Kn = int(re.search(r'^def Kn : Nat := (\d+)', P, re.M).group(1))
Ks = int(re.search(r'^def Ks : Nat := (\d+)', P, re.M).group(1))
d, sig, anchor, const = 2560, 4, int(R['anchor']), int(R['constant_column']['column'])
anchors = [int(a) for a in R['anchors']]
assert len(anchors) * 4 ** sig == d
def fld(c): return (vq >> (16 * c)) & 0xFFFF
vetozero = lambda c: fld(c) % 32768 == 0
allcode = [int(c) for p in R['codes'] for c in R['codes'][p]['cols'].values()]
rcols = set(int(c) for v in R['columns'].values() for c in v) | set(allcode)
pool = [c for c in range(d) if vetozero(c) and c != anchor and c not in anchors and c not in rcols]
readable = set([anchor, const]) | set(allcode) | set(pool)
Kv = Fr(Kn, 2 ** Ks)
def bf(b):
    s, e, f = b >> 15, (b >> 7) & 0xFF, b & 0x7F
    assert e != 255, b
    v = Fr(f, 128) * Fr(2) ** -126 if e == 0 else (1 + Fr(f, 128)) * Fr(2) ** (e - 127)
    return -v if s else v
S = json.load(open(os.path.join(filedir, 'file_summary.json')))
pp = S['per_program']
names = S.get('names', '').split(',')
order = list(pp)
blocks = {}
for f in sorted(glob.glob(os.path.join(filedir, 'blocks', 'layer_*.json'))):
    L = int(re.search(r'layer_(\d+)', f).group(1))
    if L == 0:
        continue
    J = json.load(open(f))
    g = {int(r['i']): r for r in J['matrices']['g']}
    u = {int(r['i']): r for r in J['matrices']['u']}
    blocks[L] = (g, u)
nc1 = R['codes']['1']['cols']
fail = {k: [] for k in ('gateBudget', 'upBudget', 'reads', 'vetoIneq', 'vexp40', 'entry40', 'len_d', 'sqOK', 'sqA')}
worst = {'gateBudget': 0, 'upBudget': 0, 'vexp': 0, 'entry_log2': -999, 'vetoIneq_ratio': 0, 'sqOK': 0, 'sqA': 0, 'len': 0}
nunits = 0
import math
for idx, P_ in enumerate(order):
    info = pp[P_]
    ncol = nc1.get('name_' + P_)
    assert ncol is not None, P_
    isB = False
    S_ = None
    if progdir and idx < len(names):
        src = open(os.path.join(progdir, names[idx] + '.py')).read() if os.path.exists(os.path.join(progdir, names[idx] + '.py')) else ''
        isB = 'sums' in (re.search(r'TEMPLATE\s*=\s*["\'](\w+)', src).group(1) if re.search(r'TEMPLATE\s*=\s*["\'](\w+)', src) else '')
    sq = 18 + int(info['code_square_sum'])
    worst['sqOK'] = max(worst['sqOK'], sq)
    if sq > 2 ** 19: fail['sqOK'].append(P_)
    if not isB:
        cm = max([int(v) for v in info['code_max'].values()] or [0])
        sqa = 18 + int(info['code_columns']) * cm * cm
        worst['sqA'] = max(worst['sqA'], sqa)
        if sqa > 2 ** 19: fail['sqA'].append(P_)
    for Ls, (a, b) in info['slots'].items():
        L = int(Ls)
        g, u = blocks[L]
        for j in range(a, b):
            nunits += 1
            gr = g.get(j); ur = u.get(j)
            gent = [(int(c), bf(int(x))) for c, x in (gr['rest'] if gr else [])]
            uent = [(int(c), bf(int(x))) for c, x in (ur['rest'] if ur else [])]
            vexp = int(gr['veto_exp']) if gr and gr['veto_exp'] is not None else 0
            fac = lambda c: Fr(2) ** sig if c == anchor else (Fr(2) ** (sig - 14) if c in (ncol, const) else 255 * Fr(2) ** (sig - 14))
            gb = sum(abs(v) * fac(c) for c, v in gent)
            ub = sum(abs(v) * (Fr(2) ** sig if c == anchor else 255 * Fr(2) ** (sig - 14)) for c, v in uent)
            worst['gateBudget'] = max(worst['gateBudget'], gb); worst['upBudget'] = max(worst['upBudget'], ub)
            if gb > 2 ** 31: fail['gateBudget'].append((P_, L, j))
            if ub > 2 ** 24: fail['upBudget'].append((P_, L, j))
            if any(c not in readable for c, _ in gent + uent): fail['reads'].append((P_, L, j, [c for c, _ in gent + uent if c not in readable][:4]))
            sg = sum(abs(v) for c, v in gent)
            lhs, rhs = 200 + 2 * d * sg, Fr(2 ** vexp) * Kv
            worst['vetoIneq_ratio'] = max(worst['vetoIneq_ratio'], float(lhs / rhs))
            if lhs > rhs: fail['vetoIneq'].append((P_, L, j))
            worst['vexp'] = max(worst['vexp'], vexp)
            if vexp > 40: fail['vexp40'].append((P_, L, j, vexp))
            m = max([abs(v) for _, v in gent + uent] or [Fr(0)])
            if m > 0: worst['entry_log2'] = max(worst['entry_log2'], math.log2(m))
            if m > 2 ** 40: fail['entry40'].append((P_, L, j))
            worst['len'] = max(worst['len'], len(gent), len(uent))
            if len(gent) > d or len(uent) > d: fail['len_d'].append((P_, L, j))
print('file', filedir)
print('programs', len(order), 'units', nunits, 'pool', len(pool), 'Kv', float(Kv))
for k, v in fail.items():
    print('%-11s %s %s' % (k, 'PASS' if not v else 'FAIL %d' % len(v), '' if not v else str(v[:3])))
print('tightest: gateBudget %.4g / 2^31 = %.3g; upBudget %.4g / 2^24 = %.3g; vexp %d / 40; max entry 2^%.2f / 2^40; veto ineq lhs/rhs %.3g; sqOK %d / %d; sqA %d / %d; longest row %d / %d' % (
    float(worst['gateBudget']), float(worst['gateBudget']) / 2 ** 31, float(worst['upBudget']), float(worst['upBudget']) / 2 ** 24, worst['vexp'],
    worst['entry_log2'], worst['vetoIneq_ratio'], worst['sqOK'], 2 ** 19, worst['sqA'], 2 ** 19, worst['len'], d))

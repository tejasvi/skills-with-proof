"""The universal reading layer of the Qwen3-4B host (linking/library_4b/FORMAT_4B.md), as a reading template of the 4B compiler:
reading(prog, lib, requests=None) -> the marker row (ten anchors at 1.0), the attention rows of layer 0, its MLP units, and the codes.

Layout, fixed once for the host (independent of the program; a program reads the places and classes it needs):
  place 1 the name (the names in NAMES_USED, a subset of NAMES_4B.txt, class "name_<text>"), places 2..17 the operand alphabet
  (69 classes: digits, A-Z, a-z, ( ) : - # / . with the class names of the program vocabulary; "other" implicit; place 17 is the
  delimiter place).  Place p is read by query head p - 1 (design A: every key exactly -1, a mark at a place reads as no class);
  the value dims copy single columns (weight 1), the o rows write them into the place's feature columns (one entry 2^o), and one
  unit per (place, class) has the sparse certified gate (anchor parts + integer weights on the place's feature columns), up 1 from
  the anchor and down 2^-14 / 128 into its code column, so the code is exactly 2^-14 for the token of the class and exactly 0
  otherwise.  One constant unit writes 2^-14 into the constant column.
Inputs (folder LIB4B, default linking/library_4b): read_layer.json, classes.json, names_4b_table.json, certs/values_4b.json,
certs/gates_4b.json and NAMES_4B_FILE.txt (the 200 names of every 4B file, one per line; another file through the environment
variable READING_4B_NAMES).
"""
import json
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'compiler'))
from bf16 import from_bits      # noqa: E402

LIB4B = os.environ.get('READING_4B_LIB', os.path.join(HERE, 'library_4b'))
CODE_EXP = -14
PLACES = 17
FIRST_LAYER = 1
ALPHABET = ([('digit_%d' % d, str(d)) for d in range(10)] + [('letter_%s' % c, c) for c in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'] +
            [('letter_%s' % c, c) for c in 'abcdefghijklmnopqrstuvwxyz'] +
            [('bracket_open', '('), ('bracket_close', ')'), ('colon', ':'), ('hyphen', '-'), ('hash', '#'), ('slash', '/'),
             ('period', '.')])


class Refused(Exception):
    pass


def frac_bits(x):
    """bit pattern of an exact rational that is a bf16 number (no rounding)"""
    x = Fraction(x)
    if x == 0:
        return 0
    s = 0x8000 if x < 0 else 0
    a = abs(x)
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while Fraction(2) ** e > a:
        e -= 1
    while Fraction(2) ** (e + 1) <= a:
        e += 1
    m = a / Fraction(2) ** e * 128 - 128
    if m.denominator != 1 or not 0 <= m < 128 or not -126 <= e <= 127:
        raise Refused('not a normal bf16 number: %s' % x)
    return s | ((e + 127) << 7) | int(m)


def pair(x):
    x = Fraction(x)
    return [x.numerator, x.denominator]


def load():
    md = json.load(open(os.path.join(LIB4B, 'read_layer.json')))
    vals = json.load(open(os.path.join(LIB4B, 'certs', 'values_4b.json')))
    gates = json.load(open(os.path.join(LIB4B, 'certs', 'gates_4b.json')))
    used = os.environ.get('READING_4B_NAMES') or os.path.join(LIB4B, 'NAMES_4B_FILE.txt')
    if not os.path.exists(used):
        raise Refused('no NAMES_4B_FILE.txt in %s (the names every 4B file uses, a subset of NAMES_4B.txt)' % LIB4B)
    names = [l.strip() for l in open(used) if l.strip()]
    allowed = set(l.strip() for l in open(os.path.join(LIB4B, 'NAMES_4B.txt')) if l.strip())
    bad = [n for n in names if n not in allowed]
    if bad:
        raise Refused('names not in the certified set: %s' % bad[:5])
    return md, vals, gates, names


def reading(prog, lib, requests=None):
    md, vals, gates, names = load()
    d = md['d']
    anchors = md['anchors']
    A = md['anchor']
    hd = 128
    Kv = Fraction(md['Kn'], 2 ** md['Ks'])
    vocab = json.load(open(os.path.join(LIB4B, 'classes.json'), encoding='utf-8'))
    tok_of_text = {}
    for cls, c in vocab['classes'].items():
        if c.get('ids'):
            tok_of_text[c['text']] = c['ids'][0]
    for r in json.load(open(os.path.join(LIB4B, 'names_4b_table.json')))['names']:
        tok_of_text[r['text']] = r['token']
    gate_of = {}
    for g in gates['classes']:
        gate_of[(g['kind'], g['token'])] = g
    # layout of the feature columns
    feat = {}                                            # (place, source column) -> feature column record
    for r in vals['feature_columns']:
        feat[(r['place'], r['source_column'])] = r
    feature_cols = sorted(set(r['residual_column'] for r in vals['feature_columns']))
    pool = [c for c in md['veto_zero_columns_by_thr'] if c not in set(feature_cols)]
    # classes per place
    place_classes = {1: [('name_%s' % n, n, 'name') for n in names]}
    for p in range(2, PLACES + 1):
        place_classes[p] = [(cls, text, 'alphabet') for cls, text in ALPHABET]
    need = sum(len(v) for v in place_classes.values()) + 1
    if need > len(pool):
        raise Refused('%d code columns needed, %d veto-zero columns left after the feature columns' % (need, len(pool)))
    col_iter = iter(pool)
    codes = {p: {'exp': CODE_EXP, 'cols': {}} for p in range(1, PLACES + 1)}
    rows = {'q': [], 'k': [], 'v': [], 'o': []}
    # q rows: head p - 1 reads anchor A with the query bits divided by the anchor's normalised value
    an = Fraction(md['anchor_normalised'])
    for p in range(1, PLACES + 1):
        j = p - 1
        q = from_bits(md['heads']['q_bits'][j])
        for f in range(hd):
            if q[f] != 0:
                rows['q'].append({'i': j * hd + f, 'veto_exp': None, 'rest': [[A, frac_bits(Fraction(q[f]) / an)]]})
    # k rows: lamK v + w e_A in every key dim of every group used
    kexp = int(round(math.log2(md['heads']['lamK'])))
    w = Fraction(*md['heads']['mark_key_anchor_weight'])
    groups = sorted(set((p - 1) // 4 for p in range(1, PLACES + 1)))
    for g in groups:
        for f in range(hd):
            rows['k'].append({'i': g * hd + f, 'veto_exp': kexp, 'rest': [[A, frac_bits(w)]]})
    # v rows: one-hot selectors with weight 1
    for r in vals['value_rows']:
        rows['v'].append({'i': r['row'], 'veto_exp': None, 'rest': [[r['source_column'], frac_bits(1)]]})
    # o rows: the feature columns
    for r in vals['feature_columns']:
        rows['o'].append({'i': r['residual_column'], 'veto_exp': None,
                          'rest': [[r['o_row']['entry_col'], frac_bits(Fraction(2) ** r['o_exp'])]]})
    beta = 2 * d                                          # largest value-row L1 norm 1
    units = []
    for p in range(1, PLACES + 1):
        for cls, text, kind in place_classes[p]:
            t = tok_of_text.get(text)
            if t is None:
                raise Refused('class %s: text %r is not in the class library' % (cls, text))
            g = gate_of.get((kind, t))
            if g is None:
                raise Refused('class %s (token %d): no certified gate' % (cls, t))
            cc = next(col_iter)
            codes[p]['cols'][cls] = cc
            gate = {}
            for i, (a_n, a_d) in enumerate(g['anchor_parts']):
                gate[str(anchors[i])] = Fraction(a_n, a_d)
            for c, jj, ue in zip(g['columns'], g['j'], g['u_exp']):
                fr = feat[(p, c)]
                lam = Fraction(jj) * Fraction(2) ** (g['u'] - ue) / (an * Fraction(2) ** fr['o_exp'])
                frac_bits(lam)
                gate[str(fr['residual_column'])] = lam
            B = sum(abs(x) for x in gate.values())      # the block check's clause uses the sum of the rest entries
            kv = 0
            while 200 + 2 * d * B > Fraction(2) ** kv * Kv:
                kv += 1
            units.append({'gate': {c: pair(x) for c, x in gate.items()}, 'up': {str(A): pair(1 / an)},
                          'down': {str(cc): pair(Fraction(2) ** CODE_EXP / 128)}, 'veto_exp': kv})
    const_col = next(col_iter)
    units.append({'gate': {str(A): pair(Fraction(128) / an)}, 'up': {str(A): pair(1 / an)},
                  'down': {str(const_col): pair(Fraction(2) ** CODE_EXP / 128)}, 'veto_exp': 0})
    read = {'p%d:%s' % (p, k): {'column': codes[p]['cols'][k], 'coeffs': {str(p): {k: 1}}, 'step': pair(Fraction(2) ** CODE_EXP)}
            for p in codes for k in codes[p]['cols']}
    report = {'variant': 'universal_4b', 'places': PLACES, 'names': len(names), 'operand_classes': len(ALPHABET),
              'feature_columns': len(feature_cols), 'code_columns': sum(len(c['cols']) for c in codes.values()),
              'units': len(units), 'max_gate_veto_exp': max(u['veto_exp'] for u in units),
              'columns_left': len(pool) - need}
    return {'marker_row': {str(a): [1, 1] for a in anchors}, 'anchor': A, 'anchors': anchors,
            'layer': {'q': rows['q'], 'k': rows['k'], 'v': rows['v'], 'o': rows['o'], 'qn': md['heads']['qn_bits'],
                      'kn': md['heads']['kn_bits'], 'beta': pair(beta)},
            'units': units, 'veto_exp': 0, 'codes': codes,
            'columns': {'read': sorted(set(c for p in codes for c in codes[p]['cols'].values())), 'separator': feature_cols,
                        'constant': [const_col]},
            'constant_column': {'column': const_col, 'value': [1, 2 ** 14]},
            'read': read, 'first_layer': FIRST_LAYER, 'report': report,
            'coverage': 'texts of at most %d tokens; every mark at position %d or later; any token at every place; an earlier '
                        'mark at a place reads as no class' % (md['heads']['tmax'], PLACES)}


if __name__ == '__main__':
    R = reading({}, {})
    print(json.dumps(R['report']))
    out = sys.argv[1] if len(sys.argv) > 1 else None
    if out:
        json.dump({k: v for k, v in R.items()}, open(out, 'w'))
        print('wrote', out)

#!/usr/bin/env python3
"""gen_block.py: the Lean certificate that an added layer, given as block.json (notes/block_format.md, version 1), meets
NetSem2.BlockOK relative to the table certificate of its checkpoint (veto, margin Kn/2^Ks, thresholds), via Cert.blockOK_of_chk;
and the theorem that the patched model keeps every logit of every sequence of ordinary tokens.

  python3 -I gen_block.py --block block.json --cert CERTDIR --name Qwen3_06B [--blk Blk] [--out DIR]

CERTDIR holds P.lean and MANIFEST.txt of the table certificate (code/cert/gen_cert.py) of the same checkpoint.
Pure Python (no numpy).  First mirrors Cert.blockChkB exactly with whole numbers and prints every clause that fails and the
smallest margins; writes DIR/<name>/<blk>.lean (data + `decide +kernel` check, needs only Models.<name>.P) and
DIR/<name>/<blk>Main.lean (BlockOK + unchanged logits; needs the whole table certificate) only if every clause holds.
Exit code 0 and last line "BLOCK PASSES" if so.
"""
import argparse, hashlib, json, os, re, sys
from fractions import Fraction

ap = argparse.ArgumentParser()
ap.add_argument('--block', required=True); ap.add_argument('--cert', required=True); ap.add_argument('--name', required=True)
ap.add_argument('--blk', default='Blk'); ap.add_argument('--out', default=None)
ap.add_argument('--force', action='store_true', help='write the Lean files even if a clause fails (to test that the kernel refuses)')
a = ap.parse_args()

# ---------------------------------------------------------------- the table certificate
P = open(os.path.join(a.cert, 'P.lean')).read()
def getnat(name):
    m = re.search(r'^def %s : Nat := (\d+)$' % name, P, re.M)
    assert m, name
    return int(m.group(1))
def parse_expr(e):
    e = e.strip()
    mm = re.match(r'0x([0-9a-f]+)(?:\s*\+\s*2 \^ (\d+) \* \((.*)\))?$', e, re.S)
    assert mm, e[:80]
    lo = int(mm.group(1), 16)
    if mm.group(2) is None: return lo
    return lo + (parse_expr(mm.group(3)) << int(mm.group(2)))
d = getnat('dd'); Kn = getnat('Kn'); Ks = getnat('Ks'); V = getnat('V'); en = getnat('en'); ed = getnat('ed')
vq = parse_expr(re.search(r'^def vq : Nat := (.+)$', P, re.M).group(1))
tq = parse_expr(re.search(r'^def tq : Nat := (.+)$', P, re.M).group(1))
man = {}
for line in open(os.path.join(a.cert, 'MANIFEST.txt')).read().splitlines():
    if ' ' in line:
        k_, v_ = line.split(' ', 1); man[k_] = v_
vint = [int(x) for x in man['veto_int'].split()]
assert len(vint) == d and int(man['d']) == d and int(man['Kn']) == Kn
import struct
assert hashlib.sha256(struct.pack('<%dq' % d, *vint)).hexdigest() == man['veto_int64_sha256']

def fld(Pn, c): return (Pn >> (16 * c)) & 0xFFFF
for c in range(d):
    assert fld(vq, c) == abs(vint[c]) + 32768 * (vint[c] < 0), c
K = max(0, (d - 1).bit_length())          # smallest K with d <= 2^K
assert d <= 2 ** K

# ---------------------------------------------------------------- mirrors of the Lean definitions (Cert.*)
def magOf(b):
    e = b // 128 % 256
    return b % 128 if e == 0 else (128 + b % 128) * 2 ** (e - 1)
def magU(b): return magOf(b % 65536) * 2 ** 167
def finB(b): return b % 65536 // 128 % 256 != 255
def log2(n): return n.bit_length() - 1 if n > 0 else 0
def vInt(c):
    f = fld(vq, c)
    return f % 32768 if f // 32768 == 0 else -(f % 32768)
def encOk(z, k):
    if z == 0: return True
    l = log2(abs(z))
    return 1 <= l + k + 127 <= 254 and (l < 7 or abs(z) % 2 ** (l - 7) == 0)
def encode(z, k):
    if z == 0: return 0
    l = log2(abs(z)); n = abs(z)
    mant = n // 2 ** (l - 7) if 7 <= l else n * 2 ** (7 - l)
    return (32768 if z < 0 else 0) + max(0, l + k + 127) * 128 + (mant - 128)
def toNat(x): return x if x > 0 else 0
vSum = sum(fld(vq, c) % 32768 for c in range(2 ** K))
def restSum(rest): return sum(magU(b) for _, b in rest)
def rowChkB(r):
    if not all(finB(b) for _, b in r['rest']): return False
    if r['vexp'] is None: return True
    k = r['vexp']
    return all(fld(vq, c) % 32768 == 0 or encOk(vInt(c), k) for c in range(2 ** K))
def find(rows, i):
    for r in rows:
        if r['i'] == i: return r
    return None
def rowBound(rows, i):
    r = find(rows, i)
    if r is None: return 0
    return restSum(r['rest']) + (0 if r['vexp'] is None else vSum * 2 ** toNat(r['vexp'] + 300))

# ---------------------------------------------------------------- the block
raw = open(a.block, 'rb').read()
J = json.loads(raw)
block_sha = hashlib.sha256(raw).hexdigest()
errs = []
def need(c, msg):
    if not c: errs.append(msg)
need(J.get('d') == d, 'd %s != certificate d %d' % (J.get('d'), d))
need(J.get('veto_sha256') == man['veto_int64_sha256'], 'veto_sha256 does not match the certificate')
H, G, hd, F = J['H'], J['G'], J['head_dim'], J['F']
assert hd % 2 == 0; M = hd // 2
QK = bool(J['qk_norm']); grp = J['grp']
need(len(grp) == H and all(0 <= g < G for g in grp), 'grp')
need(J.get('n1') == 'ones' and J.get('n2') == 'ones', 'n1/n2 must be "ones"')
qn = list(J.get('qn') or []); kn = list(J.get('kn') or [])
need(len(qn) <= hd and len(kn) <= hd, 'qn/kn longer than head_dim')
need(all(isinstance(b, int) and 0 <= b < 65536 for b in qn + kn), 'qn/kn bits')
bN, bD = J['beta']; bN = int(bN); bD = int(bD)
need(bN > 0 and bD > 0, 'beta must be positive')
shape = {'q': (H * hd, d), 'k': (G * hd, d), 'v': (G * hd, d), 'o': (d, H * hd), 'g': (F, d), 'u': (F, d), 'dn': (d, F)}
mats = {}
for nm in ['q', 'k', 'v', 'o', 'g', 'u', 'dn']:
    rows = []
    seen = set()
    for r in J['matrices'].get(nm, []):
        i = int(r['i']); k = r.get('veto_exp'); k = None if k is None else int(k)
        need(0 <= i < shape[nm][0], '%s row %d out of range' % (nm, i))
        need(i not in seen, '%s row %d listed twice' % (nm, i)); seen.add(i)
        cols = set(); rest = []
        for c, b in r['rest']:
            c = int(c); b = int(b)
            need(0 <= c < shape[nm][1], '%s row %d column %d out of range' % (nm, i, c))
            need(c not in cols, '%s row %d column %d listed twice' % (nm, i, c)); cols.add(c)
            need(0 <= b < 65536, '%s row %d column %d bits %d' % (nm, i, c, b))
            if k is not None: need(vint[c] == 0 if c < d else True, '%s row %d: rest column %d where the veto is not zero' % (nm, i, c))
            if b != 0: rest.append((c, b))        # +0 entries are the same as absent ones; -0 (32768) is kept
        rows.append({'i': i, 'vexp': k, 'rest': rest})
    mats[nm] = rows
for nm in ['v', 'o', 'u', 'dn']:
    need(all(r['vexp'] is None for r in mats[nm]), '%s rows must not have a veto part' % nm)
for nm in mats:
    for r in mats[nm]:
        need(r['vexp'] is None or r['vexp'] >= -300, '%s row %d veto_exp below -300' % (nm, r['i']))
        need(rowChkB(r), '%s row %d: a rest entry is not finite, or 2^k * v_c is not an exact normal bf16 number' % (nm, r['i']))
for nm in ['q', 'k']:
    for r in mats[nm]:
        need(rowBound(mats[nm], r['i']) <= 2 ** 314, '%s row %d: L1 norm above 2^14' % (nm, r['i']))
for b in qn + kn:
    need(finB(b) and magU(b) <= 2 ** 320, 'qn/kn entry %d not finite or above 2^20' % b)
vmarg = []
for r in mats['v']:
    lhs = rowBound(mats['v'], r['i']) * (2 * d) * bD; rhs = bN * 2 ** 300
    need(lhs <= rhs, 'v row %d: (sum |v|) * 2d above beta' % r['i'])
    if lhs: vmarg.append(Fraction(rhs, lhs))
need(bD <= bN * 2 ** 50, 'beta below 2^-50'); need(bN <= 2 ** 30 * bD, 'beta above 2^30')
omarg = []
for r in mats['o']:
    R = rowBound(mats['o'], r['i'])
    need(R <= 2 ** 320, 'o row %d: L1 norm above 2^20' % r['i'])
    if R:
        lhs = 10240 * bN * R + 1024 * bD * 2 ** 250; rhs = magU(fld(tq, r['i'])) * bD
        need(lhs <= rhs, 'o row %d: 10 beta sum|o| + 2^-50 above thr/1024 (thr bits %d)' % (r['i'], fld(tq, r['i'])))
        omarg.append(Fraction(rhs, lhs))
gmarg = []
for r in mats['g']:
    R = rowBound(mats['g'], r['i'])
    need(R <= 2 ** 383, 'g row %d: L1 norm above 2^83' % r['i'])
    if R:
        if r['vexp'] is None:
            need(False, 'g row %d: not zero and without a veto part' % r['i'])
        else:
            lhs = (200 * 2 ** 300 + 2 * d * restSum(r['rest'])) * 2 ** Ks; rhs = 2 ** toNat(r['vexp'] + 300) * Kn
            need(lhs <= rhs, 'g row %d: 200 + 2 d B above 2^k Kv' % r['i'])
            gmarg.append(Fraction(rhs, lhs))
for r in mats['u']:
    need(rowBound(mats['u'], r['i']) <= 2 ** 383, 'u row %d: L1 norm above 2^83' % r['i'])

def fmt(fr): return '%.4g' % float(fr) if fr else '-'
print('block %s sha256 %s' % (a.block, block_sha))
print('model %s d %d H %d G %d head_dim %d F %d qk_norm %s; K %d; Kn/2^Ks = %.6g; beta = %d/%d' % (a.name, d, H, G, hd, F, QK, K, Kn / 2.0 ** Ks, bN, bD))
print('rows: ' + ', '.join('%s %d' % (nm, len(mats[nm])) for nm in mats) + '; gate rows with veto %d' % sum(r['vexp'] is not None for r in mats['g']))
print('smallest margins (needed / allowed): v %s, o %s, g %s' % (fmt(min(vmarg) if vmarg else None), fmt(min(omarg) if omarg else None), fmt(min(gmarg) if gmarg else None)))
if errs:
    for e in errs[:200]: print('FAIL', e)
    print('BLOCK FAILS: %d clauses' % len(errs))
    if not (a.force and a.out): sys.exit(1)
if not a.out:
    print('BLOCK PASSES (check only, nothing written)'); sys.exit(0)

# ---------------------------------------------------------------- Lean
ns = 'Models.%s' % a.name
od = os.path.join(a.out, a.name); os.makedirs(od, exist_ok=True)
def row_lean(r):
    k = 'none' if r['vexp'] is None else ('some (%d)' % r['vexp'])
    return '⟨%d, %s, [%s]⟩' % (r['i'], k, ', '.join('(%d, %d)' % e for e in r['rest']))
CH = 128
with open(os.path.join(od, a.blk + '.lean'), 'w') as f:
    f.write('/- generated by code/cert/gen_block.py from %s (sha256 %s):\nthe added layer of %s as data, and the kernel check that it meets the conditions of Cert.blockChkB. -/\n'
            % (os.path.basename(a.block), block_sha, a.name))
    f.write('import Cert.BlockFinal\nimport %s.P\n\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 100000\n\nnamespace %s.%s\nopen %s\n\n' % (ns, ns, a.blk, ns))
    for nm in ['q', 'k', 'v', 'o', 'g', 'u', 'dn']:
        rows = mats[nm]
        # parts of at most CH rows and at most 16384 rest pairs (long list literals hit Lean's recursion limit)
        parts, cur, npairs = [], [], 0
        for r in rows:
            if cur and (len(cur) >= CH or npairs + len(r['rest']) > 16384):
                parts.append(cur); cur, npairs = [], 0
            cur.append(r); npairs += len(r['rest'])
        if cur: parts.append(cur)
        parts = parts or [[]]
        for j, pt in enumerate(parts):
            f.write('def %s_%d : List Cert.RowSpec := [%s]\n' % (nm, j, ',\n  '.join(row_lean(r) for r in pt)))
        f.write('def %s : List Cert.RowSpec := %s\n\n' % (nm, ' ++ '.join('%s_%d' % (nm, j) for j in range(len(parts)))))
    f.write('def qn : List Nat := [%s]\ndef kn : List Nat := [%s]\n' % (', '.join(map(str, qn)), ', '.join(map(str, kn))))
    f.write('def B : Cert.BlockData := ⟨q, k, v, o, g, u, dn, qn, kn, %d, %d⟩\n' % (bN, bD))
    f.write('def KK : Nat := %d\n\ntheorem hK : dd ≤ 2 ^ KK := by decide\n\n' % K)
    f.write('/-- the kernel computes the whole check -/\ntheorem chk : Cert.blockChkB B vq tq dd Kn Ks KK = true := by decide +kernel\n\nend %s.%s\n' % (ns, a.blk))
with open(os.path.join(od, a.blk + 'Main.lean'), 'w') as f:
    f.write('''/- generated by code/cert/gen_block.py from %s (sha256 %s).
The added layer of %s meets BlockOK relative to the table certificate of the checkpoint; so the patched model (this layer
after the embedding, any rows for the trigger tokens) gives every logit of every sequence of ordinary tokens (at most Tmax)
bit for bit as the original model, whatever the rest of the model is, on every machine that meets contract v2 for these shapes. -/
import %s.Main
import %s.%s

open NetSem NetSem2

namespace %s.%s

/-- the added layer -/
def A : Layer dd %d %d %d %d := Cert.layerOf B vq dd %d %d %d %d

theorem block_ok {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} (hdsz : Sz2 Ns dd) (hmsz : Sz2 Ns (2 * %d))
    (hsq : Sh2 Ws (Fin %d × HD %d) (Fin dd)) (hsk : Sh2 Ws (Fin %d × HD %d) (Fin dd)) (hso : Sh2 Ws (Fin dd) (Fin %d × HD %d))
    (hsg : Sh2 Ws (Fin %d) (Fin dd)) (hsd : Sh2 Ws (Fin dd) (Fin %d)) :
    BlockOK Ws Ns A ((B.bN : ℝ) / B.bD) vv ((Kn : ℝ) / 2 ^ Ks) thr :=
  Cert.blockOK_of_chk chk hK (by decide) hdsz hmsz (by decide) hsq hsk hso hsg hsd

theorem unchanged {K : Kernel} {Tmax : ℕ} {Ws : Finset (ℕ × ℕ)} {Ns : Finset ℕ} {T : ℕ}
    (hK : K.Ok2 ((en : ℝ) / ed) %d Tmax Ws Ns) (hdsz : Sz2 Ns dd) (hmsz : Sz2 Ns (2 * %d))
    (hsq : Sh2 Ws (Fin %d × HD %d) (Fin dd)) (hsk : Sh2 Ws (Fin %d × HD %d) (Fin dd)) (hso : Sh2 Ws (Fin dd) (Fin %d × HD %d))
    (hsg : Sh2 Ws (Fin %d) (Fin dd)) (hsd : Sh2 Ws (Fin dd) (Fin %d))
    (N : Model V dd) (hN : N.emb = E) (grp : Fin %d → Fin %d) (rows : Fin V → Fin dd → B16) (ts : Fin T → Fin V)
    (hT : T ≤ Tmax) (hord : ∀ p, ord (ts p)) :
    (N.patch (fun x => K.layerG %s grp A x) ord rows).logits ts = N.logits ts :=
  unchanged_of_ok hK (by unfold en ed; norm_num) table_ok N hN %s grp (block_ok hdsz hmsz hsq hsk hso hsg hsd) rows ts hT hord

end %s.%s
''' % (os.path.basename(a.block), block_sha, a.name, ns, ns, a.blk, ns, a.blk,
       H, G, M, F, H, G, M, F, M, H, M, G, M, H, M, F, F,
       M, M, H, M, G, M, H, M, F, F, H, G, 'true' if QK else 'false', 'true' if QK else 'false', ns, a.blk))
open(os.path.join(od, a.blk + '.MANIFEST.txt'), 'w').write('block %s\nblock_sha256 %s\nmodel %s\nveto_int64_sha256 %s\nK %d\nbeta %d/%d\nqk_norm %s\n'
                                                          % (os.path.basename(a.block), block_sha, a.name, man['veto_int64_sha256'], K, bN, bD, QK))
print('wrote %s/%s.lean and %sMain.lean' % (od, a.blk, a.blk))
print('BLOCK FAILS (Lean written because of --force)' if errs else 'BLOCK PASSES')
sys.exit(1 if errs else 0)

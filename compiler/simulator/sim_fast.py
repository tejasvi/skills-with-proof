"""The exact simulator of sim.py with whole-number arithmetic: every value is an integer N standing for N * 2^-P, which
is exact for every bf16 number and every product of two bf16 numbers in use here (sizes from 2^-60 to 2^60). The steps and
the clauses that fix their results are those of sim.py; count_worst.py checks that the two agree.

Bounded unknowns (for readings whose layer 0 leaves some columns known only within an interval, e.g. a separator value for
foreign tokens): run(layer0=fn) starts at layer 1 from fn(tokens) = (exact entries, intervals). An interval column enters the
norm's bound with its smallest and largest square (the stored values of every exact column must be fixed for every rho in
that range), may never be read by a gate, up or veto part (the input fails: its exactness would depend on the unknown value),
becomes exact only when a write absorbs it (|interval| <= |write| / 1024), and enters Held's off-support bound by its size.
"""
import json, math, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'compiler'))
import kit
from sim import Fail, held

P = 120                       # value = N * 2^-P
ONE = 1 << P


def to_int(q):
    q = Fraction(q)
    n = q * ONE
    if n.denominator != 1:
        raise ValueError('value below the resolution 2^-%d: %s' % (P, q))
    return n.numerator


def round_int(N, where):
    """nearest bf16 number to the exact value N * 2^-P; Fail on a tie or outside the normal range"""
    if N == 0:
        return 0
    a = abs(N)
    L = a.bit_length()
    e = L - 1 - P
    if e < -126 or e > 127:
        raise Fail('%s: value 2^%d outside the normal range' % (where, e))
    if L <= 8:
        return N
    sh = L - 8
    q, r = divmod(a, 1 << sh)
    half = 1 << (sh - 1)
    if r > half:
        q += 1
    elif r == half:
        raise Fail('%s: a tie in the rounding' % where)
    out = q << sh
    return out if N > 0 else -out


def tz(n):
    """number of trailing zero bits of a nonzero integer"""
    return (n & -n).bit_length() - 1


class Layer:
    def __init__(self, J, veto):
        M = J['matrices']
        self.attn = any(r['rest'] or r.get('veto_exp') is not None for r in M.get('o', []))
        g, u = {}, {}
        for r in M.get('g', []):
            g[int(r['i'])] = (r.get('veto_exp'), [(int(c), to_int(kit.value(b))) for c, b in r['rest']])
        for r in M.get('u', []):
            u[int(r['i'])] = [(int(c), to_int(kit.value(b))) for c, b in r['rest']]
        self.units = sorted(set(g) & set(u))
        self.g, self.u = g, u
        self.down = {}
        for r in M.get('dn', []):
            c = int(r['i'])
            for j, b in r['rest']:
                self.down.setdefault(int(j), []).append((c, to_int(kit.value(b))))


class FastSim:
    def __init__(self, layer_files, marker_row_file, cert_dir, attention=None):
        self.m = kit.Model(cert_dir)
        self.eps = Fraction(self.m.manifest.get('eps', '1/1000000'))
        mr = json.load(open(marker_row_file))
        self.marker_row = {c: to_int(kit.value(b)) for c, b in enumerate(mr['bits']) if b not in (0, 32768)}
        self.layers = [Layer(json.load(open(f)), self.m.veto) for f in layer_files]
        self.attention = attention
        self.veto = self.m.veto

    def lin(self, prods, where):
        """products as integers at scale 2^-2P; lin_exact24, then the nearest bf16 number (scale 2^-P)"""
        nz = [p for p in prods if p]
        if not nz:
            return 0
        e = min(tz(p) for p in nz)
        if sum(abs(p) for p in nz) > (1 << (24 + e)):
            raise Fail('%s: products exceed 24 bits' % where)
        s = sum(nz)
        if s % ONE:
            raise Fail('%s: sum below the resolution' % where)
        return round_int(s // ONE, where)

    def norm(self, x, where, unknown=None):
        d = self.m.d
        s2 = sum(v * v for v in x.values())
        s2_lo = s2_hi = s2
        for lo, hi in (unknown or {}).values():
            s2_hi += max(lo * lo, hi * hi)
            s2_lo += 0 if lo <= 0 <= hi else min(lo * lo, hi * hi)
        rho2 = Fraction(s2, ONE * ONE * d) + self.eps
        rho2_lo = Fraction(s2_lo, ONE * ONE * d) + self.eps
        rho2_hi = Fraction(s2_hi, ONE * ONE * d) + self.eps
        h = {}
        for c, v in x.items():
            if v == 0:
                continue
            t2 = Fraction(v * v, ONE * ONE) / rho2
            if t2 < Fraction(1, 2 ** 252):
                raise Fail('%s: x_%d / rho below 2^-126' % (where, c))
            r = abs(round_int(to_int(Fraction(math.sqrt(float(t2)))), where))
            L = r.bit_length()
            ulp = 1 << max(0, L - 8)
            pred = r - (ulp >> 1 if (r & (r - 1)) == 0 else ulp)
            succ = r + ulp
            lo_mid = Fraction(pred + r, 2 * ONE)
            hi_mid = Fraction(r + succ, 2 * ONE)
            k1 = (1 - Fraction(1, 65536)) ** 2
            k2 = (1 + Fraction(1, 65536)) ** 2
            t2_min = Fraction(v * v, ONE * ONE) / rho2_hi        # the unknown entries move rho within [rho_lo, rho_hi]
            t2_max = Fraction(v * v, ONE * ONE) / rho2_lo
            if not (lo_mid * lo_mid < t2_min * k1 and t2_max * k2 < hi_mid * hi_mid):
                raise Fail('%s: x_%d / rho within 2^-16 of a rounding boundary' % (where, c))
            h[c] = r if v > 0 else -r
        return h

    def mlp(self, L, x, where, unknown=None):
        h = self.norm(x, where + ' norm', unknown)
        hv = [(c, v) for c, v in h.items() if self.veto[c] != 0]
        unk = set(unknown or ())
        unk_veto = [c for c in unk if self.veto[c] != 0]
        active = []
        for j in L.units:
            k, rest = L.g[j]
            if unk and (any(c in unk for c, _ in rest) or any(c in unk for c, _ in L.u[j]) or (k is not None and unk_veto)):
                raise Fail('%s unit %d: reads a column whose value is only bounded' % (where, j))
            prods = [w * h[c] for c, w in rest if c in h]
            if k is not None and hv:
                prods += [(self.veto[c] << k) * v * ONE if k >= 0 else self.veto[c] * v * ONE // (1 << -k) for c, v in hv]
            g = self.lin(prods, '%s unit %d gate' % (where, j))
            if g <= -128 * ONE or g == 0:
                continue
            if g < 128 * ONE:
                raise Fail('%s unit %d: SiLU at %s, where the contract fixes no value' % (where, j, g / ONE))
            up = self.lin([w * h[c] for c, w in L.u[j] if c in h], '%s unit %d up' % (where, j))
            if up == 0:
                continue
            prod = g * up
            if prod % ONE:
                raise Fail('%s unit %d: product below the resolution' % (where, j))
            b = prod // ONE
            if round_int(b, where) != b:
                raise Fail('%s unit %d: product not a bf16 number' % (where, j))
            active.append((j, b))
        cols = {}
        for j, b in active:
            for c, w in L.down.get(j, ()):
                cols.setdefault(c, []).append(w * b)
        return {c: self.lin(ps, '%s down %d' % (where, c)) for c, ps in cols.items()}, active

    def run(self, tokens=None, attn_out0=None, layer0=None):
        x = dict(self.marker_row)
        unknown = {}
        trace = []
        start = 0
        if layer0 is not None:                   # an exact model of layer 0 (attention and MLP): start at layer 1
            ex, iv = layer0(tokens)
            x = {c: to_int(v) for c, v in ex.items() if v}
            unknown = {c: (to_int(lo), to_int(hi)) for c, (lo, hi) in iv.items()}
            start = 1
        for i, L in enumerate(self.layers):
            if i < start:
                continue
            where = 'layer %d' % i
            if L.attn and i > 0:
                raise Fail('%s: attention rows after the reading layer' % where)
            if L.attn or (i == 0 and attn_out0 is not None and self.attention is None):
                ao = self.attention(i, tokens) if self.attention else (attn_out0 if i == 0 else None)
                if ao is None:
                    raise Fail('%s: attention rows but no attention model' % where)
                for c, v in ao.items():
                    x[c] = round_int(x.get(c, 0) + to_int(v), where + ' attention add %d' % c)
            out, active = self.mlp(L, x, where, unknown)
            for c, v in out.items():
                if c in unknown:
                    lo, hi = unknown[c]
                    if v != 0 and max(abs(lo), abs(hi)) * 1024 <= abs(v):
                        del unknown[c]                 # absorbed: the sum is exactly v for every value in the interval
                        x[c] = v
                        continue
                    if v != 0:
                        raise Fail('%s: a write meets a column whose value is only bounded' % where)
                    continue
                x[c] = round_int(x.get(c, 0) + v, where + ' mlp add %d' % c)
            x = {c: v for c, v in x.items() if v}
            trace.append(len(active))
        self.last_unknown = {c: (Fraction(lo, ONE), Fraction(hi, ONE)) for c, (lo, hi) in unknown.items()}
        return {c: Fraction(v, ONE) for c, v in x.items()}, trace


def held_bounded(x, unknown, u, eZ, d, Y=Fraction(2) ** 39):
    """Held with bounded unknowns: an interval column must lie off the support of u, and its size counts against Y"""
    for c, (lo, hi) in unknown.items():
        if u[c] != 0:
            return False, 'column %d on the support of u is only bounded' % c
        if max(abs(lo), abs(hi)) > Y:
            return False, 'column %d is bounded only by %s > Y' % (c, float(max(abs(lo), abs(hi))))
    return held(x, u, eZ, d, Y)

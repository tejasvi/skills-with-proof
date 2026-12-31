"""Exact simulator of the added layers at the marker, under the contract's arithmetic.

It reads the compiled layers exactly as the checker reads them (block files with bf16 bit patterns, and the marker row) and
emulates every step at the marker with exact rationals. A step counts only where a clause of the contract fixes its result:
  * RMSNorm (weights 1): rms_tight, the stored value is the bf16 number nearest to x_c / rho when x_c / rho is at least 2^-126
    in size and no rounding boundary lies within 2^-16 of it (relative);
  * linear maps (gate, up, down): lin_exact24, the products are whole multiples of one power of two 2^e and their sizes add up
    to at most 2^24 * 2^e; the result is then the bf16 number nearest to the exact sum, which must be a bf16 number itself or
    lie strictly between two (no tie);
  * SiLU: 0 at or below -128 and at 0, the input itself at or above 128;
  * products and residual additions: the nearest bf16 number to the exact value (IEEE), with no tie.
Any other case is recorded as a failure of exactness, with the layer, the step and the column or unit.
Attention: layers whose attention writes anything are emulated by a function passed in (the reading template's own exact
model of its heads); layers without attention rows add nothing there.

The result is the residual at the marker after the last added layer, and the check that it has the certified form of an
answer: Held(x, p, u, eZ, 63 2^eZ + 2^20, Y), that is x_c = u_c 2^eZ where u_c != 0, |x_c| <= Y where u_c = 0.
"""
import json, math, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'compiler'))
import kit

TWO = Fraction(2)


def floor_log2(q):
    q = abs(Fraction(q))
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if q >= TWO ** (e + 1):
        e += 1
    if q < TWO ** e:
        e -= 1
    return e


def neighbours(t):
    """the two bf16 numbers around t (t exact, not 0, normal range), and the midpoint between them"""
    a = abs(t)
    e = floor_log2(a)
    ulp = TWO ** (e - 7)
    lo = (a // ulp) * ulp
    hi = lo + ulp
    s = 1 if t > 0 else -1
    return s * lo, s * hi, s * (lo + hi) / 2


def pred(r):
    """the bf16 number just below a positive normal bf16 number r"""
    e = floor_log2(r)
    return r - TWO ** (e - 8) if r == TWO ** e else r - TWO ** (e - 7)


def succ(r):
    """the bf16 number just above a positive normal bf16 number r"""
    return r + TWO ** (floor_log2(r) - 7)


def round_exact(t):
    """nearest bf16 number to an exact rational; (value, ok): ok False on a tie or outside the normal range"""
    t = Fraction(t)
    if t == 0:
        return Fraction(0), True
    e = floor_log2(t)
    if e < -126 or e > 127:
        return None, False
    lo, hi, mid = neighbours(t)
    if lo == t:
        return t, True
    if t == mid:
        return None, False
    return (lo if abs(t - lo) < abs(t - hi) else hi), True


def valuation(q):
    """largest e with q a whole multiple of 2^e (q a nonzero dyadic rational)"""
    q = Fraction(q)
    n, d = abs(q.numerator), q.denominator
    assert d & (d - 1) == 0, 'not dyadic'
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v - (d.bit_length() - 1)


class Fail(Exception):
    pass


class Layer:
    """the MLP of one block file in a form fast to evaluate at the marker"""

    def __init__(self, J, veto):
        self.index = J.get('layer')
        M = J['matrices']
        self.attn = any(r['rest'] or r.get('veto_exp') is not None for r in M.get('o', []))
        self.units = {}
        for r in M.get('g', []):
            k = r.get('veto_exp')
            rest = {int(c): kit.value(b) for c, b in r['rest']}
            self.units.setdefault(int(r['i']), {})['g'] = (k, rest)
        for r in M.get('u', []):
            self.units.setdefault(int(r['i']), {})['u'] = {int(c): kit.value(b) for c, b in r['rest']}
        self.down = {}
        for r in M.get('dn', []):
            c = int(r['i'])
            for j, b in r['rest']:
                self.down.setdefault(int(j), {})[c] = kit.value(b)
        self.veto = veto
        self.vcols = [c for c, v in enumerate(veto) if v != 0]


class Sim:
    def __init__(self, layer_files, marker_row_file, cert_dir, attention=None):
        self.m = kit.Model(cert_dir)
        self.eps = Fraction(self.m.manifest.get('eps', '1/1000000'))
        mr = json.load(open(marker_row_file))
        self.marker_row = [kit.value(b) for b in mr['bits']]
        self.layers = [Layer(json.load(open(f)), self.m.veto) for f in layer_files]
        self.attention = attention

    # ---------------------------------------------------------------------------------------- steps
    def norm(self, x, where):
        """RMSNorm with weights 1 at the marker, exact by rms_tight (see the module text)"""
        d = self.m.d
        rho2 = sum(v * v for v in x.values()) / d + self.eps
        h = {}
        for c, v in x.items():
            if v == 0:
                continue
            t2 = v * v / rho2                        # (x_c / rho)^2, exact
            if t2 < TWO ** -252:
                raise Fail('%s: x_%d / rho below 2^-126' % (where, c))
            r, _ = round_exact(Fraction(math.sqrt(float(t2))))
            r = abs(r)
            lo_mid = (pred(r) + r) / 2
            hi_mid = (r + succ(r)) / 2
            if not (lo_mid * lo_mid < t2 * (1 - TWO ** -16) ** 2 and t2 * (1 + TWO ** -16) ** 2 < hi_mid * hi_mid):
                raise Fail('%s: x_%d / rho within 2^-16 of a rounding boundary' % (where, c))
            h[c] = r if v > 0 else -r
        return h

    def lin(self, terms, where):
        """exact sum of products (list of Fractions) under lin_exact24; returns the stored bf16 value"""
        nz = [p for p in terms if p != 0]
        if not nz:
            return Fraction(0)
        e = min(valuation(p) for p in nz)
        if e < -126 - 14:
            raise Fail('%s: products below the normal range' % where)
        if sum(abs(p) for p in nz) > TWO ** 24 * TWO ** e:
            raise Fail('%s: products exceed 24 bits' % where)
        r, ok = round_exact(sum(nz))
        if not ok:
            raise Fail('%s: sum %s ties or leaves the range' % (where, float(sum(nz))))
        return r

    def silu(self, g, where):
        if g <= -128 or g == 0:
            return Fraction(0)
        if g >= 128:
            return g
        raise Fail('%s: SiLU at %s, where the contract fixes no value' % (where, g))

    def add(self, a, b, where):
        r, ok = round_exact(a + b)
        if not ok:
            raise Fail('%s: residual addition %s + %s ties' % (where, float(a), float(b)))
        return r

    def mlp(self, L, x, where):
        h = self.norm(x, where + ' norm')
        out = {}
        active = []
        hv = {c: v for c, v in h.items() if self.m.veto[c] != 0}
        for j, un in L.units.items():
            g = Fraction(0)
            if 'g' in un:
                k, rest = un['g']
                terms = [w * h[c] for c, w in rest.items() if c in h]
                if k is not None:
                    terms += [TWO ** k * self.m.veto[c] * v for c, v in hv.items()]
                g = self.lin(terms, '%s unit %d gate' % (where, j))
            a = self.silu(g, '%s unit %d' % (where, j)) if 'u' in un else Fraction(0)
            if a == 0:
                continue
            up = self.lin([w * h[c] for c, w in un.get('u', {}).items() if c in h], '%s unit %d up' % (where, j))
            b, ok = round_exact(a * up)
            if not ok or a * up != b:
                raise Fail('%s unit %d: product %s * %s not exact' % (where, j, float(a), float(up)))
            if b != 0:
                active.append((j, b))
        cols = {}
        for j, b in active:
            for c, w in L.down.get(j, {}).items():
                cols.setdefault(c, []).append(w * b)
        for c, terms in cols.items():
            out[c] = self.lin(terms, '%s down %d' % (where, c))
        return out, active

    # ---------------------------------------------------------------------------------------- the marker
    def run(self, tokens=None, attn_out0=None):
        """residual at the marker after all added layers. attn_out0: the attention output of layer 0 at the marker
        ({column: Fraction}) when no attention function is given."""
        x = {c: v for c, v in enumerate(self.marker_row) if v != 0}
        trace = []
        for i, L in enumerate(self.layers):
            where = 'layer %d' % i
            if L.attn or (i == 0 and attn_out0 is not None and self.attention is None):
                ao = self.attention(i, tokens) if self.attention else (attn_out0 if i == 0 else None)
                if ao is None:
                    raise Fail('%s: attention rows but no attention model' % where)
                for c, v in ao.items():
                    x[c] = self.add(x.get(c, Fraction(0)), Fraction(v), where + ' attention add %d' % c)
            out, active = self.mlp(L, x, where)
            for c, v in out.items():
                x[c] = self.add(x.get(c, Fraction(0)), v, where + ' mlp add %d' % c)
            x = {c: v for c, v in x.items() if v != 0}
            trace.append(len(active))
        return x, trace


def held(x, u, eZ, d, Y=Fraction(2) ** 39):
    """the certified form of the answer u at the marker; returns (ok, details)"""
    bad_on, worst_off = 0, Fraction(0)
    X = 63 * TWO ** eZ + TWO ** 20
    for c in range(d):
        v = x.get(c, Fraction(0))
        if abs(v) > X:
            return False, 'entry %d above 63 2^eZ + 2^20' % c
        if u[c] != 0:
            if v != u[c] * TWO ** eZ:
                bad_on += 1
        else:
            worst_off = max(worst_off, abs(v))
    if bad_on:
        return False, '%d entries differ from u_c 2^eZ' % bad_on
    if worst_off > Y:
        return False, 'an entry off the support of u has size %s > Y' % float(worst_off)
    return True, 'largest entry off the support %s' % float(worst_off)

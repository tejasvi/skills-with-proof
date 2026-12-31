"""The exact simulator for linking files: the frozen fast simulator (simulator/sim_fast.py, imported unchanged) with one
added rule for units that are off. A unit of a program that is not called has a gate whose exact sum is far below -128 but
need not be a bf16 number (the name veto adds -128 K to an arbitrary rest), so its sum may round with a tie or lose bits.
The contract fixes enough for such a unit:
  * when the products meet lin_exact24's conditions, the stored gate is a nearest bf16 number to the exact sum; -128 is a bf16
    number and rounding to nearest is monotone, so an exact sum <= -128 gives a stored gate <= -128;
  * otherwise lin_ok's LinVal8 bound puts the sum the rounding starts from within 2^-8 of the sum of the products' sizes, so an
    exact sum + 2^-8 sum |p| <= -128 again gives a stored gate <= -128;
and SiLU of any finite gate <= -128 is exactly 0 (silu_neg), so the unit adds exactly 0 whatever its up value. Every other
step keeps the frozen simulator's rules (a unit that is on must have an exact gate, a whole multiple of 128 at least 128).
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), 'simulator'))
import sim_fast
from sim_fast import Fail, ONE, round_int, tz


class LinkSim(sim_fast.FastSim):

    def gate_value(self, prods, where):
        """(off, value): off when the stored gate is certainly <= -128 (see the module text), else the exact stored value"""
        nz = [p for p in prods if p]
        if not nz:
            return False, 0
        s = sum(nz)
        size = sum(abs(p) for p in nz)
        e = min(tz(p) for p in nz)
        exact24 = size <= (1 << (24 + e))
        if exact24 and s <= -128 * ONE * ONE:
            return True, None
        if 256 * s + size <= -128 * 256 * ONE * ONE:            # s + 2^-8 size <= -128 (sizes at scale 2^-2P)
            return True, None
        return False, self.lin(prods, where)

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
            off, g = self.gate_value(prods, '%s unit %d gate' % (where, j))
            if off or g <= -128 * ONE or g == 0:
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

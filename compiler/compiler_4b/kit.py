"""Shared kit of the compiler: the model constants read from the table certificate, exact bf16 numbers, added layers in
the block format (version 1), residual columns for codes at the marker, and codes.

Every number is exact: bf16 entries are 16-bit patterns, magnitudes are Fractions. The layer files written from these
objects are read unchanged by the block checker.
"""
import hashlib, json, os, re, struct
from fractions import Fraction

MATRICES = ('q', 'k', 'v', 'o', 'g', 'u', 'dn')


# ------------------------------------------------------------------------------------------------ exact bf16 numbers
def value(b):
    """exact value of a bf16 bit pattern (finite patterns only)"""
    b = int(b)
    assert 0 <= b < 65536, b
    s = -1 if b & 0x8000 else 1
    e = (b >> 7) & 0xFF
    f = b & 0x7F
    if e == 0xFF:
        raise ValueError('not a finite bf16 pattern: %d' % b)
    if e == 0:
        return s * Fraction(f, 2 ** 133)
    return s * Fraction(128 + f) * Fraction(2) ** (e - 134)


def bits(x):
    """bit pattern of an exact rational that is a bf16 number; refuses any other value (no rounding here)"""
    x = Fraction(x)
    if x == 0:
        return 0
    sign = 0x8000 if x < 0 else 0
    a = abs(x)
    # a = m * 2^E with 128 <= m < 256 for normal numbers
    E = a.numerator.bit_length() - a.denominator.bit_length() - 7
    while a / Fraction(2) ** E >= 256:
        E += 1
    while a / Fraction(2) ** E < 128:
        E -= 1
    e = E + 134
    if e >= 255:
        raise ValueError('above the bf16 range: %s' % x)
    if e <= 0:
        m = a * 2 ** 133
        if m.denominator != 1 or m >= 128:
            raise ValueError('not an exact bf16 number: %s' % x)
        return sign | int(m)
    m = a / Fraction(2) ** E
    if m.denominator != 1:
        raise ValueError('not an exact bf16 number: %s' % x)
    return sign | (e << 7) | (int(m) - 128)


def is_bf16(x):
    try:
        bits(x)
        return True
    except ValueError:
        return False


# ------------------------------------------------------------------------------------------------ the model
class Model:
    """Constants of the checkpoint and of its table certificate (P.lean and MANIFEST.txt of the certificate header).
    The shape (query heads H, key-value groups G, head width, MLP width F) and the names are those of Qwen3-0.6B unless the
    certificate directory, or the directory above it, holds shape.json, {"H": .., "G": .., "head_dim": .., "F": .., "name": ..,
    "model_id": .., "revision": .., "marker": ..} (any subset), which then sets them; d and the table constants always come
    from P.lean and MANIFEST.txt."""

    H, G, head_dim, F = 16, 8, 128, 3072
    qk_norm = True

    def __init__(self, cert_dir, name='Qwen3_06B', model_id='Qwen/Qwen3-0.6B',
                 revision='c1899de289a04d12100db370d81485cdf75e47ca', marker=151669):
        shape_path = os.path.join(cert_dir, 'shape.json')
        if not os.path.exists(shape_path):              # one folder above the certificate (its real folder, links resolved)
            shape_path = os.path.join(os.path.dirname(os.path.realpath(cert_dir)), 'shape.json')
        if os.path.exists(shape_path):
            shape = json.load(open(shape_path, encoding='utf-8'))
            for k in ('H', 'G', 'head_dim', 'F'):
                if k in shape:
                    setattr(self, k, int(shape[k]))
            name, model_id = shape.get('name', name), shape.get('model_id', model_id)
            revision, marker = shape.get('revision', revision), int(shape.get('marker', marker))
        self.name, self.model_id, self.revision, self.marker = name, model_id, revision, marker
        self.cert_dir = cert_dir
        P = open(os.path.join(cert_dir, 'P.lean'), encoding='utf-8').read()

        def nat(n):
            m = re.search(r'^def %s : Nat := (\d+)$' % n, P, re.M)
            assert m, n
            return int(m.group(1))

        def expr(e):
            e = e.strip()
            mm = re.match(r'0x([0-9a-f]+)(?:\s*\+\s*2 \^ (\d+) \* \((.*)\))?$', e, re.S)
            assert mm, e[:80]
            lo = int(mm.group(1), 16)
            return lo if mm.group(2) is None else lo + (expr(mm.group(3)) << int(mm.group(2)))

        self.d, self.Kn, self.Ks, self.V = nat('dd'), nat('Kn'), nat('Ks'), nat('V')
        vq = expr(re.search(r'^def vq : Nat := (.+)$', P, re.M).group(1))
        tq = expr(re.search(r'^def tq : Nat := (.+)$', P, re.M).group(1))
        man = {}
        for line in open(os.path.join(cert_dir, 'MANIFEST.txt'), encoding='utf-8').read().splitlines():
            if ' ' in line:
                k, v = line.split(' ', 1)
                man[k] = v
        self.manifest = man
        self.veto = [int(x) for x in man['veto_int'].split()]
        assert len(self.veto) == self.d
        assert hashlib.sha256(struct.pack('<%dq' % self.d, *self.veto)).hexdigest() == man['veto_int64_sha256']
        self.veto_sha256 = man['veto_int64_sha256']
        fld = lambda P_, c: (P_ >> (16 * c)) & 0xFFFF
        for c in range(self.d):
            f = fld(vq, c)
            assert (f % 32768 if f // 32768 == 0 else -(f % 32768)) == self.veto[c], c
        # thr_c: the smallest |entry| of column c over all ordinary tokens (as certified), exact
        self.thr = [value(fld(tq, c)) for c in range(self.d)]
        self.Kv = Fraction(self.Kn, 2 ** self.Ks)
        self.grp = [h * self.G // self.H for h in range(self.H)]

    def block_header(self):
        return {'model': self.model_id, 'commit': self.revision, 'd': self.d, 'H': self.H, 'G': self.G,
                'head_dim': self.head_dim, 'F': self.F, 'qk_norm': self.qk_norm, 'grp': list(self.grp),
                'veto_sha256': self.veto_sha256, 'n1': 'ones', 'n2': 'ones'}


# ------------------------------------------------------------------------------------------------ an added layer
class Layer:
    """One added decoder layer: rows of q, k, v, o, g, u, dn in the block format (row i: veto exponent or None, and the
    entries {column: bits}). Heads and MLP units are handed out here so that several templates can share one layer."""

    def __init__(self, model, index):
        self.m, self.index = model, index
        self.rows = {nm: {} for nm in MATRICES}
        self.owner_of_row = {}
        self.heads, self.units = {}, {}
        self.beta = None
        self.qn, self.kn = None, None
        self.notes = []

    def shape(self, nm):
        m = self.m
        return {'q': (m.H * m.head_dim, m.d), 'k': (m.G * m.head_dim, m.d), 'v': (m.G * m.head_dim, m.d),
                'o': (m.d, m.H * m.head_dim), 'g': (m.F, m.d), 'u': (m.F, m.d), 'dn': (m.d, m.F)}[nm]

    def take_heads(self, n, owner, heads=None):
        """n query heads (or the given ones). Heads 2j and 2j+1 share key-value group j: whoever takes one head of a group
        owns its k and v rows too, so heads are best taken in pairs."""
        free = [h for h in range(self.m.H) if h not in self.heads]
        want = list(heads) if heads is not None else free[:n]
        if len(want) != n or any(h in self.heads for h in want):
            raise LayerFull('layer %d: %d heads asked by %s, free %s' % (self.index, n, owner, free))
        for h in want:
            self.heads[h] = owner
        return want

    def take_units(self, n, owner):
        free = [u for u in range(self.m.F) if u not in self.units]
        if len(free) < n:
            raise LayerFull('layer %d: %d MLP units asked by %s, %d free' % (self.index, n, owner, len(free)))
        got = free[:n]
        for u in got:
            self.units[u] = owner
        return got

    def free_units(self):
        return self.m.F - len(self.units)

    def set_row(self, nm, i, entries, veto_exp=None, owner=None):
        """write row i of matrix nm once: entries = {column: bits} (bits 0 are dropped; -0 = 32768 is kept)"""
        n_rows, n_cols = self.shape(nm)
        if not 0 <= i < n_rows:
            raise ValueError('%s row %d out of range' % (nm, i))
        if i in self.rows[nm]:
            raise ValueError('layer %d: %s row %d written twice (%s, %s)' % (self.index, nm, i, self.owner_of_row.get((nm, i)), owner))
        ent = {}
        for c, b in entries.items():
            c, b = int(c), int(b)
            if not 0 <= c < n_cols:
                raise ValueError('%s row %d column %d out of range' % (nm, i, c))
            if not 0 <= b < 65536:
                raise ValueError('%s row %d column %d bits %d' % (nm, i, c, b))
            if b != 0:
                ent[c] = b
        if veto_exp is not None:
            veto_exp = int(veto_exp)
            bad = [c for c in ent if c < self.m.d and self.m.veto[c] != 0]
            if bad:
                raise ValueError('%s row %d: entries on veto columns %s next to a veto part' % (nm, i, bad[:5]))
        self.rows[nm][i] = [veto_exp, ent]
        self.owner_of_row[(nm, i)] = owner

    def add_to_row(self, nm, i, entries, owner=None):
        """merge entries into row i on columns that are still empty (for down rows filled from several units)"""
        if i not in self.rows[nm]:
            return self.set_row(nm, i, entries, owner=owner)
        vexp, ent = self.rows[nm][i]
        for c, b in entries.items():
            c, b = int(c), int(b)
            if c in ent:
                raise ValueError('layer %d: %s row %d column %d written twice' % (self.index, nm, i, c))
            if b != 0:
                ent[c] = b

    def need_beta(self, beta):
        beta = Fraction(beta)
        self.beta = beta if self.beta is None else max(self.beta, beta)

    def set_qk_norm(self, qn=None, kn=None):
        if qn is not None:
            if self.qn is not None and list(qn) != self.qn:
                raise ValueError('layer %d: two different qn' % self.index)
            self.qn = [int(b) for b in qn]
        if kn is not None:
            if self.kn is not None and list(kn) != self.kn:
                raise ValueError('layer %d: two different kn' % self.index)
            self.kn = [int(b) for b in kn]

    def gates(self):
        """units with a nonzero gate row"""
        return sum(1 for i, (k, ent) in self.rows['g'].items() if k is not None or ent)

    def to_block(self, designed_rows=None):
        beta = self.beta if self.beta is not None else Fraction(1)
        J = self.m.block_header()
        J['layer'] = self.index
        J['beta'] = [beta.numerator, beta.denominator]
        J['qn'] = list(self.qn or [])
        J['kn'] = list(self.kn or [])
        J['matrices'] = {nm: [{'i': i, 'veto_exp': self.rows[nm][i][0],
                               'rest': [[c, b] for c, b in sorted(self.rows[nm][i][1].items())]}
                              for i in sorted(self.rows[nm])] for nm in MATRICES}
        if designed_rows is not None:
            J['designed_rows'] = {str(t): list(r) for t, r in designed_rows.items()}
        return J


class LayerFull(Exception):
    pass


# ------------------------------------------------------------------------------------------------ codes at the marker
class Code:
    """A value held at the marker in residual columns.
    kind "onehot": one column per value; the column of the present value holds exactly 2^exp, every other exactly 0.
    kind "int": one column holding value * 2^exp exactly."""

    def __init__(self, columns, kind, values, exp, written_in, owner=None):
        assert kind in ('onehot', 'int')
        if kind == 'onehot':
            assert len(columns) == len(values)
        else:
            assert len(columns) == 1
        self.columns, self.kind, self.values, self.exp = list(columns), kind, list(values), int(exp)
        self.written_in, self.erased_in, self.owner = written_in, None, owner

    def __repr__(self):
        return 'Code(%s, %d columns, %d values, 2^%d, written in layer %s, erased in %s)' % (
            self.kind, len(self.columns), len(self.values), self.exp, self.written_in, self.erased_in)


class Registers:
    """Residual columns that may carry codes at the marker: v_c = 0, not the anchor, 0 in the marker row, thr_c >= floor."""

    def __init__(self, model, marker_row_bits, anchor, thr_floor=Fraction(0)):
        self.m = model
        self.candidates = [c for c in range(model.d)
                           if model.veto[c] == 0 and c != anchor and marker_row_bits[c] in (0, 32768)
                           and model.thr[c] >= thr_floor]
        self.busy = {}        # column -> (owner, free after this layer index or None)

    def take(self, n, owner, from_layer):
        free = [c for c in self.candidates
                if c not in self.busy or (self.busy[c][1] is not None and self.busy[c][1] < from_layer)]
        if len(free) < n:
            raise LayerFull('%d register columns asked by %s from layer %d, %d free' % (n, owner, from_layer, len(free)))
        got = free[:n]
        for c in got:
            self.busy[c] = (owner, None)
        return got

    def give_back(self, columns, after_layer):
        for c in columns:
            owner, _ = self.busy[c]
            self.busy[c] = (owner, after_layer)


# ------------------------------------------------------------------------------------------------ the stack
class Stack:
    """The added layers of one program, the marker row, and the register columns."""

    def __init__(self, model):
        self.m = model
        self.layers = []
        self.marker_row = None          # list of d bit patterns
        self.anchor = None
        self.regs = None

    def set_marker_row(self, row_bits, anchor, thr_floor=Fraction(0)):
        assert len(row_bits) == self.m.d
        self.marker_row = [int(b) for b in row_bits]
        self.anchor = anchor
        self.regs = Registers(self.m, self.marker_row, anchor, thr_floor)

    def layer(self, index):
        """layer number index, created (with all layers before it) when first asked for"""
        while len(self.layers) <= index:
            self.layers.append(Layer(self.m, len(self.layers)))
        return self.layers[index]

    def blocks(self):
        out = []
        for L in self.layers:
            out.append(L.to_block({self.m.marker: self.marker_row} if L.index == 0 else None))
        return out


def write_json(obj, path):
    with open(path, 'w', encoding='utf-8') as f:
        json.dump(obj, f, separators=(',', ':'))
        f.write('\n')

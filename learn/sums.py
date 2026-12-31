"""A table over a few sums for a plain function of an input of fixed length.

The recorder (watch.py) gives the numbers that the function works with.  A number that is a sum of one contribution of every character is a candidate;
so are the numbers that stand in the input, its single characters and the differences and sums of two characters.  A small set of candidates that decides the answer
is chosen on many inputs; numbers with many values are split into two parts (100 a + b); then the compiler's own rule must accept the table.
"""
import itertools
import math
import random
import time
from fractions import Fraction

import joins
import numpy as np

WIDTH = 256                                                   # most values of one sum, and of two classes together (the compiler's limits)
TUPLES = 2_000_000                                            # most combinations of sums that can occur, with the count of wrong characters (the compiler's limit)
MOST_SUMS = 6                                                 # with the count of wrong characters 6 joinings, at most 8 added layers
CARRY = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789:-()#"


class NoSums(Exception):
    pass


class Number:
    """const + scale * sum over the places of part[place][character]; the parts are whole numbers with greatest common divisor 1, 0 for every first character."""
    def __init__(self, part, const, scale):
        self.part, self.const, self.scale = part, const, scale
        self.low, self.high = sum(int(p.min()) for p in part), sum(int(p.max()) for p in part)
        self.key = tuple(tuple(int(v) for v in p) for p in part)

    def column(self, X):
        return sum(p[X[:, i]] for i, p in enumerate(self.part))


def as_number(parts, const):
    """parts: contributions as floats, 0 for the first character of every place.  A Number, or None."""
    flat = np.concatenate(parts)
    top = np.abs(flat).max()
    if top < 1e-9 or top > 1e12:
        return None
    for d in range(1, 1001):
        r = np.round(flat * d)
        if np.abs(flat * d - r).max() < 1e-6 * max(1.0, d):
            break
    else:
        return None
    g = int(np.gcd.reduce(r.astype(np.int64)))
    ints = [np.round(p * d).astype(np.int64) // g for p in parts]
    first = next(int(v) for v in np.concatenate(ints) if v)
    if first < 0:
        ints, g = [-p for p in ints], -g
    return Number(ints, Fraction(const).limit_denominator(1000), Fraction(g, d))


class Feature:
    """A number seen through a table: value of the sum -> class."""
    def __init__(self, number, table, name):
        self.number, self.table, self.name = number, table, name              # table[value - number.low] = class
        self.classes = int(table.max()) + 1

    def column(self, X):
        return self.table[self.number.column(X) - self.number.low]


def classes_of(values):
    index = {}
    return np.array([index.setdefault(v, len(index)) for v in values], dtype=np.int64)


class Sums:
    def __init__(self, f, watched, space, some, seconds=100):
        """f: answer or None.  watched: watch.Watched.  some: inputs that can occur."""
        self.f, self.watched, self.space, self.rng = f, watched, space, random.Random(7)
        self.end = time.time() + seconds
        self.n = space.lengths[0]
        self.chars = [sorted(space.all[self.n - i]) for i in range(self.n)]
        self.free = [i for i in range(self.n) if len(self.chars[i]) > 1]
        self.at = [{c: k for k, c in enumerate(cs)} for cs in self.chars]
        self.pool, self.answers = [], []
        self.labels = {}
        self.whole = space.size() <= 25_000 and len(space.places) == 1               # few inputs can occur: all of them are looked at
        if self.whole:
            self.add(["".join(x) for x in itertools.product(*self.chars)])
        else:
            self.add([x for x in some if space.has(x)][:6000])
            self.add([space.draw(self.rng) for _ in range(9000)])

    # ---- inputs
    def add(self, xs):
        known = set(self.pool)
        for x in xs:
            if x not in known:
                known.add(x)
                a = self.f(x)
                if a is not None:
                    self.pool.append(x)
                    self.answers.append(self.labels.setdefault(a, len(self.labels)))
        self.X = np.array([[self.at[i][c] for i, c in enumerate(x)] for x in self.pool], dtype=np.int64)
        self.y = np.array(self.answers, dtype=np.int64)

    def alike(self, n=1200):
        """At every place the characters that the function itself never tells apart, on inputs of the pool: each gets the first of its group (self.same)."""
        some = [self.pool[i] for i in self.rng.sample(range(len(self.pool)), min(n, len(self.pool)))]
        self.same = []
        for i, cs in enumerate(self.chars):
            groups, back = [], list(range(len(cs)))
            if len(cs) > 1:
                rows = [[self.f(x[:i] + c + x[i + 1:]) for x in some] for c in cs]
                for k, row in enumerate(rows):
                    for first, have in groups:
                        if not any(u is not None and v is not None and u != v for u, v in zip(have, row)):
                            have[:] = [u if u is not None else v for u, v in zip(have, row)]
                            back[k] = first
                            break
                    else:
                        groups.append((k, row))
            self.same.append(np.array(back))
        self.Xs = np.stack([self.same[i][self.X[:, i]] for i in range(self.n)], 1)

    def near(self, x, k=1):
        """x with some characters changed a little."""
        x = list(x)
        for i in self.rng.sample(self.free, min(k, len(self.free))):
            j = self.at[i][x[i]] + self.rng.choice((-1, 1))
            if 0 <= j < len(self.chars[i]):
                x[i] = self.chars[i][j]
        return "".join(x)

    def edges(self, n=4000):
        """Inputs next to a change of the answer."""
        out = []
        for x in self.rng.sample(self.pool, min(len(self.pool), n)):
            a = self.f(x)
            for _ in range(4):
                y = self.near(x, self.rng.choice((1, 1, 2)))
                if self.space.has(y):
                    b = self.f(y)
                    if b is not None and b != a:
                        out += [x, y]
                        x, a = y, b
        return out

    def aim(self, number, target, n):
        """Inputs whose sum is close to a value."""
        out = []
        for _ in range(n):
            x = [self.rng.randrange(len(c)) for c in self.chars]
            s = sum(int(number.part[i][x[i]]) for i in range(self.n))
            order = self.free[:]
            self.rng.shuffle(order)
            for i in order + order:
                rest = s - int(number.part[i][x[i]])
                best = np.abs(number.part[i] + rest - target)
                few = np.flatnonzero(best == best.min())
                x[i] = int(self.rng.choice(few.tolist()))
                s = rest + int(number.part[i][x[i]])
                if s == target:
                    break
            y = "".join(self.chars[i][k] for i, k in enumerate(x))
            if self.space.has(y):
                out.append(y)
        return out

    # ---- candidates
    def fit(self, columns, xs):
        """Numbers among the recorded columns that are sums over the characters.  columns: {key: {row: value}}."""
        sizes = [len(c) for c in self.chars]
        offs = np.cumsum([0] + [s - 1 for s in sizes])
        B = np.ones((len(xs), offs[-1] + 1))
        X = np.array([[self.at[i][c] for i, c in enumerate(x)] for x in xs])
        B[:, :-1] = 0
        for i in self.free:
            rows = np.flatnonzero(X[:, i])
            B[rows, offs[i] + X[rows, i] - 1] = 1
        full, found = {}, {}
        for key, col in columns.items():
            if len(col) == len(xs):
                full[key] = np.array([col[r] for r in range(len(xs))], dtype=float)
            elif len(col) >= 60:
                rows = np.array(sorted(col))
                v = np.array([col[r] for r in rows], dtype=float)
                w, _, rank, _ = np.linalg.lstsq(B[rows], v, rcond=None)
                if np.abs(B[rows] @ w - v).max() < min(1e-6 * (1 + np.abs(v).max()), 0.01):
                    found[key] = w
        if full:
            keys = list(full)
            V = np.stack([full[k] for k in keys], 1)
            W, *_ = np.linalg.lstsq(B, V, rcond=None)
            bad = np.abs(B @ W - V).max(0) > np.minimum(1e-6 * (1 + np.abs(V).max(0)), 0.01)
            for j, k in enumerate(keys):
                if not bad[j]:
                    found[k] = W[:, j]
        out = {}
        for k, w in found.items():
            parts = [np.concatenate([[0.0], w[offs[i]:offs[i + 1]]]) for i in range(self.n)]
            z = as_number(parts, float(w[-1]))
            if z is not None:
                out[k] = z
        return out

    def candidates(self):
        """Three lists of features, each longer than the one before: what the program itself compares and divides; the numbers of the input cut at the
        program's constants; differences of the program's numbers and sums of two constants."""
        xs = [x for x in self.rng.sample(self.pool, min(1200, len(self.pool)))]
        records = [self.watched.record(x) for x in xs] if self.watched.watched else []
        keep = [i for i, r in enumerate(records) if r is not None]
        xs, records = [xs[i] for i in keep], [records[i] for i in keep]
        columns = {}
        for row, r in enumerate(records):
            for k, v in r.items():
                columns.setdefault(k, {})[row] = v
        columns = {k: c for k, c in columns.items() if len({v for v in itertools.islice(c.values(), 400)}) > 1}
        numbers = self.fit(columns, xs) if xs else {}
        out, seen = [], set()

        def feature(number, classify, name):
            """classify: from the values as whole numbers V / D to classes."""
            d = int(np.lcm(number.const.denominator, number.scale.denominator))
            v = int(number.const * d) + int(number.scale * d) * np.arange(number.low, number.high + 1, dtype=np.int64)
            t = np.asarray(classify(v, d)).astype(np.int64)
            t -= t.min()
            if t.max() > 4 * len(t) + 1000:
                _, t = np.unique(t, return_inverse=True)
            else:
                t = (np.cumsum(np.bincount(t) > 0) - 1)[t]
            top = int(t.max())
            if top > 0:
                key = number.key, hash(t.tobytes())
                if key not in seen:
                    seen.add(key)
                    seen.add((number.key, hash((top - t).tobytes())))
                    out.append(Feature(number, t, name))
        size = lambda z: z.high - z.low + 1
        signs = {"Lt": lambda v, d: v < 0, "LtE": lambda v, d: v <= 0, "Gt": lambda v, d: v > 0, "GtE": lambda v, d: v >= 0, "Eq": lambda v, d: v == 0, "NotEq": lambda v, d: v != 0}
        sign = lambda v, d: np.sign(v)

        def cuts(cs):
            """Between which of the constants a value lies, and whether it is one of them."""
            def classify(v, d):
                t = np.zeros(len(v), dtype=np.int64)
                for c in cs:
                    t += (v * c.denominator >= c.numerator * d).astype(np.int64) + (v * c.denominator > c.numerator * d)
                return t
            return classify
        free = sorted(self.watched.constants, key=lambda c: (abs(c), c))[:40]
        # 1. what the program compares, divides and takes remainders of
        plain = {}
        for k, z in numbers.items():
            if k[1] == "mod" and z.const.denominator == 1 and z.scale.denominator == 1 and k[2] <= 128:
                r = self.remainder(z, k[2])
                if r is not None:
                    feature(r, lambda v, d: v % k[2], "remainder by %d" % k[2])
            if size(z) > 400_000:
                continue
            if k[1] == "compare":
                feature(z, signs[k[3]], "compared, %s" % k[3])
                feature(z, sign, "compared, three ways")
            elif k[1] == "floor":
                m = Fraction(str(k[2]))
                feature(z, lambda v, d: v * m.denominator // (m.numerator * d), "divided by %s" % k[2])
            elif k[1] == "over" and (k[0], "under", k[2]) in numbers:
                other = numbers[k[0], "under", k[2]]
                for c in free:
                    if c > 0:
                        parts = [np.array([float(a * z.scale - c * b * other.scale) for a, b in zip(p.tolist(), q.tolist())]) for p, q in zip(z.part, other.part)]
                        u = as_number(parts, float(z.const - c * other.const))
                        if u is not None and size(u) <= 400_000:
                            feature(u, signs["Lt"], "quotient below %s" % c)
                            feature(u, signs["LtE"], "quotient at most %s" % c)
            plain.setdefault(z.key, z)
        for z in list(plain.values()):
            if size(z) <= 64:
                feature(z, lambda v, d: v, "value of one of its numbers")
        for i in self.free:
            z = self.of({i: np.array([int(c) for c in self.chars[i]] if all(c.isdigit() for c in self.chars[i]) else range(len(self.chars[i])), dtype=float)})
            if z is not None:
                feature(z, lambda v, d: v, "character %d" % (i + 1))
        first = len(out)
        # 2. numbers read off the form of the input, and all of the program's numbers, cut at the program's constants
        for z in self.shapes():
            if z is not None:
                plain.setdefault(z.key, z)
        marks = sorted({abs(c) for c in free} | {-abs(c) for c in free} | {Fraction(0)})
        for z in plain.values():
            if size(z) <= 400_000:
                if size(z) <= 400:
                    feature(z, lambda v, d: v, "value")
                feature(z, sign, "sign")
                feature(z, cuts(marks), "cut at the constants")
        second = len(out)
        # 3. differences of two numbers of the program; sums and differences of two constants
        own = list({(z.key, z.const): z for k, z in numbers.items() if size(z) <= 400_000}.values())
        for a, b in itertools.combinations(sorted(own, key=size, reverse=True)[:14], 2):
            for s in (1, -1):
                parts = [np.array([float(u * a.scale - s * v * b.scale) for u, v in zip(p.tolist(), q.tolist())]) for p, q in zip(a.part, b.part)]
                d = as_number(parts, float(a.const - s * b.const))
                if d is not None and size(d) <= 400_000:
                    feature(d, sign, "sign of a difference of two numbers")
        few = [c for c in free if c][:7]
        if len(few) == len([c for c in free if c]):
            twice = sorted({c + s * d for c in few for d in few for s in (1, -1)} - set(marks))
            for z in plain.values():
                if 60 < size(z) <= 400_000:
                    feature(z, cuts(sorted(set(marks) | set(twice))), "cut at sums of two constants")
        return [out[:first], out[:second], out]

    @staticmethod
    def remainder(z, m):
        """The same number modulo m, with small contributions: at every place the largest gap between the remainders is left out."""
        parts, const = [], int(z.const) if z.const.denominator == 1 else None
        if const is None:
            return None
        for p in z.part:
            r = np.array([int(v) * int(z.scale) % m for v in p.tolist()], dtype=np.int64)
            u = sorted(set(r.tolist()))
            if len(u) > 1:
                gaps = [(b - a, b) for a, b in zip(u, u[1:])] + [(u[0] + m - u[-1], u[0])]
                begin = max(gaps)[1]
                r = np.array([(v - begin) % m + begin - m for v in r.tolist()], dtype=np.int64) if begin else r
            const += int(r[0])
            parts.append(r - r[0])
        return Number(parts, Fraction(const), Fraction(1)) if any(p.any() for p in parts) else None

    def shapes(self):
        """Numbers that can be read off the form of the input: single characters, whole numbers, differences and sums of two of them."""
        one = {}
        for i in self.free:
            cs = self.chars[i]
            v = np.array([int(c) for c in cs] if all(c.isdigit() for c in cs) else range(len(cs)), dtype=float)
            one[i] = v
            yield self.of({i: v})
        runs = []
        for digit, group in itertools.groupby(range(self.n), key=lambda i: all(c.isdigit() for c in self.chars[i])):
            g = list(group)
            if digit and any(i in self.free for i in g):
                runs.append(g)
        whole = [{i: one[i] * 10 ** (len(g) - 1 - j) for j, i in enumerate(g) if i in one} for g in runs]
        for a in whole:
            yield self.of(a)
        for a, b in itertools.combinations(whole, 2):
            for s in (1, -1):
                yield self.of({**a, **{i: s * v for i, v in b.items()}})
        same = [i for i in self.free]
        if len(same) <= 8:
            for i, j in itertools.combinations(same, 2):
                if self.chars[i] == self.chars[j] or all(c.isdigit() for c in self.chars[i] + self.chars[j]):
                    yield self.of({i: one[i], j: -one[j]})
                    yield self.of({i: one[i], j: one[j]})
        for g in runs:
            for i, j in zip(g, g[1:]):
                if i in one and j in one and len(g) > 2:
                    yield self.of({i: 10 * one[i], j: one[j]})
        digits = [i for g in runs for i in g if i in one]
        if digits:
            yield self.of({i: one[i] for i in digits})

    def of(self, parts):
        full = [parts[i] - parts[i][0] if i in parts else np.zeros(len(self.chars[i])) for i in range(self.n)]
        return as_number(full, float(sum(v[0] for v in parts.values())))

    # ---- choice
    def choose(self, features, power, finest=10 ** 9):
        """A small set of features that decides the answer on all inputs of the pool (positions in the list, cost), or None.  finest: most classes of one feature."""
        allowed = [j for j, f in enumerate(features) if f.classes <= finest]
        if not allowed:
            return None
        n = len(self.y)
        part = np.sort(np.random.default_rng(3).permutation(n)[:2500])
        while True:
            chosen = self.greedy(features, allowed, power, part)
            if chosen is None:
                return None
            g = self.groups([features[j].column(self.X) for j in chosen])
            bad = self.mixed(g, self.y)
            if not len(bad) or len(part) == n:
                break
            part = np.unique(np.concatenate([part, bad[:3000]]))
        if len(bad):
            return None
        cols = {j: features[j].column(self.X) for j in chosen}
        cost = {j: math.log2(1 + len(np.unique(cols[j]))) for j in chosen}
        for j in sorted(chosen, key=lambda j: -cost[j]):                        # what is not needed goes
            rest = [k for k in chosen if k != j]
            if not len(self.mixed(self.groups([cols[k] for k in rest]), self.y)):
                chosen = rest
        return chosen, sum(cost[j] for j in chosen)

    def mixed(self, g, y):
        """The inputs whose group has more than one answer."""
        order = np.lexsort((y, g))
        g2, y2 = g[order], y[order]
        first = np.concatenate([[True], g2[1:] != g2[:-1]])
        number = np.cumsum(first) - 1
        low, high = y2[np.flatnonzero(first)], np.maximum.reduceat(y2, np.flatnonzero(first))
        return order[(low != high)[number]]

    def greedy(self, features, allowed, power, part):
        X, y, k = self.X[part], self.y[part], len(self.labels)

        def impure(g):
            u, c = np.unique(g * k + y, return_counts=True)
            h = u // k
            starts = np.flatnonzero(np.concatenate([[True], h[1:] != h[:-1]]))
            return len(y) - int(np.maximum.reduceat(c, starts).sum())
        cols, cost = {}, {}
        for j in allowed:
            c = features[j].column(X)
            _, c = np.unique(c, return_inverse=True)
            if c.max() > 0:
                cols[j], cost[j] = c.ravel(), math.log2(2 + int(c.max()))
        chosen, g = [], np.zeros(len(y), dtype=np.int64)
        left = impure(g)
        while left:
            best = None
            for j, c in cols.items():
                if j not in chosen:
                    r = impure(g * (int(c.max()) + 1) + c)
                    gain = (left - r) / cost[j] ** power
                    if r < left and (best is None or gain > best[0]):
                        best = gain, j, r
            if best is None:                                                    # no single one helps: the one that splits most
                j = max((j for j in cols if j not in chosen), key=lambda j: len(np.unique(g * (int(cols[j].max()) + 1) + cols[j])) / cost[j], default=None)
                if j is None or len(chosen) > 10:
                    return None
                best = 0, j, left
            chosen.append(best[1])
            c = cols[best[1]]
            _, g = np.unique(g * (int(c.max()) + 1) + c, return_inverse=True)
            g, left = g.ravel(), best[2]
            if len(chosen) > 20:
                return None
        return chosen

    def groups(self, columns):
        g = np.zeros(len(self.y), dtype=np.int64)
        for c in columns:
            _, g = np.unique(g * (int(c.max()) + 1) + c, return_inverse=True)
            g = g.ravel()
        return g

    @staticmethod
    def join(g, c):
        _, r = np.unique(g * (int(c.max()) + 1) + c, return_inverse=True)
        return r

    # ---- from the chosen numbers to a table
    def reduce(self, chosen):
        """[(number, classes over its values)]: one entry for every number; classes that no input tells apart are put together."""
        by = {}
        for f in chosen:
            by.setdefault(f.number.key, []).append(f)
        numbers = []
        for fs in by.values():
            t = np.zeros(len(fs[0].table), dtype=np.int64)
            for f in fs:
                _, t = np.unique(t * (int(f.table.max()) + 1) + f.table, return_inverse=True)
            numbers.append([fs[0].number, t.astype(np.int64)])
        cols = [t[z.column(self.Xs) - z.low] for z, t in numbers]
        for j, (z, t) in enumerate(numbers):
            k = int(t.max()) + 1
            rest = self.groups([c for i, c in enumerate(cols) if i != j]) if len(cols) > 1 else np.zeros(len(self.y), dtype=np.int64)
            table = {}
            for c, r, y in zip(cols[j].tolist(), rest.tolist(), self.y.tolist()):
                table.setdefault(c, {})[r] = y
            new, reps = {}, []
            for c in range(k):                                                  # greedy: a class joins the first one with which it never disagrees
                row = table.get(c)
                if row is None:
                    new[c] = None
                    continue
                for i, big in enumerate(reps):
                    if all(big.get(r, y) == y for r, y in row.items()):
                        big.update(row)
                        new[c] = i
                        break
                else:
                    new[c] = len(reps)
                    reps.append(dict(row))
            seen = [c for c in range(k) if new[c] is not None]
            if not seen:
                continue
            last = new[seen[0]]
            t2 = t.copy()
            for v in range(len(t)):                                             # values that were never seen take the class of their neighbour
                if new[int(t[v])] is not None:
                    last = new[int(t[v])]
                t2[v] = last
            numbers[j][1] = t2
            cols[j] = t2[z.column(self.Xs) - z.low]
        return [(z, t) for z, t in numbers if t.max() > 0]

    def merge(self, z, t):
        """Characters of one place that never make a difference for the classes get the same contribution."""
        part, wide = [p[same] for p, same in zip(z.part, self.same)], len(t)

        def add(sums, values):                                                  # sums: which values of a partial sum (from its smallest one) can occur
            out = np.zeros(wide, dtype=bool)
            for v in np.unique(values - values.min()).tolist():
                out[v:] |= sums[:wide - v]
            return out
        begin = np.zeros(wide, dtype=bool)
        begin[0] = True
        tail = [begin]
        for i in reversed(range(self.n)):
            tail.append(add(tail[-1], part[i]))
        tail = tail[::-1]                                                       # tail[i]: the places i ... n-1
        low = [int(p.min()) for p in part]
        front, shift = begin, sum(low) - z.low                                                 # shift: smallest sum of the places before i, after merging, against the old one
        for i in range(self.n):
            if len(np.unique(part[i])) > 1:
                both, small, large = None, front, tail[i + 1]
                if small.sum() > large.sum():
                    small, large = large, small
                rest = np.zeros(wide, dtype=bool)
                for v in np.flatnonzero(small).tolist():
                    rest[v:] |= large[:wide - v]
                rest = np.flatnonzero(rest) + shift                             # sums of all other places, above the smallest possible one
                rows = {}
                for k, v in enumerate(part[i].tolist()):
                    key = t[np.minimum(rest + v - low[i], wide - 1)].tobytes()
                    part[i][k] = rows.setdefault(key, v)
            front = add(front, part[i])
            shift += int(part[i].min()) - low[i]
        return part

    def pieces(self, part, t, low):
        """Ways to write a number with parts of at most WIDTH values: [(parts, decode)], decode: values of the parts -> value of the number."""
        busy = [i for i, p in enumerate(part) if len(np.unique(p)) > 1]
        if len(busy) == 1:                                                      # one character: its classes are numbered 0, 1, 2 ...
            i, rest = busy[0], sum(int(p[0]) for j, p in enumerate(part) if j != busy[0])
            values = np.unique(part[i])
            return [([[np.searchsorted(values, p) if j == i else np.zeros(len(p), dtype=np.int64) for j, p in enumerate(part)]], lambda s: int(values[s[0]]) + rest)]
        lo, hi = sum(int(p.min()) for p in part), sum(int(p.max()) for p in part)
        first = self.small(part, t, low)
        if hi - lo + 1 <= WIDTH:
            return first + [([part], lambda s: s[0])]
        if first:
            return first
        sizes = [len(np.unique(p)) for p in part]
        if math.prod(sizes) <= WIDTH:                                           # every combination of characters gets a number of its own
            values, weights, w = [np.unique(p).tolist() for p in part], [], math.prod(sizes)
            for vs in values:
                w //= len(vs)
                weights.append(w)
            table = {}
            for combo in itertools.product(*[range(len(v)) for v in values]):
                table[sum(k * w for k, w in zip(combo, weights))] = sum(vs[k] for vs, k in zip(values, combo))
            return [([[np.array([vs.index(v) * w for v in p.tolist()], dtype=np.int64) for p, vs, w in zip(part, values, weights)]], lambda s, table=table: table.get(s[0]))]
        best = [b for b in self.splits(part, t, low) if b[0] <= WIDTH]
        if best:
            return [([q, r], lambda s, m=m: m * s[0] + s[1]) for _, _, m, q, r in best[:3]]
        for m in sorted({abs(int(v)) for p in part for v in p if abs(int(v)) > 1} | {60, 100, 1000}, reverse=True):    # three parts
            q = [np.floor(p / m + 0.5).astype(np.int64) for p in part]
            r = [p - m * a for p, a in zip(part, q)]
            if sum(int(a.max() - a.min()) for a in q) + 1 > WIDTH or not any(a.any() for a in q):
                continue
            for m2 in (10, 12, 20, 30, 50, 60, 100, 5, 7):
                q2 = [np.floor(p / m2 + 0.5).astype(np.int64) for p in r]
                r2 = [p - m2 * a for p, a in zip(r, q2)]
                if m2 < m and max(sum(int(a.max() - a.min()) for a in u) + 1 for u in (q2, r2)) <= WIDTH:
                    return [([q, q2, r2], lambda s, m=m, m2=m2: m * s[0] + m2 * s[1] + s[2])]
        raise NoSums("a number with %d values cannot be split into small ones" % (hi - lo + 1))

    def small(self, part, t, low):
        """Smallest whole numbers for the characters whose sum still decides the class of the number: for a limit of two digits 0, 1, 2 for the first and
        0, 1 for the second digit.  [] if there is no such code with values up to 4 or too many to look through."""
        busy = [i for i, p in enumerate(part) if len(np.unique(p)) > 1]
        values = [np.unique(part[i]) for i in busy]
        if len(busy) > 4 or math.prod(len(v) for v in values) > 200:
            return []
        rest = sum(int(p[0]) for i, p in enumerate(part) if i not in busy)
        grid = np.array(list(itertools.product(*[range(len(v)) for v in values])))
        total = rest + sum(v[grid[:, j]] for j, v in enumerate(values))
        goal = t[total - low]
        for most in range(1, 5):
            ways = [[w for w in itertools.combinations_with_replacement(range(most + 1), len(v)) if w[0] == 0] for v in values]
            if math.prod(len(w) for w in ways) > 30_000:
                return []
            for code in sorted(itertools.product(*ways), key=lambda c: sum(w[-1] for w in c)):
                s = sum(np.array(w)[grid[:, j]] for j, w in enumerate(code))
                table = {}
                if all(table.setdefault(a, b) == b for a, b in zip(s.tolist(), goal.tolist())):
                    back = {}
                    for a, b in zip(s.tolist(), total.tolist()):
                        back.setdefault(a, b)
                    coded = [np.zeros(len(p), dtype=np.int64) for p in part]
                    for j, i in enumerate(busy):
                        coded[i] = np.array(code[j], dtype=np.int64)[np.searchsorted(values[j], part[i])]
                    return [([coded], lambda s: back.get(s[0]))]
        return []

    def splits(self, part, t, low):
        found = []
        for m in sorted({abs(int(v)) for p in part for v in p if abs(int(v)) > 1} | {200, 500, 1000} | set(range(2, 130))):
            for way in ("trunc", "round", "floor"):
                q = [np.trunc(p / m).astype(np.int64) if way == "trunc" else np.floor(p / m + (0.5 if way == "round" else 0)).astype(np.int64) for p in part]
                r = [p - m * a for p, a in zip(part, q)]
                wide = [sum(int(a.max() - a.min()) for a in u) + 1 for u in (q, r)]
                if max(wide) <= WIDTH:
                    found.append((wide[0] * wide[1], m, q, r))
        found.sort(key=lambda u: u[0])
        best = []
        for size, m, q, r in found[:24]:
            nq, nr, pairs = self.pair_classes(q, r, m, t, low)
            best.append((nq * nr, pairs, m, q, r))
        return sorted(best, key=lambda b: b[:3])

    def pair_classes(self, q, r, m, t, low):
        lq, lr = sum(int(a.min()) for a in q), sum(int(a.min()) for a in r)
        wq, wr = sum(int(a.max() - a.min()) for a in q) + 1, sum(int(a.max() - a.min()) for a in r) + 1
        code = np.array([0], dtype=np.int64)
        for a, b in zip(q, r):
            code = np.unique(np.add.outer(code, np.unique((a - a.min()) * wr + (b - b.min()))))
        M = np.full((wq, wr), -1, dtype=np.int64)
        u, v = code // wr, code % wr
        M[u, v] = t[m * (u + lq) + (v + lr) - low]
        return len(np.unique(M, axis=0)), len(np.unique(M.T, axis=0)), len(code)

    def tuples(self, sums):
        """All combinations of the sums that can occur, each with one input: (values, one row for each combination), and a function row -> input."""
        if not sums:
            raise NoSums("the numbers do not tell the answers apart")
        lows = [sum(int(p.min()) for p in part) for part in sums]
        wide = [sum(int(p.max() - p.min()) for p in part) + 1 for part in sums]
        if math.prod(wide) > 2 ** 62:
            raise NoSums("too many combinations of the sums")
        radix = [math.prod(wide[j + 1:]) for j in range(len(sums))]
        code, trail = np.array([0], dtype=np.int64), []
        for i in range(self.n):
            step = sum((part[i] - part[i].min()) * w for part, w in zip(sums, radix)).astype(np.int64)
            vals, first = np.unique(step, return_index=True)
            grid = np.add.outer(code, vals).ravel()
            new, where = np.unique(grid, return_index=True)
            if len(new) * (self.n + 2) > TUPLES:                                # the count of wrong characters takes 0 ... n + 1 with every combination (Table.text)
                raise NoSums("more than %d combinations of the sums can occur" % (TUPLES // (self.n + 2)))
            trail.append((where // len(vals), first[where % len(vals)]))
            code = new
        values = np.stack([code // w % n + l for w, n, l in zip(radix, wide, lows)], 1)

        def text(row):
            out = []
            for back, char in reversed(trail):
                out.append(int(char[row]))
                row = int(back[row])
            return "".join(self.chars[i][k] for i, k in enumerate(reversed(out)))
        return values, text

    def build(self, chosen, plan):
        """The table for a set of chosen features; plan: the compiler's own rule.  Returns ("table", Table) or ("inputs", [inputs on which the numbers do not decide the answer])."""
        numbers = self.reduce(chosen)
        options = []
        for z, t in numbers:
            options.append([(z, t, sums, back) for sums, back in self.pieces(self.merge(z, t), t, z.low)])
        first, why = None, None
        names = {v: k for k, v in self.labels.items()}
        for combo in itertools.islice(itertools.product(*options), 8):
            sums = [p for _, _, ps, _ in combo for p in ps]
            if len(sums) > MOST_SUMS:
                why = why or NoSums("the numbers need %d sums, at most %d can be stored" % (len(sums), MOST_SUMS))
                continue
            try:
                values, text = self.tuples(sums)
            except NoSums as e:
                why = why or e
                continue
            cls, j = [], 0                                                     # the classes of every number on every combination
            for z, t, ps, back in combo:
                cols = [values[:, j + k].tolist() for k in range(len(ps))]
                j += len(ps)
                memo, out = {}, []
                for s in zip(*cols):
                    if s not in memo:
                        memo[s] = int(t[back(s) - z.low])
                    out.append(memo[s])
                cls.append(np.array(out, dtype=np.int64))
            g = np.zeros(len(values), dtype=np.int64)
            for c in cls:
                _, g = np.unique(g * (int(c.max()) + 1) + c, return_inverse=True)
            order = np.argsort(g, kind="stable")
            starts = np.flatnonzero(np.concatenate([[True], g[order][1:] != g[order][:-1]])).tolist() + [len(g)]
            answers, clash = np.full(len(starts) - 1, -1, dtype=np.int64), []
            known, inputs = {}, list(zip(*[t[z.column(self.Xs) - z.low].tolist() for z, t, _, _ in combo]))
            for u, v, x in zip(inputs, self.y.tolist(), self.pool):
                known.setdefault(u, (v, x))
            for a, b, e in zip(range(len(starts)), starts, starts[1:]):
                rows = order[b:e]
                some = rows if len(rows) <= 8 else rows[np.linspace(0, len(rows) - 1, 8).astype(int)]
                u = known.get(tuple(int(c[rows[0]]) for c in cls))
                got = {names[u[0]]: u[1]} if u else {}
                for row in some.tolist():
                    x = text(row)
                    if self.space.has(x):
                        v = self.f(x)
                        if v is not None:
                            got.setdefault(v, x)
                if len(got) > 1:
                    clash += list(got.values())
                elif got:
                    answers[a] = self.labels.setdefault(next(iter(got)), len(self.labels))
            if clash:
                return "inputs", clash
            names = {v: k for k, v in self.labels.items()}
            usual = int(np.bincount(self.y).argmax())
            y = np.where(answers[g] < 0, usual, answers[g])
            blocks, j = [], 0
            for _, _, ps, _ in combo:
                blocks.append(list(range(j, j + len(ps))))
                j += len(ps)
            tried, until = [], time.time() + 5                                  # not more than 5 seconds for the order of one set of sums
            for perm in itertools.islice(itertools.permutations(range(len(blocks))), 120):
                for turn in (False, True):
                    o = [k for b in perm for k in (blocks[b][::-1] if turn else blocks[b])]
                    if o in tried:
                        continue
                    tried.append(o)
                    ok, reason = joins.strict(values, y, o)
                    if ok and ok["last"] * 2 <= WIDTH:
                        table = Table(self, [sums[k] for k in o], {tuple(v): names[a] for v, a in zip(values[:, o].tolist(), y.tolist())}, dict(ok, tuples=len(values)))
                        table.inputs = (text, len(values), [tuple(v) for v in values[:, o].tolist()])
                        ok = plan(table) if plan else True
                        if ok is True:
                            return "table", table
                        why = why or NoSums("the compiler's rule: %s" % ok)
                    why = why or NoSums("the sums cannot be joined: %s" % reason)
                    if time.time() > until:
                        break
                if time.time() > until:
                    break
        raise why or NoSums("no way to write the numbers")


class Table:
    """Contributions of every character to a few sums, and the answer for every combination of sums."""
    def __init__(self, maker, sums, lookup, facts):
        self.n, self.chars, self.lookup, self.facts = maker.n, maker.chars, lookup, facts
        self.at = [{c: tuple(int(p[i][k]) for p in sums) for k, c in enumerate(cs)} for i, cs in enumerate(self.chars)]
        self.m = len(sums)

    def result(self, x):
        if len(x) != self.n:
            return None
        s = [0] * self.m
        for i, c in enumerate(x):
            v = self.at[i].get(c)
            if v is None:
                return None
            for j in range(self.m):
                s[j] += v[j]
        return self.lookup.get(tuple(s))

    def text(self, carry=True):
        """The program for the compiler (form B).  The last sum counts the characters that do not belong; such a character may carry any
        contribution that a character of its place has, so that every combination of the other sums occurs with every count."""
        room = 1 if self.n < 15 else 0
        W, zero = self.n + room, (0,) * self.m
        alphabet, value = {}, {}
        if room:
            alphabet[1] = "".join(sorted(set("".join("".join(c) for c in self.chars))))
            value[1] = {c: zero + (1,) for c in alphabet[1]}
            value[1]["other"] = zero + (0,)
        for i, cs in enumerate(self.chars):
            p = i + 1 + room
            value[p] = {c: self.at[i][c] + (0,) for c in cs}
            kinds = sorted(set(self.at[i].values()))
            value[p]["other"] = kinds[0] + (1,)
            if carry:
                for c, v in zip([c for c in CARRY if c not in cs], kinds[1:]):
                    value[p][c] = v + (1,)
            alphabet[p] = "".join(c for c in value[p] if c != "other")
        return "W = %d\nALPHABET = %r\nOTHER = True\nV = %r\nT = %r\n\n\ndef value(i, ch):\n    return V[i][ch]\n\n\ndef lookup(sums):\n    return T.get(tuple(sums[:-1])) if sums[-1] == 0 else None\n" % (W, alphabet, value, self.lookup)


def find(f, watched, space, some, plan, seconds=60, say=lambda *a: None):
    """A Table for f, or NoSums."""
    begin = time.time()
    s = Sums(f, watched, space, some, seconds)
    if len(s.pool) < 50:
        raise NoSums("the function gives too few answers")
    if not s.whole:
        s.add(s.edges())
    tiers = s.candidates()
    say("candidates", [len(t) for t in tiers], "inputs", len(s.pool), "%.1f s" % (time.time() - begin))
    if not s.whole:
        for f0 in tiers[1][:60]:                                                # inputs on both sides of every comparison of the program
            cut = np.flatnonzero(np.diff(f0.table)) if f0.classes <= 3 else []
            for c in list(cut)[:2]:
                s.add(s.aim(f0.number, int(c) + f0.number.low + s.rng.choice((0, 1)), 12))
        say("aimed", len(s.pool), "%.1f s" % (time.time() - begin))
    why = None
    for level, features in enumerate(tiers):
        try:
            t = search(s, features, f, space, plan, begin, seconds, say)
            t.facts["level"] = level + 1
            return t
        except NoSums as e:
            say("level", level + 1, "refused at %.1f s:" % (time.time() - begin), str(e)[:200])
            why = why or e
        if time.time() - begin > seconds:
            break
    raise why


def search(s, features, f, space, plan, begin, seconds, say):
    why = None
    for turn in range(12):
        done = {}
        s.alike()
        for power, finest in ((1, 10 ** 9), (2, 10 ** 9), (1, 40), (1, 3), (0.5, 3)):
            r = s.choose(features, power, finest)
            if r:
                done.setdefault(tuple(sorted(r[0])), r[1])
        if not done:
            raise why or NoSums("no small set of sums decides the answer")
        again = False
        for chosen, cost in sorted(done.items(), key=lambda u: (len({features[j].number.key for j in u[0]}), u[1])):
            say("turn", turn, "chosen", [features[j].name for j in chosen], "cost %.1f" % cost, "%.1f s" % (time.time() - begin))
            try:
                what, got = s.build([features[j] for j in chosen], plan)
            except NoSums as e:
                why = why or e
                say("  no:", e)
                continue
            if what == "inputs":
                say("  not decided:", got[:4])
                s.add(got + [s.near(x) for x in got for _ in range(3) if s.space.has(x)])
                again = True
                break
            bad = [x for x in s.pool if got.result(x) != f(x)][:20]
            if not bad and not s.whole:
                text, n, keys = got.inputs                                      # one input for every combination of the sums that occurs
                for row in range(n):
                    x = text(row)
                    if space.has(x) and f(x) is not None and got.lookup.get(keys[row]) != f(x):
                        bad.append(x)
                        if len(bad) >= 200:
                            break
            if not bad and not s.whole:
                rng = random.Random(turn)
                for k in range(60_000):
                    x = space.draw(rng)
                    a = f(x)
                    if a is not None and got.result(x) != a:
                        bad.append(x)
                        if len(bad) >= 20:
                            break
                bad += [x for x in s.edges(3000) if got.result(x) != f(x)][:20]
            if not bad:
                return got
            say("  wrong on", bad[:4])
            s.add(bad + [s.near(x) for x in bad for _ in range(3)])
            again = True
            break
        if not again:
            raise why
        if time.time() - begin > seconds:
            raise why or NoSums("no table was found in the time")
    raise why or NoSums("no table was found")

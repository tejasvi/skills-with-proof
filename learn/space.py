"""Which inputs can occur: read off the inputs that the model's own example(r) draws.

An input's form is the row of its kinds of characters (digit, small letter, capital letter, sign).  An input can occur if its form was drawn and, at
every place, its character was drawn there in an input of this form.  wide 1: a place where at least two digits were drawn takes all ten, a place where at
least three small (capital) letters were drawn takes all 26.  wide 2: every place where a digit was drawn takes all ten.
"""
import re

SMALL, BIG, DIGITS = "abcdefghijklmnopqrstuvwxyz", "ABCDEFGHIJKLMNOPQRSTUVWXYZ", "0123456789"


def form(x):
    return re.sub("[a-z]", "a", re.sub("[A-Z]", "A", re.sub("[0-9]", "0", x)))


class Space:
    def __init__(self, draws, wide):
        self.places = {}                                                        # form -> [set of characters for every place]
        for x in draws:
            sets = self.places.setdefault(form(x), [set() for _ in x])
            for s, c in zip(sets, x):
                s.add(c)
        by = {}
        for f in self.places:
            by.setdefault(len(f), []).append(f)
        for n, fs in by.items():                                                # letters and digits mixed freely: one form for the length
            if len(fs) > 40:
                sets = [set().union(*[self.places[f][i] for f in fs]) for i in range(n)]
                for f in fs:
                    self.places[f] = sets
                self.loose = getattr(self, "loose", set()) | {n}
        self.loose = getattr(self, "loose", set())
        if wide:
            for sets in self.places.values():
                for s in sets:
                    if len(s & set(DIGITS)) >= (1 if wide == 2 else 2):
                        s.update(DIGITS)
                    for letters in (SMALL, BIG):
                        if len(s & set(letters)) >= 3:
                            s.update(letters)
        self.lengths = sorted(by)
        self.fixed = len(self.lengths) == 1
        hi = max(self.lengths)
        self.all = {r: sorted(set().union(*[sets[n - r] for f, sets in self.places.items() for n in [len(f)] if n >= r])) for r in range(1, hi + 1)}
        self.memo = {}

    def has(self, x):
        if len(x) in self.loose:
            sets = next(s for f, s in self.places.items() if len(f) == len(x))
        else:
            sets = self.places.get(form(x))
        return sets is not None and all(c in s for c, s in zip(x, sets))

    def after(self, p, r):
        """The characters that can follow the beginning p if the input has r more."""
        key = p, r
        if key not in self.memo:
            n, i, out = len(p) + r, len(p), set()
            for f, sets in self.places.items():
                if len(f) == n and all(c in s for c, s in zip(p, sets)):
                    out |= sets[i]
            self.memo[key] = sorted(out)
            if len(self.memo) > 200_000:
                self.memo.clear()
                return sorted(out)
        return self.memo[key]

    def size(self):
        n = 0
        for sets in {id(s): s for s in self.places.values()}.values():
            k = 1
            for s in sets:
                k *= len(s)
            n += k
        return n

    def draw(self, rng):
        f = rng.choice(self.order()) if len(self.places) > 1 else next(iter(self.places))
        return "".join(rng.choice(self.lists[f][i]) for i in range(len(f)))

    def order(self):
        if not hasattr(self, "forms"):
            self.forms = sorted(self.places)
        return self.forms

    @property
    def lists(self):
        if not hasattr(self, "_lists"):
            self._lists = {f: [sorted(s) for s in sets] for f, sets in self.places.items()}
        return self._lists

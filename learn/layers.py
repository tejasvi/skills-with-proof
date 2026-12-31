"""A machine with few states for a plain function of a short input: the input is read from left to right, for every place there is a table of its own.

The place is counted from the END of the input (r = characters that are still to come), so inputs of different lengths can share one machine: an
input of length L starts when r = L.  Two beginnings are one state if they behave the same with every ending of r characters that has been found to
matter.  Endings are found from the inputs on which the machine and the function differ, and from looking one and two characters ahead.  What the
function gives on a text that cannot occur does not matter; a beginning that no possible input has leads to "no answer".
"""
import random

MOST = 15                                                                       # states after any character, beside "no answer"


class TooMany(Exception):
    pass


class Layers:
    """f(x): answer or None (cannot occur, or the function gives nothing allowed).  space: see store.py.  strict: None is a behaviour of its own."""
    def __init__(self, f, space, some, strict=True, most=MOST):
        self.f, self.space, self.strict, self.most = f, space, strict, most
        self.lengths, self.hi = set(space.lengths), max(space.lengths)
        rng = random.Random(1)
        some = list(some)
        self.ends = {r: [] for r in range(self.hi + 1)}
        self.ends[0] = [""]
        for r in range(1, self.hi + 1):                                          # an input of r characters is an ending too: that of the empty beginning
            for whole in (False, True):
                pool = sorted({x[len(x) - r:] for x in some if (len(x) == r) == whole and len(x) >= r})
                rng.shuffle(pool)
                self.ends[r] += [e for e in pool[:10] if e not in self.ends[r]]
        self.memo = {}
        self.build()

    def row(self, p, r):
        return [self.f(p + e) if self.space.has(p + e) else None for e in self.ends[r]]

    def agree(self, a, b):
        if self.strict:
            return a == b
        return not any(u is not None and v is not None and u != v for u, v in zip(a, b))

    def build(self):
        """states[r]: list of [beginning, row, other beginnings]; move[r][state][character]: state after reading it, when r characters are still to come before it."""
        self.states, self.move, self.start = {r: [] for r in range(self.hi + 1)}, {}, {}
        for r in range(self.hi, -1, -1):
            if r in self.lengths and r > 0:                                      # an input of this length begins here
                self.start[r] = self.place("", r)
            if r == 0:
                break
            self.move[r] = []
            for p, _, more in self.states[r]:
                row = {}
                for q in [p] + more:                                            # a beginning that shares the state may have other characters after it
                    for c in self.space.after(q, r):
                        if c not in row:
                            row[c] = self.place(q + c, r - 1)
                self.move[r].append(row)

    def place(self, p, r):
        new = self.row(p, r)
        for s, (q, old, more) in enumerate(self.states[r]):
            if self.agree(old, new):
                if not self.strict:
                    self.states[r][s][1] = [u if u is not None else v for u, v in zip(old, new)]
                if q != p and len(more) < 40 and p not in more:
                    more.append(p)
                return s
        self.states[r].append([p, new, []])
        if len(self.states[r]) > self.most:
            a = self.states[r][0]
            e = next((e for e, u, v in zip(self.ends[r], a[1], new) if u != v), "")
            raise TooMany("before the last %d characters more than %d different things would have to be remembered, for example %r and %r (%s and %s have different answers)" % (r, self.most, a[0], p, a[0] + e, p + e))
        return len(self.states[r]) - 1

    def result(self, x):
        if len(x) not in self.lengths:
            return None
        s = self.start[len(x)]
        for i, c in enumerate(x):
            s = self.move[len(x) - i][s].get(c)
            if s is None:
                return None
        return self.states[0][s][1][0]

    def ahead(self):
        """Every beginning that was looked at must behave like its state after one more character too; a new ending is taken up if not."""
        found = False
        for r in range(self.hi - 1, 0, -1):
            known = set(self.ends[r])
            groups = {}
            if r + 1 in self.move:
                for (p, _, _), row in zip(self.states[r + 1], self.move[r + 1]):
                    for c, s in row.items():
                        groups.setdefault(s, []).append(p + c)
            for s, group in groups.items():
                q = self.states[r][s][0]
                for p in group:
                    if p == q:
                        continue
                    e = self.apart(p, q, r, known)
                    if e:
                        self.ends[r].append(e)
                        known.add(e)
                        found = True
        return found

    def apart(self, p, q, r, known):
        for c in self.space.all[r]:
            for e in self.ends[r - 1]:
                if c + e not in known:
                    a, b = self.ask(p + c + e), self.ask(q + c + e)
                    if a != b and (self.strict or a is not None and b is not None):
                        return c + e
        return None

    def ask(self, x):
        return self.f(x) if self.space.has(x) else None

    def learn_from(self, x):
        """x: an input with another answer than the function's.  One of its endings tells two beginnings apart that share a state."""
        n, s, path = len(x), self.start[len(x)], []
        for i, c in enumerate(x):
            path.append(s)
            s = self.move[n - i][s].get(c)
            if s is None:
                break
        for i in range(len(path)):
            q, e = self.states[n - i][path[i]][0], x[i:]
            a, b = self.ask(x), self.ask(q + e)
            if a != b and (self.strict or b is not None) and e not in self.ends[n - i]:
                self.ends[n - i].append(e)
                return True
        new = False
        for i in range(n):
            if x[i:] not in self.ends[n - i]:
                self.ends[n - i].append(x[i:])
                new = True
        return new

    def fit(self, tests, turns=400):
        """tests: (seed) -> list of inputs.  True if the machine is the function on all of them."""
        for turn in range(turns):
            while self.ahead():
                self.build()
            x = next((x for x in tests(turn % 50, 2000) if self.differs(x)), None) or next((x for x in tests(-1, 60000) if self.differs(x)), None)
            if x is None:
                return True
            if not self.learn_from(x):
                return False
            self.build()
        return False

    def differs(self, x):
        a = self.ask(x)
        return a is not None and a != self.result(x)

    def most_states(self):
        return max(len(v) for v in self.states.values())

    def text(self):
        """The program for the compiler (form A).  State 0: nothing has begun, or the text cannot occur."""
        room = 1 if self.hi < 15 else 0
        W = self.hi + room
        chars = {W - r + 1: "".join(self.space.all[r]) for r in range(1, self.hi + 1)}
        if room:
            chars[1] = "".join(sorted(set("".join(chars.values()))))
        if len(self.lengths) > 1:                                               # the input can begin at several places: every place knows all characters
            every = "".join(sorted(set("".join(chars.values()))))
            chars = {i: every for i in range(1, W + 1)}
        T = {W - r + 1: [{}] + [{c: s + 1 for c, s in row.items()} for row in rows] for r, rows in self.move.items()}
        begin = {W - r: s + 1 for r, s in self.start.items()}                   # after the token at this place an input of r characters can begin
        return ("W = %d\nALPHABET = %r\nOTHER = True\nT = %r\nBEGIN = %r\nO = %r\nSTART = %d\n\n\ndef step(state, ch, i):\n    if ch == \"other\":\n        return BEGIN.get(i, 0)\n"
                "    return T[i][state].get(ch, 0) if i in T else 0\n\n\ndef out(state):\n    return O[state]\n" % (
                    W, chars, T, begin, [None] + [z[1][0] for z in self.states[0]], begin.get(0, 0)))

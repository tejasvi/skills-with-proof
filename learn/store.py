"""Turns a plain Python function of a short input into a table that the compiler can store, or says why not.

  python3 -I -B store.py COMPILER_DIR < request.json > answer.json

request: {"codes": [texts with answer(x), from different talks], "draws": [[inputs that one program of the group drew], ...], "ask": [inputs], "talk": bool, "only": try to store only the first program}
answer:  {"status": "stored" | "refused", "reason": text, "table": program text for the compiler, "way": how, "answers": [answers of the table for "ask"],
          "differences": [inputs on which the second program gives something else than the table], "compared": how they were compared}

Ways, in this order: a machine that reads the input from left to right and remembers one of at most 15 things after every character (layers.py);
a look-up of the whole input, if at most 250 inputs can occur; a table over a few sums (sums.py).  First for all inputs of the drawn forms with every digit
and letter (space.py, wide), then for the drawn characters only (spaces_of()).  A table is accepted only if it gives the function's answer on every
input that was tried: 60,000 random ones, the drawn ones and many next to a change of the answer.  The table is made from the first program that can be
stored; a second program, from another talk, must agree with it on every input that can occur (second()).
"""
import itertools
import json
import os
import random
import resource
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from layers import Layers, TooMany  # noqa: E402
from space import Space, form  # noqa: E402
from watch import Watched  # noqa: E402

ANSWERS = set("0 1 2 3 4 5 6 7 8 9 X yes no even odd a b c d e f g h i j k l m n o p q r s t u v w x y z I II III IV V VI IX".split())


class Function:
    def __init__(self, f):
        self.f, self.known = f, {}

    def __call__(self, x):
        if x not in self.known:
            try:
                a = self.f(x)
                a = ("yes" if a else "no") if isinstance(a, bool) else str(a)
                a = a if a in ANSWERS else None
            except Exception:
                a = None
            if len(self.known) > 2_000_000:
                self.known.clear()
            self.known[x] = a
        return self.known[x]


def near(x, space, rng):
    x = list(x)
    i = rng.randrange(len(x))
    x[i] = rng.choice(space.all[len(x) - i])
    return "".join(x)


def machine(f, space, draws, strict, say):
    m = Layers(f, space, draws, strict)
    edge = []

    def tests(seed, n):
        rng = random.Random(seed)
        if not edge:
            for x in rng.sample(draws, min(len(draws), 1500)):
                y = near(x, space, rng)
                if space.has(y) and f(y) != f(x):
                    edge.extend([x, y])
        out = (draws if seed < 0 else rng.sample(draws, min(len(draws), n // 2))) + edge
        while len(out) < n:
            x = space.draw(rng)
            out.append(x)
            if len(out) % 4 == 0:
                y = near(x, space, rng)
                if space.has(y):
                    out.append(y)
        return out
    if not m.fit(tests):
        raise TooMany("the rule could not be turned into a machine with few states")
    say("machine", m.most_states(), "states")
    return m


def whole(f, space, plan):
    """The number of the whole input is looked up."""
    import numpy as np
    from sums import Table
    if not space.fixed or space.size() > 250 or len(space.places) != 1:
        return None

    class Maker:
        pass
    Maker.n = space.lengths[0]
    Maker.chars = [sorted(space.all[Maker.n - i]) for i in range(Maker.n)]
    parts, total = [], 1
    for cs in Maker.chars:
        total *= len(cs)
    w = total
    for cs in Maker.chars:
        w //= len(cs)
        parts.append(np.arange(len(cs)) * w)
    lookup = {}

    def fill(x, n):
        if len(x) == Maker.n:
            lookup[(n,)] = f(x)
            return
        for k, c in enumerate(Maker.chars[len(x)]):
            fill(x + c, n + int(parts[len(x)][k]))
    fill("", 0)
    usual = max(set(lookup.values()) - {None}, key=list(lookup.values()).count, default=None)
    t = Table(Maker, [parts], {k: v if v is not None else usual for k, v in lookup.items()}, dict(tuples=total))
    return t if plan(t) is True else None


def compiler_rule(folder):
    """The compiler's own check of a table over sums (its lookup_plan.py, unchanged): True, or its reason."""
    sys.path.insert(0, folder)
    import lookup_plan

    def plan(table):
        """On the inputs of the right form; the count of wrong characters adds one more joining of two classes (Table.text)."""
        n = table.n
        classes = {n - i: list(v) for i, v in enumerate(table.at)}
        values = {n - i: {c: list(t) for c, t in v.items()} for i, v in enumerate(table.at)}
        try:
            p = lookup_plan.plan(n, classes, values, lambda s: table.lookup.get(tuple(s)))
        except lookup_plan.PlanRefused as e:
            return str(e)
        table.facts["plan"] = lookup_plan.describe(p)
        return True if p["final_classes"] * 2 <= 256 else "%d answers and counts together" % (2 * p["final_classes"])
    return plan


def spaces_of(draws):
    """Which inputs can occur, from the inputs that the programs of the group drew, the widest space first.  All ten digits wherever a digit was drawn; all
    ten where at least two were drawn; only the drawn characters.  Then the same without the characters that only one program of three or more drew at a place."""
    every, seen = [x for d in draws for x in d], []
    counts = Counter(key for d in draws for key in {(form(x), i, c) for x in d for i, c in enumerate(x)})
    shared = [x for x in every if all(counts[form(x), i, c] >= 2 for i, c in enumerate(x))] if len(draws) > 2 else []
    for origin, some in (("", every), ("shared characters, ", shared)):
        for name, wide in (("all digits", 2), ("wide", 1), ("drawn", 0)):
            if some:
                s = Space(some, wide)
                if s.places not in seen:
                    seen.append(s.places)
                    yield origin + name, s, [x for x in some if s.has(x)]


def store(code, draws, folder, say=lambda *a: None, seconds=110):
    """draws: a list of inputs for every program of the group.  (table with .result(x) and .text(), way) or (None, reasons)."""
    watched, begin = Watched(code), time.time()
    f, reasons, plan = Function(watched.f), [], compiler_rule(folder)
    draws = [[x for x in d if f(x) is not None] for d in draws]
    spaces = list(spaces_of([d for d in draws if d]))
    for group in ([z for z in spaces if not z[0].startswith("shared")], [z for z in spaces if z[0].startswith("shared")]):
        for name, s, some in group:
            for strict in (True, False):
                if time.time() - begin > seconds:
                    break
                try:
                    t = machine(f, s, some, strict, say)
                    t.space = s
                    return t, "machine, %s, %s" % (name, "strict" if strict else "loose")
                except TooMany as e:
                    say(name, "strict" if strict else "loose", "machine refused at %.1f s:" % (time.time() - begin), str(e)[:150])
                    reasons.append(str(e))
        for name, s, some in group:
            t = whole(f, s, plan)
            if t:
                t.space = s
                return t, "look-up of the whole input, %s" % name
        for name, s, some in group:
            if s.fixed and time.time() - begin < seconds:
                from sums import NoSums, find
                try:
                    t = find(f, watched, s, some, plan, seconds=40, say=say)
                    t.space = s
                    return t, "sums, %s" % name
                except NoSums as e:
                    say(name, "sums refused at %.1f s:" % (time.time() - begin), str(e)[:200])
                    reasons.append(str(e))
    return None, reasons or ["no input can occur"]


def machine_differences(a, b, space, most=8):
    """Inputs on which two machines (layers.py) differ, from ALL inputs of a space: for every pair of end states with different answers up to three inputs."""
    out = []
    for n in [n for n in space.lengths if n in a.lengths and n in b.lengths]:
        fs = [f for f in space.places if len(f) == n]
        if n in space.loose:
            fs = fs[:1]                                                         # all forms of this length share one row of characters
        layer = {(a.start[n], b.start[n], tuple(fs)): [""]}
        for i in range(n):
            r, new = n - i, {}
            for (s, t, forms), texts in layer.items():
                for c in sorted(set().union(*[space.places[f][i] for f in forms])):
                    rest = tuple(f for f in forms if c in space.places[f][i] and (n in space.loose or form(c) == f[i]))
                    if rest:
                        key = a.move[r][s].get(c) if s is not None else None, b.move[r][t].get(c) if t is not None else None, rest
                        have = new.setdefault(key, [])
                        have += [x + c for x in texts[:3 - len(have)]]
            layer = new
        for (s, t, _), texts in layer.items():
            u, v = (m.states[0][k][1][0] if k is not None else None for m, k in ((a, s), (b, t)))
            if u != v:
                out += texts
    return out[:most]


def second(table, code, draws, say, most=8):
    """The second program of the group against the finished table: inputs on which they differ (at most 8), from all inputs with the drawn forms and
    characters.  A machine is built from the second program too, and both are compared on all these inputs.  For sums the table says that the answer
    depends on the sums only: the second program is asked one input for every combination of the sums that occurs, and 60,000 random and all drawn inputs."""
    f, rng = Function(Watched(code).f), random.Random(11)
    space, narrow, how = table.space, Space([x for d in draws for x in d if table.space.has(x)], False), "asked"
    out = []
    if isinstance(table, Layers):
        try:
            other = machine(f, space, [x for d in draws for x in d if space.has(x)], table.strict, say)
            out, how = machine_differences(table, other, narrow, most), "all inputs"
        except TooMany as e:
            say("no machine from the second program:", str(e)[:100])
    elif hasattr(table, "inputs"):
        text, n, keys = table.inputs
        how = "all combinations of the sums"
        for row in range(n):
            x = text(row)
            if narrow.has(x) and f(x) is not None and table.lookup.get(keys[row]) != f(x):
                out.append(x)
                if len(out) >= most:
                    break
    some = [x for d in draws for x in d if space.has(x)] + [narrow.draw(rng) for _ in range(60_000)]
    out += list(itertools.islice((x for x in some if f(x) is not None and table.result(x) != f(x)), most))
    return list(dict.fromkeys(out))[:most], how


def main():
    resource.setrlimit(resource.RLIMIT_AS, (6 << 30, 6 << 30))
    resource.setrlimit(resource.RLIMIT_CPU, (240, 240))
    sys.setrecursionlimit(10_000)
    q = json.load(sys.stdin)
    real, sys.stdout = sys.stdout, sys.stderr
    begin, say = time.time(), (lambda *a: print(*a, flush=True)) if q.get("talk") else (lambda *a: None)
    r = dict(status="refused", reason="", table=None, answers=[])
    try:
        for i, code in enumerate(q["codes"][:1] if q.get("only") else q["codes"]):
            try:
                t, way = store(code, q["draws"], sys.argv[1], say)
            except Exception as e:                                              # a fault on one program must not end the search
                t, way = None, ["%s: %s" % (type(e).__name__, e)]
                if q.get("talk"):
                    import traceback
                    traceback.print_exc()
            if t is None:
                r.update(reason=r["reason"] or way[0], reasons=(r.get("reasons") or []) + way)
                if time.time() - begin > 200:
                    break
                continue
            r = dict(status="stored", reason="", way=way, table=t.text(), answers=[t.result(x) for x in q.get("ask", [])], facts=getattr(t, "facts", dict(states=t.most_states()) if hasattr(t, "most_states") else {}), program=i)
            others = [c for j, c in enumerate(q["codes"]) if j != i]
            if others:
                r["differences"], r["compared"] = second(t, others[0], q["draws"], say)
            break
    except BaseException as e:
        if q.get("talk"):
            import traceback
            traceback.print_exc()
        r = dict(status="refused", reason="%s: %s" % (type(e).__name__, e), table=None, answers=[])
    r["seconds"] = round(time.time() - begin, 1)
    sys.stdout = real
    json.dump(r, sys.stdout)


if __name__ == "__main__":
    main()

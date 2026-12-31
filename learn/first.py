"""First look at a program of the model, in a process without network and rights:  python3 -I -B first.py < request.json > answer.json

request: {"code": text, "draw": how many random inputs (0: only the questions), "seed": number, "ask": [inputs], "lengths": [shortest, longest] or null}
answer:  {"status": "fine" | "refused", "reason": text, "draws": [different inputs that example(r) returned], "edges": [those of them where one other
          character changes the answer], "answers": [answers for "ask"; null if the function gives none]}

Refused: the text does not run, answer or example is missing, a drawn text has a character that cannot stand in an input, or fewer than one in ten of the
drawn texts gets an allowed answer.  Every input of a task has an allowed answer and at most 15 characters, so the other drawn texts are left out.  Wrong
answers on the worked examples are told by the caller.
"""
import json
import random
import resource
import signal
import sys

ANSWERS = set("0 1 2 3 4 5 6 7 8 9 X yes no even odd a b c d e f g h i j k l m n o p q r s t u v w x y z I II III IV V VI IX".split())
CHARS = set("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz():-#")


class Late(Exception):
    pass


def alarm(*_):
    raise Late("it takes too long")


def words(e):
    return "%s: %s" % (type(e).__name__, str(e)[:200])


def clean(a):
    return ("yes" if a else "no") if isinstance(a, bool) else str(a)


def look(q):
    own = {"__name__": "program"}
    try:
        exec(compile(q["code"], "program", "exec"), own)
    except BaseException as e:
        return "the code does not run: " + words(e), [], [], []
    f, g = own.get("answer"), own.get("example")
    for name, h in (("answer(x)", f), ("example(r)", g)):
        if not callable(h):
            return "the program must define a function " + name, [], [], []

    def ask(x):
        try:
            a = clean(f(x))
            return a if a in ANSWERS else None
        except Exception:
            return None
    rng, draws, bad, why = random.Random(q.get("seed", 1)), {}, set(), ""
    for _ in range(q["draw"]):
        try:
            x = g(rng)
        except Exception as e:
            return "example(r) fails with " + words(e), [], [], []
        if not isinstance(x, str):
            return "example(r) must return a string, not %r" % (x,), [], [], []
        if x in draws or x in bad:
            continue
        if set(x) - CHARS:
            return "example(r) returns %r with the character %r; only letters, digits and the signs ( ) : - # can stand in an input" % (x, sorted(set(x) - CHARS)[0]), [], [], []
        lo, hi = q.get("lengths") or (1, 15)
        if not max(1, lo) <= len(x) <= min(15, hi):                             # such a text cannot be an input; it is left out
            bad.add(x)
            why = why or "example(r) returns %r with %d characters; an input has %s characters" % (x, len(x), lo if lo == hi else "%d to %d" % (lo, min(15, hi)))
            continue
        try:
            a = clean(f(x))
        except Exception as e:
            bad.add(x)
            why = why or "answer(%r) fails with %s, but example(r) returned this input" % (x, words(e))
            continue
        if a not in ANSWERS:
            bad.add(x)
            why = why or "answer(%r) gives %r, which is not one of the allowed answers, but example(r) returned this input" % (x, a)
            continue
        draws[x] = a
    if q["draw"] and (len(draws) < 20 and bad or len(bad) > 9 * len(draws)):      # hardly any text that could be an input
        return why, [], [], []
    places, edges = {}, []
    for x in draws:
        for i, c in enumerate(x):
            places.setdefault((len(x), i), set()).add(c)
    places = {k: sorted(v) for k, v in places.items()}
    for x in list(draws)[:5000]:                                                # a neighbour: the next smaller or larger character of the place
        for _ in range(3):
            i = rng.randrange(len(x))
            cs = places[len(x), i]
            j = cs.index(x[i]) + rng.choice((-1, 1))
            if 0 <= j < len(cs):
                a = ask(x[:i] + cs[j] + x[i + 1:])
                if a is not None and a != draws[x]:
                    edges.append(x)
                    break
        if len(edges) >= 900:
            break
    return "", list(draws), edges, [ask(x) for x in q.get("ask", [])]


def main():
    resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))
    resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(50)
    q = json.load(sys.stdin)
    real, sys.stdout = sys.stdout, sys.stderr
    try:
        reason, draws, edges, answers = look(q)
    except BaseException as e:
        reason, draws, edges, answers = "the program takes too long or fails: " + words(e), [], [], []
    sys.stdout = real
    json.dump(dict(status="refused" if reason else "fine", reason=reason, draws=draws, edges=edges, answers=answers), sys.stdout)


if __name__ == "__main__":
    main()

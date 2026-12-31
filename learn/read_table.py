"""Answers inputs with a learned table, as the added layers would.

  python3 read_table.py LEARNED.jsonl                      every rule: what became of it
  python3 read_table.py LEARNED.jsonl KEY INPUT ...        the table's answers; "no answer" for an input that does not fit

A stored table holds plain values and two of the short functions below; any other text is refused and not run."""
import ast
import json
import sys

FUNCTIONS = ('def step(state, ch, i):\n    if ch == "other":\n        return BEGIN.get(i, 0)\n    return T[i][state].get(ch, 0) if i in T else 0', "def out(state):\n    return O[state]",
             "def value(i, ch):\n    return V[i][ch]", "def lookup(sums):\n    return T.get(tuple(sums[:-1])) if sums[-1] == 0 else None")


def load(source):
    for n in ast.parse(source).body:
        if isinstance(n, ast.Assign):
            ast.literal_eval(n.value)
        elif not (isinstance(n, ast.FunctionDef) and ast.get_source_segment(source, n) in FUNCTIONS):
            raise ValueError("not a stored table: " + ast.unparse(n)[:80])
    table = {}
    exec(compile(source, "table", "exec"), table)
    return table


def answer(table, x):
    """The table reads W places: the last ones are the input, the place in front of it is the end of the line before."""
    signs = ([None] * table["W"] + ["\n"] + list(x))[-table["W"]:]
    allowed = table["ALPHABET"]
    signs = [c if c is not None and c in (allowed.get(i, "") if isinstance(allowed, dict) else allowed) else "other" for i, c in enumerate(signs, 1)]
    if "step" in table:
        state = table["START"]
        for i, c in enumerate(signs, 1):
            state = table["step"](state, c, i)
        return table["out"](state)
    total = None
    for i, c in enumerate(signs, 1):
        v = table["value"](i, c)
        total = v if total is None else tuple(a + b for a, b in zip(total, v))
    return table["lookup"](total)


if __name__ == "__main__":
    rules = [json.loads(line) for line in open(sys.argv[1])]
    if len(sys.argv) == 2:
        for r in rules:
            print("%s: %s" % (r["key"], r["state"]), "" if r["state"] == "learned" else (r.get("result") or {}).get("reason") or "")
        sys.exit()
    table = load(next(r for r in rules if r["key"] == sys.argv[2])["result"]["table"])
    for x in sys.argv[3:]:
        print(x, "->", answer(table, x) or "no answer")

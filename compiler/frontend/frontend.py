"""Front end: turns a program written as plain Python into the compiler's table format, or refuses with the reason.

Usage: python3 -I -B frontend.py PROGRAM.py [--out TABLES.py]

A program file (see MANUAL.md) defines W, ALPHABET, OTHER and either
  form A: START, step(state, ch, i) -> state, out(state) -> answer or None
  form B: value(i, ch) -> tuple of whole numbers, lookup(sums) -> answer or None
where i = 1..W is the position of the character among the W characters read, counted from the left (i = W is the character
just before the program's name), and ch is a character of the alphabet or the word "other".

Form A: every state reachable at every position is enumerated; at every boundary, states whose futures are equal are
merged; the program is refused if more than 16 states remain at any boundary. Form B: the sums of every sequence of
characters are enumerated and the lookup is tabulated on them. The tables are written in the compiler's format, where
place p = W + 1 - i (place 1 is the character just before the name) and the places are read from W down to 1.
"""
import argparse
import hashlib
import importlib.util
import os
import pprint
import sys

MAX_W, MAX_STATES, MAX_SUMS, MAX_RAW_STATES, MAX_JOINT = 15, 16, 10, 100000, 10 ** 6

CLASS_OF = {str(d): f"digit_{d}" for d in range(10)}
CLASS_OF.update({c: f"letter_{c}" for c in "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"})
CLASS_OF.update({"(": "bracket_open", ")": "bracket_close", ":": "colon", "-": "hyphen", "#": "hash"})
RESERVED = {"/", "."}
OTHER = "other"
LABEL_OF = {str(d): f"digit_{d}" for d in range(10)}
LABEL_OF.update({w: w for w in ("X", "yes", "no", "even", "odd")})
LABEL_OF.update({c: f"letter_{c}" for c in "abcdefghijklmnopqrstuvwxyz"})
LABEL_OF.update({r: f"roman_{r}" for r in ("I", "II", "III", "IV", "V", "VI", "IX")})


class Refused(Exception):
    pass


def load(path):
    spec = importlib.util.spec_from_file_location("program", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def alphabet_at(program, i):
    """The characters allowed at position i (a list), and whether any other character may occur there."""
    alphabet = program.ALPHABET
    chars = alphabet.get(i, "") if isinstance(alphabet, dict) else alphabet
    other = getattr(program, "OTHER", False)
    other = (i in other) if isinstance(other, (set, frozenset, list, tuple)) else bool(other)
    chars = list(chars)
    for c in chars:
        if c in RESERVED:
            raise Refused(f"character {c!r} at position {i} is not in the certified class library yet")
        if c not in CLASS_OF:
            raise Refused(f"character {c!r} at position {i} is not in the alphabet of the language")
    if len(set(chars)) != len(chars):
        raise Refused(f"a character appears twice in the alphabet of position {i}")
    if not chars and not other:
        raise Refused(f"position {i} allows no character")
    return chars, other


def answer_label(answer, where):
    if answer is None:
        return None
    if answer not in LABEL_OF:
        raise Refused(f"{where} gives {answer!r}, which is not one of the certified answers")
    return LABEL_OF[answer]


def check_frame(program):
    W = getattr(program, "W", None)
    if not isinstance(W, int) or not 1 <= W <= MAX_W:
        raise Refused(f"W = {W!r}; W must be a whole number from 1 to {MAX_W}")
    if not hasattr(program, "ALPHABET"):
        raise Refused("ALPHABET is missing")
    form_a = all(hasattr(program, n) for n in ("START", "step", "out"))
    form_b = all(hasattr(program, n) for n in ("value", "lookup"))
    if form_a == form_b:
        raise Refused("a program defines either START, step and out (form A) or value and lookup (form B)")
    return W, "A" if form_a else "B"


def build_automaton(program, W):
    """Tables of form A: (S, DELTA, OUT, profile before merging, profile after merging)."""
    columns = [alphabet_at(program, i) for i in range(1, W + 1)]
    layers, successors = [[program.START]], []
    for i in range(1, W + 1):
        chars, other = columns[i - 1]
        symbols = chars + ([OTHER] if other else [])
        following, index, rows = [], {}, {}
        for s in layers[-1]:
            row = []
            for ch in symbols:
                try:
                    t = program.step(s, ch, i)
                    hash(t)
                except Exception as e:
                    raise Refused(f"step(state={s!r}, ch={ch!r}, i={i}) fails: {e!r}")
                if t not in index:
                    index[t] = len(following)
                    following.append(t)
                    if len(following) > MAX_RAW_STATES:
                        raise Refused(f"the step function makes more than {MAX_RAW_STATES} different states after "
                                      f"position {i}; keep only what the answer needs")
                row.append(index[t])
            rows[s] = row
        successors.append((symbols, rows))
        layers.append(following)
    raw = [len(layer) for layer in layers]
    block = [None] * (W + 1)
    keys = {}
    block[W] = []
    for s in layers[W]:
        try:
            label = answer_label(program.out(s), f"out({s!r})")
        except Refused:
            raise
        except Exception as e:
            raise Refused(f"out({s!r}) fails: {e!r}")
        block[W].append(keys.setdefault(("answer", label), len(keys)))
    for i in range(W - 1, -1, -1):
        keys, block[i] = {}, []
        symbols, rows = successors[i]
        for s in layers[i]:
            block[i].append(keys.setdefault(tuple(block[i + 1][j] for j in rows[s]), len(keys)))
    members = []
    for i in range(W + 1):
        first = {}
        for j, s in enumerate(layers[i]):
            first.setdefault(block[i][j], s)
        members.append(first)
    merged = [len(m) for m in members]
    worst = max(range(W + 1), key=lambda b: merged[b])
    if merged[worst] > MAX_STATES:
        where = "at the start" if worst == 0 else f"after position {worst}"
        raise Refused(f"{merged[worst]} different states {where} (after merging states with equal futures); at most "
                      f"{MAX_STATES} are allowed")
    S = max(merged)
    number = [{b: n for n, b in enumerate(m)} for m in members]
    DELTA, CLASSES = {}, {}
    for i in range(1, W + 1):
        p = W + 1 - i
        symbols, rows = successors[i - 1]
        names = [CLASS_OF[ch] if ch != OTHER else OTHER for ch in symbols]
        table = []
        for b, s in members[i - 1].items():
            table.append({name: number[i][block[i][j]] for name, j in zip(names, rows[s])})
        while len(table) < S:
            table.append({name: 0 for name in names})
        DELTA[p], CLASSES[p] = table, names
    OUT = [answer_label(program.out(s), f"out({s!r})") for s in members[W].values()] + [None] * (S - merged[W])
    return dict(TEMPLATE="automaton", W=W, CLASSES=CLASSES, S=S, START=0, DELTA=DELTA, OUT=OUT,
                raw_states=raw, states=merged)


def build_sums(program, W):
    """Tables of form B: VALUES and the lookup tabulated on every reachable tuple of sums."""
    VALUES, CLASSES, m = {}, {}, None
    for i in range(1, W + 1):
        chars, other = alphabet_at(program, i)
        p = W + 1 - i
        CLASSES[p] = [CLASS_OF[c] for c in chars] + ([OTHER] if other else [])
        VALUES[p] = {}
        for ch, name in zip(chars + ([OTHER] if other else []), CLASSES[p]):
            try:
                v = tuple(program.value(i, ch))
            except Exception as e:
                raise Refused(f"value(i={i}, ch={ch!r}) fails: {e!r}")
            if not v or not all(isinstance(x, int) and not isinstance(x, bool) for x in v):
                raise Refused(f"value(i={i}, ch={ch!r}) = {v!r} is not a tuple of whole numbers")
            m = len(v) if m is None else m
            if len(v) != m:
                raise Refused(f"value(i={i}, ch={ch!r}) has {len(v)} numbers, others {m}")
            VALUES[p][name] = list(v)
    if m > MAX_SUMS:
        raise Refused(f"{m} sums; at most {MAX_SUMS} are allowed")
    low = [sum(min(v[k] for v in VALUES[p].values()) for p in VALUES) for k in range(m)]
    high = [sum(max(v[k] for v in VALUES[p].values()) for p in VALUES) for k in range(m)]
    joint = 1
    for lo, hi in zip(low, high):
        joint *= hi - lo + 1
    if joint > MAX_JOINT:
        raise Refused(f"the sums range over {joint} joint values; at most {MAX_JOINT} are allowed")
    reach = {tuple([0] * m)}
    for p in range(1, W + 1):
        rows = {tuple(v) for v in VALUES[p].values()}
        reach = {tuple(a + b for a, b in zip(t, r)) for t in reach for r in rows}
    table = {}
    for t in sorted(reach):
        try:
            label = answer_label(program.lookup(t), f"lookup({t!r})")
        except Refused:
            raise
        except Exception as e:
            raise Refused(f"lookup({t!r}) fails: {e!r}")
        if label is not None:
            table[t] = label
    return dict(TEMPLATE="sums", W=W, CLASSES=CLASSES, VALUES=VALUES, TABLE=table, ranges=list(zip(low, high)),
                reachable=len(reach))


def build(program):
    W, form = check_frame(program)
    return build_automaton(program, W) if form == "A" else build_sums(program, W)


def write_tables(tables, source_path, out_path):
    digest = hashlib.sha256(open(source_path, "rb").read()).hexdigest()
    name = os.path.splitext(os.path.basename(source_path))[0]
    lines = [f'"""Tables of the program {name}, made by the front end from its source (sha256 {digest})."""', "",
             f"NAME = {name!r}", f"W = {tables['W']}", f"TEMPLATE = {tables['TEMPLATE']!r}",
             f"CLASSES = {pprint.pformat(tables['CLASSES'], width=120, compact=True)}"]
    if tables["TEMPLATE"] == "automaton":
        lines += [f"S = {tables['S']}", "START = 0", f"DELTA = {pprint.pformat(tables['DELTA'], width=120, compact=True)}",
                  f"OUT = {tables['OUT']!r}"]
    else:
        lines += [f"VALUES = {pprint.pformat(tables['VALUES'], width=120, compact=True)}",
                  f"_TABLE = {pprint.pformat(tables['TABLE'], width=120, compact=True)}", "", "",
                  "def LOOKUP(sums):", "    return _TABLE.get(tuple(sums))"]
    with open(out_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("program", help="the program file (MANUAL.md)")
    parser.add_argument("--out", help="where to write the tables (default: NAME_tables.py beside the program)")
    args = parser.parse_args()
    sys.dont_write_bytecode = True
    try:
        tables = build(load(args.program))
    except Refused as e:
        print(f"REFUSED: {e}")
        return 1
    out = args.out or os.path.splitext(args.program)[0] + "_tables.py"
    write_tables(tables, args.program, out)
    if tables["TEMPLATE"] == "automaton":
        print(f"tables written to {os.path.basename(out)}: form A, W = {tables['W']}, S = {tables['S']}, states per "
              f"boundary {tables['states']} (before merging {tables['raw_states']})")
    else:
        print(f"tables written to {os.path.basename(out)}: form B, W = {tables['W']}, sums {tables['ranges']}, "
              f"{tables['reachable']} reachable tuples")
    return 0


if __name__ == "__main__":
    sys.exit(main())

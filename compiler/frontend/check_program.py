"""Check a program file against its own reference function, through the front end.

Usage: python3 -I -B check_program.py PROGRAM.py

The front end builds the tables (or refuses). Then, for every operand of inputs(), structured(), malformed() (if the file
has it) and EXAMPLES, the call text "newline + operand" is read three ways: by the tables as the compiler reads them (places
from W down to 1, a token outside the place's characters is "other"), directly through the program's step/out or
value/lookup, and by ref(operand). The tables must agree with both on every operand; every operand of malformed() must give
no answer; every example must match ref().
"""
import os
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import frontend  # noqa: E402

CHAR_OF = {name: ch for ch, name in frontend.CLASS_OF.items()}


def by_tables(tables, tokens):
    """The answer label of the tables for a call text (a list of token texts before the name)."""
    W = tables["W"]
    names = {}
    for p in range(1, W + 1):
        token = tokens[-p] if p <= len(tokens) else None
        allowed = tables["CLASSES"][p]
        name = frontend.CLASS_OF.get(token) if token is not None else None
        if name not in allowed:
            if frontend.OTHER not in allowed:
                return "outside the format"
            name = frontend.OTHER
        names[p] = name
    if tables["TEMPLATE"] == "automaton":
        s = tables["START"]
        for p in range(W, 0, -1):
            s = tables["DELTA"][p][s][names[p]]
        return tables["OUT"][s]
    total = None
    for p in range(1, W + 1):
        v = tables["VALUES"][p][names[p]]
        total = list(v) if total is None else [a + b for a, b in zip(total, v)]
    return tables["TABLE"].get(tuple(total))


def directly(program, tables, tokens):
    """The answer label of the program's own functions for a call text, positions i = 1..W from the left."""
    W = tables["W"]
    symbols = []
    for i in range(1, W + 1):
        p = W + 1 - i
        token = tokens[-p] if p <= len(tokens) else None
        chars, other = frontend.alphabet_at(program, i)
        if token in chars:
            symbols.append(token)
        elif other:
            symbols.append(frontend.OTHER)
        else:
            return "outside the format"
    if tables["TEMPLATE"] == "automaton":
        s = program.START
        for i, ch in enumerate(symbols, 1):
            s = program.step(s, ch, i)
        return frontend.answer_label(program.out(s), "out")
    total = None
    for i, ch in enumerate(symbols, 1):
        v = program.value(i, ch)
        total = list(v) if total is None else [a + b for a, b in zip(total, v)]
    return frontend.answer_label(program.lookup(tuple(total)), "lookup")


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    program = frontend.load(sys.argv[1])
    try:
        tables = frontend.build(program)
    except frontend.Refused as e:
        print(f"REFUSED: {e}")
        return 1
    sets = [("inputs", program.inputs()), ("structured", program.structured()),
            ("malformed", program.malformed() if hasattr(program, "malformed") else []),
            ("examples", [operand for operand, _ in getattr(program, "EXAMPLES", [])])]
    failures, report = [], []
    for name, operands in sets:
        n = wrong = 0
        for operand in operands:
            n += 1
            tokens = ["\n"] + list(operand)
            got = by_tables(tables, tokens)
            own = directly(program, tables, tokens)
            want = frontend.answer_label(program.ref(operand), "ref")
            bad = got != own or got != want or (name == "malformed" and got is not None)
            if bad:
                wrong += 1
                if len(failures) < 5:
                    failures.append(f"{name} {operand!r}: tables {got}, step functions {own}, ref {want}")
        report.append(f"{name} {n} (wrong {wrong})")
    for operand, answer in getattr(program, "EXAMPLES", []):
        if program.ref(operand) != answer:
            failures.append(f"example {operand!r}: ref gives {program.ref(operand)!r}, published {answer!r}")
    form = f"form A, S = {tables['S']}, states per boundary {tables['states']}" if tables["TEMPLATE"] == "automaton" \
        else f"form B, sums {tables['ranges']}, {tables['reachable']} reachable tuples"
    print(f"{os.path.basename(sys.argv[1])}: W = {tables['W']}, {form}; " + "; ".join(report))
    for f in failures:
        print("  " + f)
    print("OK" if not failures else "FAILED")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())

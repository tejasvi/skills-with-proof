# Writing a program for proven installation in a language model

A program reads the operand of a call and answers with one token. A call is: a newline, the operand (one token per character),
the program's one-letter name, a special mark. You write the program as plain Python in one file. The front end turns it into
tables, and layers made from these tables are proven to compute it. You never write tables or layers.

## What a program reads and answers
- **Characters:** the digits 0-9, the capital letters A-Z, the small letters a-z, and the signs ( ) : - #. Every other
  token, including the newline before the operand, may be allowed as "other". The signs / and . are reserved until they are
  certified.
- **Positions:** the program reads the last W characters before the name (1 <= W <= 15), from left to right.
  - Position i = 1 is the first character it reads; i = W is the one just before the name.
  - For an operand of fixed length n, take W = n + 1. Position 1 then holds the newline and must be "other"; anything else
    there means the operand is too long.
  - An operand shorter than W leaves the newline and earlier text in the first positions.
- **Answers:** exactly one of 0 1 2 3 4 5 6 7 8 9 X yes no even odd a b c ... z I II III IV V VI IX (as Python strings), or
  None for "no answer". A malformed operand (a wrong character, too short, too long) must give None.

## Form A: a state machine
Define `W`, `ALPHABET`, `OTHER`, `START`, `step(state, ch, i)` and `out(state)`.
- `ALPHABET`: a string of the characters allowed at every position, or a dict {i: string} with an entry for every position
  (an entry may be "" if `OTHER` covers that position).
- `OTHER`: False; True (any other token may stand at every position); or a set of positions.
- `step(state, ch, i)`: the state after reading `ch` at position i. `ch` is a character of the alphabet, or the word
  "other". States are numbers, strings or tuples. `START` is the state before position 1.
- `out(state)`: the answer after position W, or None.
- **Limit:** at most 16 states after any position. The front end merges states whose futures give the same answers, so keep
  only what the answer needs (a count, a remainder, the last character, "bad"), never the whole text read so far.

## Form B: sums, then a table
Define `W`, `ALPHABET`, `OTHER`, `value(i, ch)` and `lookup(sums)`.
- `value(i, ch)`: a tuple of 1 to 10 whole numbers, of the same length for every (i, ch). The sums add these over the W
  positions.
- `lookup(sums)`: the answer for the tuple of sums, or None.
- **Limit:** all sums together range over at most 10^6 combinations. A sum compiles best if its values fall into few groups
  with equal answers.

## The file
One Python file per program, defining the names of form A or of form B (not both), and also:
- `NAME`: a short name.
- `ref(operand)`: the answer from the task's own definition, written without using step/out/value/lookup.
- `inputs()`: 1,000 valid operands (strings) drawn uniformly from the input format with `random.Random(20261231)`.
- `structured()`: every operand if there are at most 100,000. Otherwise, for check characters, every single substitution
  and adjacent transposition of 100 random operands; else an empty list.
- `malformed()`: operands that must give None (wrong character at each position, too short, too long).
- `EXAMPLES`: [(operand, answer), ...], published values where they exist.

## Running it
- `python3 -I -B frontend.py FILE.py` writes FILE_tables.py, or prints REFUSED and the reason.
- `python3 -I -B check_program.py FILE.py` compares the tables with your step/out (or value/lookup) and with ref() on every
  operand of inputs(), structured(), malformed() and EXAMPLES. Hand in only if it prints OK.
- Worked examples: `examples/vowels.py` (form A), `examples/hex_byte_mod10.py` (form B),
  `examples/rock_paper_scissors.py` (form A).

A task that must copy an arbitrary character, compare two arbitrary characters, or count without bound fits neither form:
say so instead of forcing it.

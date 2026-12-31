"""Rock-paper-scissors: player a's move, then player b's move, each R (rock), P (paper) or S (scissors). The answer is the
winner, a or b, or no for a draw (rock beats scissors, scissors beat paper, paper beats rock).

Form A. Position 1 is the token before the moves, which must be the newline ("other"); positions 2 and 3 are the moves. Any
other token at positions 2 and 3, a move at position 1 (too many moves) or a single move gives no answer.
"""
import random

NAME = "rock_paper_scissors"
W = 3
ALPHABET = "RPS"
OTHER = True
START = "start"


def step(state, ch, i):
    if state == "bad":
        return "bad"
    if i == 1:
        return "start" if ch == "other" else "bad"
    if ch == "other":
        return "bad"
    return ch if i == 2 else (state, ch)


def out(state):
    if state == "bad":
        return None
    a, b = state
    if a == b:
        return "no"
    return "a" if (a, b) in (("R", "S"), ("S", "P"), ("P", "R")) else "b"


def ref(operand):
    if len(operand) != 2 or any(c not in "RPS" for c in operand):
        return None
    beaten_by = {"S": "R", "P": "S", "R": "P"}
    a, b = operand
    if a == b:
        return "no"
    return "a" if beaten_by[b] == a else "b"


def inputs():
    rng = random.Random(20261231)
    return ["".join(rng.choice("RPS") for _ in range(2)) for _ in range(1000)]


def structured():
    return [a + b for a in "RPS" for b in "RPS"]


def malformed():
    rng = random.Random(20261231)
    out = []
    for _ in range(100):
        moves = "".join(rng.choice("RPS") for _ in range(2))
        for k in range(2):
            out.append(moves[:k] + rng.choice("rpsX-0") + moves[k + 1:])
        out.append(moves[:1])
        out.append(rng.choice("RPS") + moves)
    return out


EXAMPLES = [("RS", "a"), ("SR", "b"), ("PR", "a"), ("PP", "no")]

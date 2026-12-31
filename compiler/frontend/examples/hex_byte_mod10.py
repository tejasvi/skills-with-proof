"""The value of a byte written as 2 hexadecimal digits (0-9, a-f), mod 10.

Form B. Two sums: the value of the byte, and the number of misplaced tokens. Position 1 is the token before the byte, which
must be the newline ("other"); positions 2 and 3 are the two digits. A character at position 1 (a byte that is too long), or
any other token at positions 2 and 3, makes the second sum positive, and then there is no answer.
"""
import random

NAME = "hex_byte_mod10"
W = 3
ALPHABET = "0123456789abcdef"
OTHER = True


def value(i, ch):
    if i == 1:
        return (0, 0 if ch == "other" else 1)
    if ch == "other":
        return (0, 1)
    digit = "0123456789abcdef".index(ch)
    return (16 * digit if i == 2 else digit, 0)


def lookup(sums):
    byte, misplaced = sums
    return None if misplaced else str(byte % 10)


def ref(operand):
    if len(operand) != 2 or any(c not in "0123456789abcdef" for c in operand):
        return None
    return str(int(operand, 16) % 10)


def inputs():
    rng = random.Random(20261231)
    return ["".join(rng.choice("0123456789abcdef") for _ in range(2)) for _ in range(1000)]


def structured():
    return [a + b for a in "0123456789abcdef" for b in "0123456789abcdef"]


def malformed():
    rng = random.Random(20261231)
    out = []
    for _ in range(100):
        byte = "".join(rng.choice("0123456789abcdef") for _ in range(2))
        for k in range(2):
            out.append(byte[:k] + rng.choice("gGzZ#-.") + byte[k + 1:])
        out.append(byte[:1])
        out.append(rng.choice("0123456789abcdef") + byte)
    return out


EXAMPLES = [("ff", "5"), ("7f", "7"), ("a0", "0"), ("00", "0")]

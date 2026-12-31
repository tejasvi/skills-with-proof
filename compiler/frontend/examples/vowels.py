"""The number of vowels (a, e, i, o, u; not y) in a word of 8 small letters.

Form A. The program reads 9 positions: position 1 is the token before the word, which must be the newline ("other"), and
positions 2 to 9 are the word's letters. Any other token among the letters, a letter at position 1 (a word that is too long)
or a word that is too short gives no answer.
"""
import random

NAME = "vowels"
W = 9
ALPHABET = "abcdefghijklmnopqrstuvwxyz"
OTHER = True
START = 0


def step(state, ch, i):
    if state == "bad":
        return "bad"
    if i == 1:
        return 0 if ch == "other" else "bad"
    if ch == "other":
        return "bad"
    return state + (1 if ch in "aeiou" else 0)


def out(state):
    return None if state == "bad" else str(state)


def ref(operand):
    if len(operand) != 8 or not all("a" <= c <= "z" for c in operand):
        return None
    return str(sum(operand.count(v) for v in "aeiou"))


def _word(rng):
    return "".join(rng.choice("abcdefghijklmnopqrstuvwxyz") for _ in range(8))


def inputs():
    rng = random.Random(20261231)
    return [_word(rng) for _ in range(1000)]


def structured():
    rng = random.Random(20261231)
    out = []
    for _ in range(100):
        word = _word(rng)
        out.append(word)
        for k in range(8):
            for c in "abcdefghijklmnopqrstuvwxyz":
                if c != word[k]:
                    out.append(word[:k] + c + word[k + 1:])
    return out


def malformed():
    rng = random.Random(20261231)
    out = []
    for _ in range(100):
        word = _word(rng)
        for k in range(8):
            out.append(word[:k] + rng.choice("0A#-.Z9") + word[k + 1:])
        out.append(word[:rng.randint(1, 7)])
        out.append(rng.choice("abcdefghijklmnopqrstuvwxyz") + word)
    return out


EXAMPLES = [("language", "4"), ("rhythmss", "0"), ("aeiouaei", "8")]

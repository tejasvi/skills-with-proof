"""From a rule and three worked examples to a table that the compiler can store: the second version of the learning step, for many kinds at once.

  python3 learn2.py --model DIR --kinds KINDS.json --out FILE [--talks 6] [--short 2] [--attempts 4] [--room 6144] [--person 0] [--part i/n] [--seed S]

KINDS.json: a list of {key, title, rule, input, answers, examples: [[input, answer] x 3], hidden: [[input, answer], ...]}; hidden is used only for the
score at the end (and, with --person, to answer the model's questions by the reference function given as KINDS "ref_file"); it never enters a prompt.

1. In every talk the model writes two plain Python functions (page.txt): answer(x), and example(r), which draws a random input that can occur.  first.py
   runs them: every drawn input must get an allowed answer, the worked examples must come out right; else the model is told and writes again.
2. The functions of all talks are compared on the inputs that any of them drew, among them many next to a change of the answer.  Equal ones form a group.
   Where the largest group differs from another one, one input is worked out from the rule by hand, three times; the majority becomes one more worked
   example, and the programs that give something else go back to their talks.  With --person N the first N of these inputs are put to the person instead.
   A group wins if at least two of its members were written with thinking and no other group is left.
3. Forms of input that the programs of the group drew and that no worked example shows (at most 16) are put to the model itself, one text for each:
   which of these can be an input of the task?  (three votes; a form that two votes refuse is left out)
4. store.py turns the winning function into a table, and then a second function of the group, from another talk; both tables must agree on every input
   of the drawn forms.  The table is kept, with the reason if there is none.  The compiler builds its layers afterwards.
"""
import argparse
import json
import os
import random
import re
import subprocess
import time
from collections import Counter, namedtuple
from concurrent.futures import ThreadPoolExecutor

from space import form

HERE = os.path.dirname(os.path.abspath(__file__))
PAGE = open(os.path.join(HERE, "page.txt")).read()
BOX = ["sudo", "-n", "unshare", "-n", "--", "setpriv", "--reuid=65534", "--regid=65534", "--clear-groups", "--no-new-privs", "env", "-i", "PATH=/usr/bin:/bin", "OPENBLAS_NUM_THREADS=1"]
CLOSED = os.environ.get("BOX_FOLDER", HERE)                                     # this folder, as the user "nobody" of the closed box can read it
LATE = "\n\nThe time for thinking is over. I give the final result now.\n</think>\n\n"
Answer = namedtuple("Answer", "text tokens late")


def check_box():
    """Runs a small program through both parts of the closed box, so that a machine on which it cannot start is noticed at once."""
    code = "def answer(x):\n    return str(int(x) % 7)\ndef example(r):\n    return '%02d' % r.randint(0, 99)\n"
    r = boxed("first.py", dict(code=code, examples=[], draw=50, seed=1, ask=["43"], lengths=[2, 2]), 60)
    s = boxed("store.py", dict(codes=[code, code], draws=[["%02d" % i for i in range(100)]] * 2, ask=["43"], only=True), 120, CLOSED + "/compiler")
    if r.get("answers") != ["1"] or s.get("answers") != ["1"]:
        raise SystemExit("The closed box does not start. It needs: sudo without a password, unshare and setpriv; this folder readable for every user (else copy it, for example to /srv/learn, and set "
                         "BOX_FOLDER to the copy); numpy for /usr/bin/python3. first.py: %s; store.py: %s" % ({k: r.get(k) for k in ("status", "reason", "answers")}, {k: s.get(k) for k in ("status", "reason", "answers")}))


def described(kind):
    return "Task: %s.\nInput: %s. Answer: %s.\nRule: %s\nWorked examples: %s." % (
        kind["title"], kind["input"], kind["answers"], kind["rule"], "; ".join("%s -> %s" % tuple(e) for e in kind["examples"]))


def by_hand(kind, x):
    return ("%s\n\nWork out the answer for the input %s by hand: follow the rule step by step. Do not write a program. End with a line \"Answer:\" followed by the answer alone. "
            "If this text cannot be an input of the task, write \"Answer: none\"." % (described(kind), x))


def possible(kind, x):
    return ("%s\n\nCan the text %s be an input of this task? Look at what is said about the input and at the inputs of the worked examples: how many characters it has, what stands at which "
            "place, zeros in front, letters and signs; and whether every part of it means something that exists (there is no month 13 and no hour 25). The answer of the task does not matter. "
            "End with a line \"Answer: yes\" or \"Answer: no\"." % (described(kind), x))


def which_possible(kind, xs):
    return ("%s\n\nWhich of the following texts can be an input of this task? Look only at what is said about the input and at the inputs of the worked examples: how many characters it has, "
            "what stands at which place, zeros in front, letters and signs. The answer of the task does not matter.\n%s\nEnd with a line \"Answer:\" followed by the numbers of the texts that can be "
            "an input, separated by commas, or \"Answer: none\"." % (described(kind), "\n".join("%d. %s" % (i + 1, x) for i, x in enumerate(xs))))


def last_answer(text):
    found = re.findall(r"Answer:\s*\**\s*\"?([A-Za-z0-9]+)", text.split("</think>")[-1])
    return found[-1] if found else None


def last_numbers(text):
    found = re.findall(r"Answer:([^\n]*)", text.split("</think>")[-1])
    return {int(n) for n in re.findall(r"\d+", found[-1])} if found else None


def lengths_of(text):
    """The description of an input often begins with its number of characters ("5 to 15 characters: ...", "8 digits, zeros in front included"): (shortest,
    longest).  None if it does not, or if a number of digits or letters is only one part of the input (digits, letters or characters are named again)."""
    m = re.match(r"\s*(?:exactly |always )?(\d+)(?:\s*(?:to|or|-)\s*(\d+))?\s+(characters?|digits?|letters?|signs?)\b", text)
    if not m or not m.group(3).startswith("character") and re.search(r"\b(characters?|digits?|letters?|signs?|hyphens?|colons?)\b", text[m.end():]):
        return None
    return int(m.group(1)), int(m.group(2) or m.group(1))


def code_of(text):
    """The last code block of the answer; if it lacks one of the two functions, the blocks before it are put in front of it.  A few modules are always there."""
    blocks = re.findall(r"```(?:python|py)?\s*\n(.*?)```", text.split("</think>")[-1], flags=re.S)
    if not blocks:
        return None
    code = blocks.pop()
    while blocks and not all(re.search(r"^def %s\(" % f, code, flags=re.M) for f in ("answer", "example")):
        code = blocks.pop() + "\n" + code
    return "import math\nimport random\nimport re\nimport string\n\n" + code


def boxed(program, request, seconds, *args):
    try:
        r = subprocess.run(BOX + ["python3", "-I", "-B", os.path.join(CLOSED, program), *args], input=json.dumps(request), capture_output=True, text=True, timeout=seconds, cwd="/")
        return json.loads(r.stdout)
    except (subprocess.TimeoutExpired, ValueError):
        return dict(status="refused", reason="the program takes too long or too much memory", draws=[], edges=[], answers=[], table=None)


class Talk:
    """One talk in which a program is written.  fine: its present program has passed the first look."""
    def __init__(self, number, think):
        self.number, self.think, self.tries, self.code, self.last, self.fine, self.draws, self.edges = number, think, [], None, None, False, [], []

    def prompt(self, kind):
        first = [dict(role="user", content="%s\n%s\n\nWrite the program for this task as one Python code block." % (PAGE, described(kind)))]
        if self.last is None:
            return first
        code, words = self.last
        return first + [dict(role="assistant", content="```python\n%s```" % (code or "").replace("import math\nimport random\nimport re\nimport string\n\n", "", 1)), dict(role="user", content=words + " Find the mistake and write the whole program again as one Python code block.")]

    def back(self, words):
        self.last, self.fine = (self.code, words), False


class Job:
    def __init__(self, kind, args):
        self.kind = dict(kind, examples=[list(e) for e in kind["examples"]])
        self.lengths = lengths_of(kind["input"])
        if self.lengths and not all(self.lengths[0] <= len(x) <= self.lengths[1] for x, _ in kind["examples"]):
            self.lengths = None                                                 # the number means something else
        self.talks = [Talk(i, i >= args.short) for i in range(args.talks)]
        self.state, self.tokens, self.hands, self.asked, self.votes, self.result, self.groups, self.void, self.settled = "open", 0, [], [], [], None, [], set(), set()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True)
    ap.add_argument("--kinds", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--talks", type=int, default=6)
    ap.add_argument("--short", type=int, default=2, help="so many of the talks go without thinking; they cannot win alone")
    ap.add_argument("--attempts", type=int, default=4, help="attempts in each talk")
    ap.add_argument("--room", type=int, default=6144, help="most tokens of a thought")
    ap.add_argument("--person", type=int, default=0, help="so many questions about single inputs may be put to the person, answered by the reference")
    ap.add_argument("--reference", help="the writer's KINDS.py, for --person")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--part", default="0/1", help="i/n: only every n-th kind, beginning with the i-th")
    ap.add_argument("--builders", type=int, default=13)
    args = ap.parse_args()
    reference = {}
    if args.person:
        import importlib.util
        spec = importlib.util.spec_from_file_location("reference_kinds", args.reference)
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        reference = {k["key"]: k["ref"] for k in m.KINDS}
    check_box()
    from vllm import LLM, SamplingParams
    llm = LLM(model=args.model, dtype="bfloat16", max_model_len=args.room + 4096, gpu_memory_utilization=0.92, enable_prefix_caching=True, enforce_eager=True)
    tok, begin, calls = llm.get_tokenizer(), time.time(), [0]
    pool = ThreadPoolExecutor(args.builders)

    def safe(f):
        """A fault of our own programs on one kind must not end the run: the kind then counts as not learned."""
        def run(j):
            try:
                return f(j)
            except Exception as e:
                j.state, j.result = "fault", dict(status="refused", reason="%s: %s" % (type(e).__name__, e))
                return [], []
        return run

    def write(talks, think):
        """The model's answers to a list of conversations; think: a list of the same length."""
        if not talks:
            return []
        calls[0] += 1
        prompts = [tok.apply_chat_template(t, tokenize=False, add_generation_prompt=True, enable_thinking=m) for t, m in zip(talks, think)]
        config = [SamplingParams(temperature=0.6 if m else 0.7, top_p=0.95 if m else 0.8, top_k=20, max_tokens=args.room if m else 2048, seed=args.seed * 1_000_003 + calls[0] * 10_007 + i)
                  for i, m in enumerate(think)]
        out = [o.outputs[0] for o in llm.generate(prompts, config, use_tqdm=False)]
        late = [i for i, o in enumerate(out) if think[i] and "</think>" not in o.text]              # a thought without end: the model is told that the time is up
        texts, tokens, cut = [o.text for o in out], [len(o.token_ids) for o in out], [False] * len(out)
        if late:
            more = llm.generate([prompts[i] + texts[i] + LATE for i in late], [SamplingParams(temperature=0.6, top_p=0.95, top_k=20, max_tokens=2048, seed=args.seed + i) for i in late], use_tqdm=False)
            for i, o in zip(late, more):
                texts[i], tokens[i], cut[i] = texts[i] + LATE + o.outputs[0].text, tokens[i] + len(o.outputs[0].token_ids), True
        return [Answer(t, n, c) for t, n, c in zip(texts, tokens, cut)]
    first, every = map(int, args.part.split("/"))
    jobs = [Job(k, args) for k in json.load(open(args.kinds))[first::every]]

    def look(z):
        """The first look at a new program."""
        j, t, o = z
        code = code_of(o.text)
        j.tokens += o.tokens
        t.code, shown = code, j.kind["examples"]
        r = boxed("first.py", dict(code=code, draw=8000, seed=t.number + 1, ask=[x for x, _ in shown], lengths=j.lengths), 100) if code else dict(status="refused", reason="there was no Python code block at the end of the answer")
        wrong = [(x, a, b) for (x, a), b in zip(shown, r.get("answers") or []) if a != b]
        if r["status"] == "fine":
            missing = [x for x, _ in shown[:3] if form(x) not in {form(y) for y in r["draws"]}]
            if wrong:
                x, a, b = wrong[0]
                r.update(status="wrong", reason="The program runs, but for the input %s it gives %s, and the right answer is %s." % (x, b or "no allowed answer", a))
            elif missing:
                r.update(status="wrong", reason="example(r) never returns an input that looks like %s, although this is an input of a worked example." % missing[0])
        else:
            r["reason"] = "The program was refused: %s." % r["reason"].rstrip(".")
        t.tries.append(dict(think=t.think, tokens=o.tokens, late=o.late, code=code, status=r["status"], reason=r["reason"]))
        t.fine = r["status"] == "fine"
        if t.fine:
            t.draws, t.edges, t.last = r["draws"], r["edges"], None
        else:
            t.last = (code, r["reason"])

    def groups_of(j):
        """[[talks with equal functions], ...], the largest first; for every other group an input on which it differs from the largest one."""
        fine = [t for t in j.talks if t.fine]
        if not fine:
            return [], []
        rng = random.Random(5)
        some = {x for t in fine for x in rng.sample(t.draws, min(700, len(t.draws))) + t.edges[:700]} | {x for x, _ in j.kind["examples"]} | getattr(j, "extra", set())
        count = Counter(f for t in fine for f in {form(x) for x in t.draws})
        some = sorted((x for x in some - j.void if 2 * count[form(x)] >= len(fine) or x in dict(j.kind["examples"]) or x in getattr(j, "extra", ())), key=lambda x: (len(x), x))    # odd forms are judged later
        said = [boxed("first.py", dict(code=t.code, draw=0, ask=some), 100)["answers"] for t in fine]
        said = [a if len(a) == len(some) else [None] * len(some) for a in said]
        groups = []
        for t, a in zip(fine, said):
            for g in groups:
                if g[0][1] == a:
                    g.append((t, a))
                    break
            else:
                groups.append([(t, a)])
        groups.sort(key=lambda g: (-len(g), -sum(t.think for t, _ in g)))
        diffs = []
        for g in groups[1:]:
            where = [x for x, a, b in zip(some, groups[0][0][1], g[0][1]) if a != b]
            drawn = Counter(x for t in fine for x in set(t.draws) & set(where))  # a typical difference: an input that many of the programs drew
            most = max(drawn.values(), default=0)
            x = rng.choice([x for x in where if drawn[x] == most])
            i = some.index(x)
            diffs.append((x, groups[0][0][1][i], g[0][1][i]))
        return [[t for t, _ in g] for g in groups], diffs

    def settle(j, x, right):
        """right: the answer that counts for the input x (None: x cannot occur).  Programs that give something else go back."""
        if right is None:
            j.void.add(x)
            return
        j.kind["examples"].append([x, right])
        for t in [t for t in j.talks if t.fine]:
            a = boxed("first.py", dict(code=t.code, draw=0, ask=[x]), 60)["answers"]
            if not a or a[0] != right:
                t.back("The program runs, but for the input %s it gives %s, and the right answer is %s." % (x, (a and a[0]) or "no allowed answer", right))
    turn = 0
    while any(j.state == "open" for j in jobs) and turn < 14:
        turn += 1
        # 1. a new attempt in every talk without a program
        todo = [(j, t) for j in jobs if j.state == "open" for t in j.talks if not t.fine and len(t.tries) < args.attempts]
        out = write([t.prompt(j.kind) for j, t in todo], [t.think for _, t in todo])
        list(pool.map(look, [(j, t, o) for (j, t), o in zip(todo, out)]))
        # 2. groups; differences between the largest group and the others are settled
        open_jobs = [j for j in jobs if j.state == "open"]
        found = list(pool.map(safe(groups_of), open_jobs))
        hands = []
        for j, (groups, diffs) in zip(open_jobs, found):
            if j.state != "open":
                continue
            j.groups.append([len(g) for g in groups])
            more = any(not t.fine and len(t.tries) < args.attempts for t in j.talks)
            if not groups:
                j.state = j.state if more else "no program"
            elif not diffs:
                if sum(t.think for t in groups[0]) >= 2:
                    j.state, j.winner = "agreed", groups[0]
                elif not more:
                    j.state = "no agreement"
            else:
                x, a, b = diffs[0]
                if len(j.asked) < args.person:
                    try:
                        right = str(reference[j.kind["key"]](x))
                    except Exception:
                        right = None
                    j.asked.append(dict(input=x, programs=[a, b], right=right))
                    j.pending = (x, right)
                elif len(j.hands) >= 8:
                    j.state = "no agreement"
                else:
                    hands.append((j, x, a, b))
        texts = write([[dict(role="user", content=by_hand(j.kind, x))] for j, x, _, _ in hands for _ in range(3)], [True] * (3 * len(hands)))
        for n, (j, x, a, b) in enumerate(hands):
            three = texts[3 * n:3 * n + 3]
            votes = [last_answer(o.text) for o in three]
            j.tokens += sum(o.tokens for o in three)
            best, count = Counter(votes).most_common(1)[0]
            j.hands.append(dict(input=x, programs=[a, b], votes=votes))
            none = best is not None and best.lower() == "none"
            if best is None or count < 2 or not none and best not in (a, b):     # not clear: this input is left out, another difference may come
                j.void.add(x)
                j.pending = None
            else:
                j.pending = (x, None if none else best)
        list(pool.map(safe(lambda j: settle(j, *j.pending)), [j for j in open_jobs if getattr(j, "pending", None)]))
        for j in open_jobs:
            j.pending = None
        # 3. odd forms of the winners, then the table
        ready = [j for j in jobs if j.state == "agreed"]
        questions = []
        for j in ready:
            j.out, typical, count = set(), {}, Counter()
            for t in j.winner:
                for x in t.draws:
                    typical.setdefault(form(x), x)
                    count[form(x)] += 1
            shown = {form(x) for x, _ in j.kind["examples"][:3]}
            forms = [f for f, _ in count.most_common() if f not in shown]
            if forms and len(count) <= 40:                                      # letters and digits mixed freely give very many forms; they are left as they are
                j.out |= set(forms[16:])
                questions.append((j, forms[:16], [typical[f] for f in forms[:16]]))
        texts = write([[dict(role="user", content=which_possible(j.kind, xs))] for j, _, xs in questions for _ in range(3)], [True] * (3 * len(questions)))
        for n, (j, forms, xs) in enumerate(questions):
            three = texts[3 * n:3 * n + 3]
            votes = [last_numbers(o.text) for o in three]
            j.tokens += sum(o.tokens for o in three)
            for i, (f, x) in enumerate(zip(forms, xs)):
                yes = [None if v is None else i + 1 in v for v in votes]
                j.votes.append(dict(input=x, votes=["yes" if v else "" if v is None else "no" for v in yes]))
                if yes.count(False) >= 2:
                    j.out.add(f)

        def finish(j):
            draws = [[x for x in t.draws if form(x) not in j.out][:7000] for t in j.winner]
            order = sorted(range(len(j.winner)), key=lambda i: (not j.winner[i].think, i))[:4]
            hidden = j.kind.get("hidden") or []
            codes, draws = [j.winner[i].code for i in order], [d for d in draws if d]
            begin2 = time.time()
            for i in range(min(3, len(codes))):                                 # the first program that can be stored, in this order
                q = boxed("store.py", dict(codes=codes[i:] + codes[:i], draws=draws, ask=[x for x, _ in hidden], only=True), 260, CLOSED + "/compiler")
                r = q if i == 0 or q["status"] == "stored" else r
                if q["status"] == "stored" or time.time() - begin2 > 240:
                    break
            j.result = {k: r.get(k) for k in ("status", "reason", "way", "facts", "table", "seconds", "differences", "compared")}
            j.state = "learned" if r["status"] == "stored" else "not stored"
            if hidden and r["status"] == "stored":
                j.result["right"] = sum(a == b for a, (_, b) in zip(r["answers"], hidden)) / len(hidden)
                j.result["silent"] = sum(a is None for a in r["answers"]) / len(hidden)
        list(pool.map(safe(finish), ready))
        # 4. where the two programs still differ, the model says whether such a text can be an input at all
        questions = [(j, x) for j in ready if j.state == "learned" for x in (j.result["differences"] or [])]
        texts = write([[dict(role="user", content=possible(j.kind, x))] for j, x in questions for _ in range(3)], [True] * (3 * len(questions)))
        for n, (j, x) in enumerate(questions):
            three = texts[3 * n:3 * n + 3]
            votes = [(last_answer(o.text) or "").lower() for o in three]
            j.tokens += sum(o.tokens for o in three)
            j.votes.append(dict(input=x, votes=votes, late=True))
            if votes.count("no") >= 2:
                j.void.add(x)
            else:
                j.state = "open" if turn < 12 and len(j.hands) < 8 else "no agreement"
                j.extra = getattr(j, "extra", set()) | {x}                     # from now on it is one of the inputs on which the programs are compared
        print("turn %d: %d of %d kinds learned, %d open, %.0f s" % (turn, sum(j.state == "learned" for j in jobs), len(jobs), sum(j.state == "open" for j in jobs), time.time() - begin), flush=True)
        with open(args.out, "w") as f:
            for j in jobs:
                f.write(json.dumps(dict(key=j.kind["key"], state=j.state, turn=turn, tokens=j.tokens, groups=j.groups, hands=j.hands, asked=j.asked, votes=j.votes, void=sorted(j.void), examples=j.kind["examples"],
                                        winner=[t.number for t in getattr(j, "winner", [])], result=j.result, tries=[t.tries for t in j.talks])) + "\n")
    learned = [j for j in jobs if j.state == "learned"]
    print("%d kinds, learned %d, of these right %s; tokens for each kind %.0f; %.0f s" % (
        len(jobs), len(learned), sum(j.result.get("right") == 1 for j in learned), sum(j.tokens for j in jobs) / len(jobs), time.time() - begin), flush=True)


if __name__ == "__main__":
    main()

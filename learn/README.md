# The learning step: from a rule in plain words to a table

The public Qwen3-4B is told a rule, with three worked examples, and writes two Python functions for it in six separate conversations: one answers an input, the other draws inputs that can occur. The script compares the functions of all conversations, lets the model settle their differences by working out single inputs by hand, and turns the function that wins into a small table. This is the second version of the learning step, with the settings of the second test (Section 5.1 of the paper).

The table is what the compiler stores as added layers in the model's own file. This folder ends with the table. The compiler is in the folder beside this one; to use a program inside the model you also need the trained rows of the data set (https://doi.org/10.5281/zenodo.25834537).

## Run it
You need one GPU with 24 GB, Linux, `sudo` without a password, Python 3.12 with vLLM 0.16.0 in an environment of its own, numpy for `/usr/bin/python3` (the closed box uses it), and the public model Qwen/Qwen3-4B in a folder.

**The script runs programs that a language model has just written.** It starts them as the user `nobody`, without network, and with limits on time and memory. Use a machine that holds nothing of value.

    python3 learn2.py --model Qwen3-4B --kinds examples.json --out learned.jsonl
    python3 read_table.py learned.jsonl
    python3 read_table.py learned.jsonl tables 43 07 99

The user `nobody` must be able to read this folder. If it cannot (a home folder is often closed), copy the folder, for example to `/srv/learn`, and set `BOX_FOLDER=/srv/learn`. The script checks this at the start.

On 31 December 2026 we tried exactly this folder on a fresh machine with one L4 card (24 GB). All three example rules were learned in about eleven minutes, and the tables answered every hidden input right. `learned_example.jsonl` is the file that came out, so you can use `read_table.py` without a GPU:

    python3 read_table.py learned_example.jsonl shuttle 08:03 24:10

A table knows the form of an input and not its sense: it also answers 24:10, which is no time.

## Your own rule
Add an entry to `examples.json`:

| field | what it says |
|---|---|
| `key`, `title` | a short name, and a title in a few words |
| `rule` | the rule, complete, in plain words |
| `input` | how an input looks: 1 to 15 characters, letters, digits and ( ) : - # |
| `answers` | which answers can occur: a digit, X, yes, no, even, odd, a small letter, or a Roman numeral from I to VI or IX |
| `examples` | three inputs with their answers |
| `hidden` | optional: more inputs with answers, only to count at the end how many the table gets right; the model never sees them |

A rule can fail for three reasons: the functions of the conversations do not agree (`no agreement`), no small table exists (`not stored`: a state machine with at most 15 states, a list of at most 250 inputs, or a table over a few sums), or no conversation gives a program that runs. A table that is stored equals the model's function on the inputs that were compared; whether the function is what you meant, only you can check.

## Files
`learn2.py` the whole step; `page.txt` the page of instructions; `first.py` runs a program of the model for the first time; `store.py` with `layers.py`, `sums.py`, `joins.py`, `watch.py` and `space.py` makes the table; `compiler/lookup_plan.py` is the compiler's own check for tables over sums; `read_table.py` answers inputs with a learned table. `learned.jsonl` holds, for every rule, all program texts of the model with what became of them, the inputs that it worked out by hand, and the table (`result`, field `table`).

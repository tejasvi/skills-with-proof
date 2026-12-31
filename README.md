# skills-with-proof

This folder goes with the paper "A language model that adds skills to its own weights, with proof that nothing else changes"
(https://doi.org/10.5281/zenodo.25834541). In the paper the public model Qwen3-4B writes programs for rules that it is told
in plain words, and a compiler turns each program into added layers of the model's own file, which the model calls with a
special token. We prove in Lean, once for all programs of a limited class, that the output on a text depends only on the text
and the programs that it calls, and that the answer of a called program, if any, is the model's first choice for the next
token. So a new skill changes nothing on a text that does not call it, within the limits below. This folder holds the Lean
sources of that theorem with the official printout of its axioms, the compiler with one example compiled for
Qwen3-4B, and the learning step (`learn/`); everything else is in the data record (https://doi.org/10.5281/zenodo.25834537).

## The shortest check: the general theorem (`lean/`)

`lean/src/VC/Final.lean` states and proves the paper's 11 theorems; its import closure is the 109 modules of `lean/src/` on
top of Mathlib, and it needs none of the model's certificates. From the cloned folder:

```
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
cd lean                    # lean-toolchain: leanprover/lean4:v4.35.0-rc3; Mathlib c55e6e786f49471c72fbddbec5415808896aec1e
lake exe cache get         # Mathlib's compiled files for that commit
lake build VC.Final
lake env lean src/VC/Final.lean > my_VC.Final.txt
cmp axioms/REC_VC.Final.txt my_VC.Final.txt && echo SAME
```

Expected: SAME. `axioms/REC_VC.Final.txt` is the printout of the record build: each of the 11 theorems depends on the axioms
[propext, Classical.choice, Quot.sound] and on nothing else. In the record build the 109 modules compiled in 299 s of wall time
on a 64-core machine, 16 at a time (676 s of module time in all, about 11 minutes on one core once Mathlib's compiled files are
in place). In a test of the last three lines on a fresh copy of the full tree on the same machine, with Mathlib's compiled files
already in place, `lake build VC.Final` took 302 s and its largest process 6.76 GiB. On a fresh copy of exactly this folder, on an 8-core machine with 32 GB and with Mathlib's compiled files again in place, the last three lines gave SAME: `lake build VC.Final` compiled the 109 modules and none of Mathlib's in 270 s, its largest process took 6.73 GiB, and lake left `lake-manifest.json` unchanged. The `lake exe cache get` line was part of neither test.

## The compiler and one example (`compiler/`)

`compiler/` is the compiler for Qwen3-4B as frozen for the paper (`compiler_4b/`), with the model's library
(`library_4b/`, `linking/library_4b/`), the front end that turns a program written in plain Python into tables
(`frontend/`, with its one-page manual `frontend/MANUAL.md`), the tool that builds a file of added layers
(`linking/run_link.py`) and the block checker (`checker/gen_block.py`). It needs Python 3 with numpy and sympy.

`compiler/example/` compiles the manual's example `frontend/examples/vowels.py` (the number of vowels in a word of eight small
letters; the program is `W`, `ALPHABET`, `OTHER`, `START` and the functions `step` and `out`, the rest of the file are its
tests) for Qwen3-4B. From `compiler/`:

```
python3 -I -B frontend/check_program.py frontend/examples/vowels.py
python3 -I -B frontend/frontend.py frontend/examples/vowels.py --out example/vowels_tables.py
( cat example/vowels_tables.py; printf "NAME = 'vowels'\nLETTER = 'VO'\n" ) > example/progs/vowels.py
LINK_COMPILER=compiler_4b python3 -B linking/run_link.py build library_4b/qwen3_4b_v2 linking/library_4b/reading_4b.json linking/library_4b/read_block_4b.json example/progs example/file vowels layer0_lib=linking/library_4b
```

The last command prints:

```
file VO: 6 layers; units per gate layer [25, 110, 10, 3, 9]; build 0.1s
block check: L0 pass, L1 pass, L2 pass, L3 pass, L4 pass, L5 pass
```

`VO` is the program's name in a call (one of `linking/library_4b/NAMES_4B.txt`). `compiler/example/OUTPUT.txt` is the whole
record of the run, and `compiler/example/BLOCKS.sha256` the sha256 of the files it wrote in `example/file/blocks/`: the six
layers (the first is the reading layer) and the marker row. A second run on a fresh copy gave the same files byte for byte.

## The learning step (`learn/`)

`learn/` holds the learning step of the second test: the public Qwen3-4B is told a rule in plain words and writes Python functions for it in six conversations, and a script turns the function that wins into the table that the compiler stores. It needs one GPU with 24 GB, vLLM, and Linux with `sudo`, because it runs programs that a language model has just written; its three example rules take about eleven minutes. It ends with the table: to use a program inside the model you also need the compiler and the trained rows of the data set (https://doi.org/10.5281/zenodo.25834537).

## Building a model file

The model files are not here. The data record (https://doi.org/10.5281/zenodo.25834537) has two archives that unpack into one
folder: `skills-with-proof-proofs.tar.gz` (the proofs, the compiler, the added layers of every model file of the paper and the
scripts that build the files from the public Qwen3-4B, with their checksums) and `skills-with-proof-experiment.tar.gz` (the
learning step, the trained rows and the tests). The README of each archive gives the command lines.

## Limits

The theorem covers texts of at most 4,096 tokens with at least 17 tokens before the first special token, and assumes rules of
the machine's arithmetic that were tested, not proven; one of them fails with PyTorch's default setting, which must be changed
to forbid reduced-precision reductions inside bfloat16 matrix products. A program is computed as written, not as meant: no
proof says whether it does what a person meant. Where a called program gives no answer, the theorem says nothing about the
next token: the model chooses it on its own and can make an answer up.

## Paper, data, licence

- Paper: https://doi.org/10.5281/zenodo.25834541
- Data: https://doi.org/10.5281/zenodo.25834537
- Licence: Apache License 2.0 (`LICENSE`). How to cite: `CITATION.cff`.

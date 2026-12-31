#!/usr/bin/env python3
"""Compile every program of a folder and write compile_results.tsv.

  python3 -I compile_all.py [--programs programs] [--lib library/qwen3_06b] [--out out] [--results compile_results.tsv]
                            [--check-only]

Each program is compiled in its own process (one at a time), so one program cannot change the build of another.
Columns: program, template, W, S or m, layers, heads per layer, gates per layer (units with a nonzero gate row), block check
per layer, uniform bound 1 (W + sum of the largest code values squared, limit 2^19), refusal reason (empty when compiled and
every layer passes), seconds.
"""
import argparse, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
COLS = ['program', 'template', 'W', 'S_or_m', 'layers', 'heads', 'gates', 'block_check', 'bound1', 'lookup', 'refusal', 'seconds']


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--programs', default=os.path.join(ROOT, 'programs'))
    ap.add_argument('--lib', default=os.path.join(ROOT, 'library', 'qwen3_06b'))
    ap.add_argument('--out', default=os.path.join(ROOT, 'out'))
    ap.add_argument('--checker', default=os.path.join(ROOT, 'checker', 'gen_block.py'))
    ap.add_argument('--results', default=os.path.join(ROOT, 'compile_results.tsv'))
    ap.add_argument('--check-only', action='store_true')
    ap.add_argument('--pattern', default=r'^[a-z]\d\d_\w+\.py$', help='file names of programs (helper modules are skipped)')
    ap.add_argument('--only', nargs='*', default=None, help='compile only these program names')
    ap.add_argument('--timeout', type=int, default=600, help='seconds for one program')
    a = ap.parse_args()
    progs = sorted(f for f in os.listdir(a.programs) if re.match(a.pattern, f))
    if a.only:
        progs = [f for f in progs if os.path.splitext(f)[0] in a.only]
    rows = []
    for f in progs:
        cmd = [sys.executable, '-I', '-B', os.path.join(HERE, 'compile.py'), os.path.join(a.programs, f),
               '--lib', a.lib, '--out', a.out, '--checker', a.checker] + (['--check-only'] if a.check_only else [])
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=a.timeout)
            out, err = p.stdout, p.stderr
        except subprocess.TimeoutExpired:
            out, err = '', 'timeout after %d s' % a.timeout
        try:
            rec = json.loads(out.splitlines()[0])
        except (IndexError, ValueError):
            err = (err.strip().splitlines() or ['no output'])[-1]
            rec = {c: '' for c in COLS}
            rec.update(program=os.path.splitext(f)[0], refusal='compiler error: ' + err[:300])
        rows.append(rec)
        print('%-28s %-9s layers %-3s check %-24s %s' % (rec['program'], rec['template'], rec['layers'], rec['block_check'],
                                                          rec['refusal']), flush=True)
    with open(a.results, 'w', encoding='utf-8') as o:
        o.write('\t'.join(COLS) + '\n')
        for r in rows:
            o.write('\t'.join(str(r.get(c, '')).replace('\t', ' ') for c in COLS) + '\n')
    ok = sum(1 for r in rows if not r['refusal'])
    if a.check_only:
        print('%d programs; %d pass the well-formedness and library checks; %d refused' % (len(rows), ok, len(rows) - ok))
    else:
        print('%d programs; %d compiled with every layer passing; %d refused' % (len(rows), ok, len(rows) - ok))


if __name__ == '__main__':
    main()

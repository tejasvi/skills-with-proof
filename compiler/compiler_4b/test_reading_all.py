"""Builds the reading layer (layer 0: attention and renormalisation units) of every program and runs the unchanged block checker on
each layer-0 file.  Writes one JSON line per program and a summary.

  python3 test_reading_all.py PROGRAM_DIR LIB_DIR CHECKER OUT_DIR [NAME ...]
"""
import glob
import json
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import reading as RD      # noqa: E402
import kit                # noqa: E402


def main():
    pdir, lib_dir, checker, out_dir = sys.argv[1:5]
    names = sys.argv[5:]
    os.makedirs(out_dir, exist_ok=True)
    paths = sorted(glob.glob(os.path.join(pdir, '*.py')))
    paths = [p for p in paths if os.path.basename(p) != 'proglib.py' and (not names or os.path.basename(p)[:-3] in names)]
    results = []
    for path in paths:
        name = os.path.basename(path)[:-3]
        t0 = time.time()
        row = {'program': name}
        try:
            prog, lib = RD.load(path, lib_dir)
            if 'W' not in prog or 'CLASSES' not in prog:
                continue
            R = RD.reading(prog, lib)
            row.update(R['report'])
            blk = RD.layer0_block(R, lib_dir)
            bpath = os.path.join(out_dir, name + '_layer0.json')
            kit.write_json(blk, bpath)
            p = subprocess.run([sys.executable, '-I', checker, '--block', bpath, '--cert', os.path.join(lib_dir, 'cert'),
                                '--name', 'Qwen3_06B'], capture_output=True, text=True)
            last = (p.stdout.strip().splitlines() or [''])[-1]
            row['checker'] = last
            row['checker_margins'] = [ln for ln in p.stdout.splitlines() if ln.startswith('smallest margins')]
            row['ok'] = last.startswith('BLOCK PASSES')
        except RD.Refused as e:
            row['refused'] = str(e)
            row['ok'] = False
        row['seconds'] = round(time.time() - t0, 1)
        results.append(row)
        print(json.dumps(row), flush=True)
    ok = sum(1 for r in results if r['ok'])
    print('SUMMARY %d of %d reading layers built and passed the block checker' % (ok, len(results)))
    json.dump(results, open(os.path.join(out_dir, 'reading_all.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()

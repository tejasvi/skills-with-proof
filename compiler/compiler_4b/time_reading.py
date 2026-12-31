"""Times reading.reading for every program (the reading layer alone, as the driver calls it), in whatever Python runs this file.

  python3 time_reading.py PROGRAM_DIR LIB_DIR [NAME ...]
"""
import glob
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import reading as RD      # noqa: E402


def main():
    pdir, lib_dir = sys.argv[1], sys.argv[2]
    names = sys.argv[3:]
    total = 0.0
    worst = (0.0, '')
    for path in sorted(glob.glob(os.path.join(pdir, '*.py'))):
        name = os.path.basename(path)[:-3]
        if names and name not in names:
            continue
        prog, lib = RD.load(path, lib_dir)
        if 'W' not in prog or 'CLASSES' not in prog:
            continue
        t0 = time.time()
        try:
            RD.reading(prog, lib)
            status = 'ok'
        except RD.Refused as e:
            status = 'refused: %s' % e
        dt = time.time() - t0
        total += dt
        worst = max(worst, (dt, name))
        print('%-26s %6.2f s  %s' % (name, dt, status), flush=True)
    print('total %.1f s; slowest %s %.2f s' % (total, worst[1], worst[0]))


if __name__ == '__main__':
    main()

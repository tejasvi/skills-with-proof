"""The planted-fault self-test of check_file_bounds.py for a file whose first gate layer is empty.

  python3 -I -B bounds_plants_first_nonempty.py LIBRARY_DIR READING_JSON BLOCKS_DIR PROGRAMS_DIR NAMES

check_file_bounds.py (frozen) puts its planted faults "separator read" and "weak veto" into a unit of the reading's first
gate layer (reading['first_layer']). In a file built at a fixed depth that layer can be empty (no program needs all the
gate layers), and the self-test stops with "min() iterable argument is empty". This script loads the file exactly as
check_file_bounds.main() does, runs the same checks() function, unchanged and with the same reading, on the real blocks,
and then on copies with each planted fault. The faults are the same mutations as in checks() ("separator read": the
first unit's gate row reads the lowest separator column with weight 1; "weak veto": the unit with the largest gate row
has its name and constant weights divided by 4), applied in the first gate layer that has units; "big codes" is passed
to checks() as it is (it does not touch a layer). Each fault must make its check fail.

Version 1 of this script set first_layer to that layer instead; check 1 then takes the empty layer as layer 0 and fails
on the real file, so that version's result for check 1 says nothing (kept in bounds_plants_v1.txt on the worker).
"""
import copy, json, os, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LINKING = os.path.dirname(HERE)
sys.path.insert(0, LINKING)
import check_file_bounds as cfb


def main():
    lib_dir, reading_json, blocks_dir, prog_dir, names_arg = sys.argv[1:6]
    sys.path.insert(0, prog_dir)
    lib = cfb.driver.load_library(lib_dir)
    model = cfb.kit.Model(os.path.join(lib_dir, 'cert'))
    reading = json.load(open(reading_json))
    rd_path = os.path.join(lib_dir, 'read_layer.json')
    rd = json.load(open(rd_path)) if os.path.exists(rd_path) else None
    progs = [cfb.driver.load_program(os.path.join(prog_dir, n + '.py')) for n in names_arg.split(',')]
    writer_layer = None
    sp = os.path.join(os.path.dirname(os.path.abspath(blocks_dir)), 'file_summary.json')
    if os.path.exists(sp):
        fs = json.load(open(sp))
        if str(fs.get('placement', '')).startswith('fixed depth'):
            writer_layer = int(fs['writer_layer'])
        if fs.get('layer0_lib'):
            rd = json.load(open(os.path.join(cfb.ROOT, fs['layer0_lib'], 'read_layer.json')))
    if rd is None:
        raise SystemExit('no read_layer.json')
    F = cfb.gates_link.build_file(progs, lib, reading, model, writer_layer)
    files = sorted(f for f in os.listdir(blocks_dir) if f.startswith('layer_') and f.endswith('.json'))
    blocks = {int(f[6:8]): cfb.load_block(os.path.join(blocks_dir, f)) for f in files}
    eps = Fraction(model.manifest.get('eps', '1/1000000'))
    first = int(reading['first_layer'])
    L2 = [L for L in sorted(blocks) if L >= first and blocks[L]['units']][0]
    print('first gate layer of the reading %d (%d units); first gate layer with units %d (%d units)'
          % (first, len(blocks[first]['units']), L2, len(blocks[L2]['units'])))
    good = True
    for n, ok, d in cfb.checks(blocks, F, reading, rd, lib, model.veto, eps=eps):
        print('%s: %s; %s' % (n, 'pass' if ok else 'FAIL', d))
        good = good and ok
    # the same three lines as in checks()
    const = int(F['summary']['constant_column'])
    names = {int(c) for k, c in reading['codes']['1']['cols'].items() if k.startswith(('letter_', 'name_'))}
    sep = {int(c) for c in reading['columns'].get('separator', [])}
    b1 = copy.deepcopy(blocks)
    u0 = b1[L2]['units'][min(b1[L2]['units'])]
    u0['gate'][min(sep)] = Fraction(1)
    b2 = copy.deepcopy(blocks)
    big = max(b2[L2]['units'].values(), key=lambda v: sum(abs(x) for x in v['gate'].values()))
    nb = [c for c in big['gate'] if c in names][0]
    big['gate'][nb] = big['gate'][nb] / 4
    big['gate'][const] = big['gate'][const] / 4
    for fault, which, bl, plant in (('separator read', '1 columns', b1, None), ('weak veto', '2 veto and exact sums', b2, None),
                                    ('big codes', '3 RMSNorm budget', blocks, 'big codes')):
        r = dict((n, ok) for n, ok, _ in cfb.checks(bl, F, reading, rd, lib, model.veto, plant=plant, eps=eps))
        seen = not r[which]
        print('planted fault "%s"%s: check %s %s' % (fault, '' if plant else ' (in layer %d)' % L2, which,
              'fails, as it must' if seen else 'PASSES (the check is blind)'))
        good = good and seen
    print('all checks pass and every planted fault is caught' if good else 'NOT all')
    return 0 if good else 1


if __name__ == '__main__':
    sys.exit(main())

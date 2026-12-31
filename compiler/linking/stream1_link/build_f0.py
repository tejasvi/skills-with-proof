"""F(0) of a stream: the linked file of no program (the reading layer with its names, every added layer up to the fixed writer
layer present and empty, the marker row), written as run_link.py build writes a file.

  python3 -B build_f0.py LIBRARY_DIR READING_JSON LAYER0_JSON OUT_DIR layers=N layer0_lib=DIR

Version 2. run_link.py (frozen) splits its program names on commas and cannot take an empty list, and gates_link.build_file
(frozen) refuses a list without programs ("no program of the file could be built"; version 1 of this script called it and
stopped there). With the 4B reading the constant column is the reading's own (its unit stands in layer 0), so a file without
programs adds no unit at all: this script writes layer 0 from LAYER0_JSON and the marker row as run_link.build does (the same
kit.Stack, set_marker_row and load_layer), creates every layer up to the writer layer empty (Stack.layer), writes the same
block and summary files (the summary has the fields gates_link.build_file writes, for no program), and runs the block checker
on every layer. check_file_bounds.py does not apply (its checks() needs at least one program). What F(0) holds besides its
empty gate layers, layer 0 and the marker row, is byte-identical in every file of the stream and checked there; and
check_removal.py F0_DIR F_LAST_DIR <every letter of F(last)> shows that F(0) is F(last) with every program removed, byte for
byte.
"""
import json, os, sys, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LINKING = os.path.dirname(HERE)
sys.path.insert(0, LINKING)
import run_link as rl


def main():
    lib_dir, reading_json, layer0_json, out_dir = sys.argv[1:5]
    extra = sys.argv[5:]
    w = next((x for x in extra if x.startswith('layers=')), None)
    layer0_lib = next((x[11:] for x in extra if x.startswith('layer0_lib=')), None)
    writer_layer = int(w[7:]) - 1
    driver, kit = rl.driver, rl.kit
    cert = os.path.join(lib_dir, 'cert')
    model = kit.Model(cert)
    reading = json.load(open(reading_json))
    if reading.get('constant_column') is None:
        raise SystemExit('this reading has no constant column of its own: a file without programs would need the linker\'s '
                         'constant unit in layer 0')
    first = int(reading['first_layer'])
    t0 = time.time()
    st = kit.Stack(model)
    mr = reading['marker_row']
    row = [0] * model.d
    if isinstance(mr, dict):
        for c, v in mr.items():
            row[int(c)] = kit.bits(Fraction(int(v[0]), int(v[1])))
    else:
        row = [int(b) for b in mr]
    st.set_marker_row(row, int(reading['anchor']))
    rl.load_layer(st.layer(0), json.load(open(layer0_json)))
    st.layer(writer_layer)                      # every layer up to the writer layer exists, empty
    od = os.path.join(out_dir, 'blocks')
    os.makedirs(od, exist_ok=True)
    files = []
    for i, Bk in enumerate(st.blocks()):
        f = os.path.join(od, 'layer_%02d.json' % i)
        kit.write_json(Bk, f)
        files.append(f)
    kit.write_json({'token': model.marker, 'bits': st.marker_row}, os.path.join(od, 'marker_row.json'))
    s = {'programs': [], 'layers': writer_layer + 1, 'units_per_layer': {L: 0 for L in range(first, writer_layer + 1)},
         'layer0_units_added': 0, 'constant_column': int(reading['constant_column']['column']), 'constant_from_reading': True,
         'placement': 'fixed depth (writer layer %d, fixed in advance), incremental in the order of the program list' % writer_layer,
         'writer_layer': writer_layer, 'refused': {}, 'per_program': {}, 'columns_shared_between_programs': True,
         'distinct_code_columns': 0, 'names': ''}
    s['built_from'] = {'reading': rl.sha256(reading_json), 'layer0': rl.sha256(layer0_json)}
    if layer0_lib:
        s['layer0_lib'] = os.path.relpath(os.path.abspath(layer0_lib), rl.ROOT)
        s['built_from']['layer0_lib'] = rl.sha256(os.path.join(layer0_lib, 'read_layer.json'))
    s['layer0_model'] = rl.layer0_module(reading)
    json.dump(s, open(os.path.join(out_dir, 'file_summary.json'), 'w'), indent=1, default=str)
    print('file (no program): %d layers; units per gate layer %s; written in %.1fs' % (
        s['layers'], [s['units_per_layer'][L] for L in sorted(s['units_per_layer'])], time.time() - t0), flush=True)
    checker = os.path.join(rl.ROOT, 'checker', 'gen_block.py')
    checks = [driver.run_checker(checker, cert, model.name, f) for f in files]
    print('block check: %s' % ', '.join('L%d %s' % (i, 'pass' if c[0] else 'FAIL ' + c[1]) for i, c in enumerate(checks)),
          flush=True)
    good = all(c[0] for c in checks)
    print('all block checks pass' if good else 'NOT all block checks pass')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()

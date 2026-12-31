"""F(0) of a stream: the linked file of no program (the reading layer with its names, every added layer up to the fixed writer
layer present and empty, the marker row), written exactly as run_link.py build writes a file, and its checks.

  python3 -B build_f0_s3.py LIBRARY_DIR READING_JSON LAYER0_JSON OUT_DIR layers=N layer0_lib=DIR

This is linking/stream1_link/build_f0.py (sha256 92c4abe0...) with one change. That script calls gates_link.build_file([], ...),
and the frozen build_file refuses an empty program list before it assembles any layer ("no program of the file could be
built: {}", gates_link.py, after the loop over the programs). Here the empty file is made by build_file's own preamble,
repeated without change for no program: the first gate layer, the marker row (1 at the anchor, 0 elsewhere) or the anchors of
gates.marker_anchors, the code scale of the reading, the reading's constant column (2^-14, veto 0, not an anchor, not a code
column); then the summary build_file writes at a fixed depth, with no program (programs [], per_program {}, refused {},
0 units in every gate layer) and no layer units. Only a reading with its own constant column is handled (the 4B reading has
one); otherwise the script stops. Everything after that is build_f0.py unchanged: the same Stack, marker row, layer 0, every
layer up to the writer layer, the same block and summary files, the block checker on every layer, check_file_bounds.checks()
unchanged on the written blocks and the planted fault "big codes". The removal check check_removal.py F0_DIR F_LAST_DIR
<every letter of F(last)> then shows that this F(0) is F(last) with every program removed, byte for byte.
"""
import json, os, sys, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
LINKING = os.path.dirname(HERE)
sys.path.insert(0, LINKING)
import run_link as rl
import check_file_bounds as cfb


def empty_file(gates_link, lib, reading, m, writer_layer):
    """build_file(progs=[], lib, reading, m, writer_layer) as the frozen gates_link would return it if it took an empty list"""
    gates, Refused = gates_link.gates, gates_link.Refused
    first = int(reading['first_layer'])
    if hasattr(gates, 'marker_anchors'):
        anchor, anchors = gates.marker_anchors(reading, m)
    else:
        mr = reading['marker_row']
        row = [0] * m.d
        if isinstance(mr, dict):
            for c, v in mr.items():
                row[int(c)] = Fraction(int(v[0]), int(v[1]))
        else:
            row = [rl.kit.value(b) for b in mr]
        if row[int(reading['anchor'])] != 1 or any(row[c] for c in range(m.d) if c != int(reading['anchor'])):
            raise Refused('the marker row must hold 1 at the anchor and 0 elsewhere (the gates read the anchor as 32)')
        anchor = int(reading['anchor'])
        anchors = [anchor]
    for e in reading['codes'].values():
        if int(e['exp']) != gates.CODE_EXP:
            raise Refused('reading codes at scale 2^%s; the gates expect 2^%d' % (e['exp'], gates.CODE_EXP))
    if reading.get('constant_column') is None:
        raise SystemExit('this script handles a reading with its own constant column only')
    cc = reading['constant_column']
    const_col = int(cc['column'])
    if Fraction(int(cc['value'][0]), int(cc['value'][1])) != Fraction(2) ** gates.CODE_EXP:
        raise Refused('the reading\'s constant column holds %s, not 2^%d' % (cc['value'], gates.CODE_EXP))
    if m.veto[const_col] != 0 or const_col in anchors or const_col in {
            int(c) for e in reading['codes'].values() for c in e['cols'].values()}:
        raise Refused('the reading\'s constant column %d is a code column, the anchor or has a veto entry' % const_col)
    L_total = int(writer_layer)
    if L_total < first:
        raise Refused('writer layer %d lies before the first gate layer %d' % (L_total, first))
    summary = {'programs': [],
               'layers': L_total + 1, 'units_per_layer': {L: 0 for L in range(first, L_total + 1)},
               'layer0_units_added': 0, 'constant_column': const_col,
               'constant_from_reading': True,
               'placement': 'fixed depth (writer layer %d, fixed in advance), incremental in the order of the program list'
                            % L_total,
               'writer_layer': L_total,
               'refused': {},
               'per_program': {},
               'columns_shared_between_programs': True,
               'distinct_code_columns': 0}
    kc = lib.get('kernel_certified') or {}
    if kc.get('development'):
        summary['development_build'] = '%s (%s, sha256 %s)' % (kc['note'], kc['file'], kc['sha256'])
    return {'layers': [], 'summary': summary, 'columns': {}}


def main():
    lib_dir, reading_json, layer0_json, out_dir = sys.argv[1:5]
    extra = sys.argv[5:]
    w = next((x for x in extra if x.startswith('layers=')), None)
    layer0_lib = next((x[11:] for x in extra if x.startswith('layer0_lib=')), None)
    writer_layer = int(w[7:]) - 1
    driver, gates_link, kit = rl.driver, rl.gates_link, rl.kit
    lib = driver.load_library(lib_dir)
    cert = os.path.join(lib_dir, 'cert')
    model = kit.Model(cert)
    reading = json.load(open(reading_json))
    t0 = time.time()
    F = empty_file(gates_link, lib, reading, model, writer_layer)
    s = F['summary']
    print('file (no program): %d layers; units per gate layer %s; build %.1fs' % (
        s['layers'], [s['units_per_layer'][L] for L in sorted(s['units_per_layer'])], time.time() - t0), flush=True)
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
    for lay in F['layers']:
        driver.apply_units(st.layer(int(lay['layer'])), lay['units'], None, 'gates')
    st.layer(int(s['layers']) - 1)
    od = os.path.join(out_dir, 'blocks')
    os.makedirs(od, exist_ok=True)
    files = []
    for i, Bk in enumerate(st.blocks()):
        f = os.path.join(od, 'layer_%02d.json' % i)
        kit.write_json(Bk, f)
        files.append(f)
    kit.write_json({'token': model.marker, 'bits': st.marker_row}, os.path.join(od, 'marker_row.json'))
    s = dict(s)
    s['names'] = ''
    s['built_from'] = {'reading': rl.sha256(reading_json), 'layer0': rl.sha256(layer0_json)}
    if layer0_lib:
        s['layer0_lib'] = os.path.relpath(os.path.abspath(layer0_lib), rl.ROOT)
        s['built_from']['layer0_lib'] = rl.sha256(os.path.join(layer0_lib, 'read_layer.json'))
    s['layer0_model'] = rl.layer0_module(reading)
    json.dump(s, open(os.path.join(out_dir, 'file_summary.json'), 'w'), indent=1, default=str)
    checker = os.path.join(rl.ROOT, 'checker', 'gen_block.py')
    checks = [driver.run_checker(checker, cert, model.name, f) for f in files]
    print('block check: %s' % ', '.join('L%d %s' % (i, 'pass' if c[0] else 'FAIL ' + c[1]) for i, c in enumerate(checks)),
          flush=True)
    good = all(c[0] for c in checks)
    # check_file_bounds, unchanged, on the written blocks (the same loading as its main(), with no program)
    rd = json.load(open(os.path.join(rl.ROOT, s['layer0_lib'], 'read_layer.json'))) if s.get('layer0_lib') else None
    blocks = {int(f[6:8]): cfb.load_block(os.path.join(od, f)) for f in sorted(os.listdir(od))
              if f.startswith('layer_') and f.endswith('.json')}
    eps = Fraction(model.manifest.get('eps', '1/1000000'))
    Fb = empty_file(cfb.gates_link, lib, reading, model, writer_layer)
    if not Fb['layers']:
        # the frozen checks() takes the last gate layer as the largest layer that has units (max over F['layers']), so
        # it cannot run on a file with no unit at all (the 4B reading has its own constant column: no layer-0 unit either)
        print('check_file_bounds.checks(): not applicable, F(0) has no unit in any layer (checks() reads its gate layers '
              'from the units, and its planted faults change units); F(0) is checked by the block checker above and by '
              'check_removal.py F0 F(last) <every letter>: F(last) with every program removed, byte for byte', flush=True)
        print('block checks pass' if good else 'NOT all block checks pass')
        sys.exit(0 if good else 1)
    for name, ok, detail in cfb.checks(blocks, Fb, reading, rd, lib, model.veto, eps=eps):
        print('%s: %s; %s' % (name, 'pass' if ok else 'FAIL', detail), flush=True)
        good = good and ok
    r = dict((n, ok) for n, ok, _ in cfb.checks(blocks, Fb, reading, rd, lib, model.veto, plant='big codes', eps=eps))
    seen = not r['3 RMSNorm budget']
    print('planted fault "big codes": check 3 RMSNorm budget %s; the planted faults "separator read" and "weak veto" change a '
          'unit of the first gate layer, and F(0) has no unit in any gate layer' % ('fails, as it must' if seen else
                                                                                   'PASSES (the check is blind)'), flush=True)
    good = good and seen
    print('all checks pass' if good else 'NOT all checks pass')
    sys.exit(0 if good else 1)


if __name__ == '__main__':
    main()

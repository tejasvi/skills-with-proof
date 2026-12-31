#!/usr/bin/env python3
"""The compiler: a program file -> added layers for one certified model.

  python3 -I compile.py PROGRAM.py [--lib library/qwen3_06b] [--out out] [--checker checker/gen_block.py] [--check-only]

Reads the program (its tables are the only per-program input), checks that it is well formed and fits the model's library,
builds the layers with the fixed templates, writes out/NAME/ (layer files in the block format, version 1; the marker row;
MANIFEST.txt) and runs the block checker, unchanged, on every added layer. A program that does not fit is refused with a
stated reason; nothing is tuned per program.
"""
import argparse, hashlib, importlib, inspect, json, os, runpy, subprocess, sys, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import kit
import lookup_plan

MAX_W, MAX_S, MAX_M, MAX_LAYERS = 16, 16, 10, 10
READING_MODULE = os.environ.get('COMPILER_READING', 'reading')
GATES_MODULE = os.environ.get('COMPILER_GATES', 'gates')


class Refused(Exception):
    """the program does not fit; the message is the stated reason"""


def sha256_file(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


# ------------------------------------------------------------------------------------------------ the program
def load_program(path):
    ns = runpy.run_path(path, run_name='program')
    prog = {k: v for k, v in ns.items() if not k.startswith('__')}
    prog['NAME'] = prog.get('NAME') or os.path.splitext(os.path.basename(path))[0]
    prog['_path'] = path
    return prog


def place_map(prog, key, W):
    """a per-place table as {p: entry} for p = 1..W (dict keyed by place)"""
    t = prog.get(key)
    if not isinstance(t, dict) or sorted(t) != list(range(1, W + 1)):
        raise Refused('%s must be a dict with one entry for each place 1..%d' % (key, W))
    return t


def validate(prog, lib):
    """the finite check that the program is well formed and fits the library; returns facts used by the build"""
    W = prog.get('W')
    if not isinstance(W, int) or W < 1:
        raise Refused('W must be a positive whole number')
    if W > MAX_W:
        raise Refused('W = %d places; the reading layer reads at most %d' % (W, MAX_W))
    tpl = prog.get('TEMPLATE')
    if tpl not in ('automaton', 'sums'):
        raise Refused('unknown template %r (automaton or sums)' % (tpl,))
    classes = place_map(prog, 'CLASSES', W)
    known = lib['classes']
    for p in range(1, W + 1):
        if not classes[p]:
            raise Refused('no class allowed at place %d' % p)
        for k in classes[p]:
            if k not in known:
                raise Refused('class %r (place %d) is not in the class library' % (k, p))
    info = {'W': W, 'template': tpl, 'classes': {p: list(classes[p]) for p in range(1, W + 1)}}

    if tpl == 'automaton':
        S, START, DELTA, OUT = prog.get('S'), prog.get('START'), prog.get('DELTA'), prog.get('OUT')
        if not isinstance(S, int) or not 1 <= S <= MAX_S:
            raise Refused('S = %r states; at most %d' % (S, MAX_S))
        if not isinstance(START, int) or not 0 <= START < S:
            raise Refused('START must be a state 0..S-1')
        DELTA = place_map(prog, 'DELTA', W)
        for p in range(1, W + 1):
            if len(DELTA[p]) != S:
                raise Refused('DELTA[%d] must have one entry for each of the %d states' % (p, S))
            for s in range(S):
                row = DELTA[p][s]
                for k in classes[p]:
                    if k not in row:
                        raise Refused('DELTA[%d][%d] has no entry for class %r' % (p, s, k))
                    if not isinstance(row[k], int) or not 0 <= row[k] < S:
                        raise Refused('DELTA[%d][%d][%r] = %r is not a state' % (p, s, k, row[k]))
        if OUT is None or len(OUT) != S:
            raise Refused('OUT must give a label (or None) for each of the %d states' % S)
        # states reachable when the places are read from the farthest (p = W) to the nearest (p = 1)
        reach = {START}
        for p in range(W, 0, -1):
            reach = {DELTA[p][s][k] for s in reach for k in classes[p]}
        labels = sorted({OUT[s] for s in reach if OUT[s] is not None})
        none_ends = sorted(s for s in reach if OUT[s] is None)
        info.update(S=S, reachable_end_states=sorted(reach), labels=labels, end_states_without_answer=none_ends)
    else:
        VALUES, LOOKUP = place_map(prog, 'VALUES', W), prog.get('LOOKUP')
        m = None
        for p in range(1, W + 1):
            for k in classes[p]:
                if k not in VALUES[p]:
                    raise Refused('VALUES[%d] has no entry for class %r' % (p, k))
                v = VALUES[p][k]
                if not isinstance(v, (list, tuple)) or not all(isinstance(x, int) for x in v):
                    raise Refused('VALUES[%d][%r] must be a list of whole numbers' % (p, k))
                m = len(v) if m is None else m
                if len(v) != m:
                    raise Refused('VALUES[%d][%r] has %d sums, others %d' % (p, k, len(v), m))
        if not 1 <= m <= MAX_M:
            raise Refused('%d sums; at most %d' % (m, MAX_M))
        lo = [sum(min(VALUES[p][k][j] for k in classes[p]) for p in range(1, W + 1)) for j in range(m)]
        hi = [sum(max(VALUES[p][k][j] for k in classes[p]) for p in range(1, W + 1)) for j in range(m)]
        # the fixed lookup rule (reachable tuples, classes per sum, staged mixed-radix joins of at most 256 values)
        try:
            labels = set()
            for s in lookup_plan.reachable(W, classes, VALUES)[1]:
                lab = LOOKUP(s)
                if lab is not None:
                    labels.add(lab)
            pl = lookup_plan.plan(W, classes, VALUES, LOOKUP)
        except lookup_plan.PlanRefused as e:
            ans = lib['answers']['labels']
            nohead = sorted(l for l in labels if l not in ans or not ans[l]['certified'])
            raise Refused('lookup: %s%s' % (e, '; its answers %s also have no certified head' % ', '.join(nohead) if nohead else ''))
        info.update(m=m, ranges=list(zip(lo, hi)), reachable_sums=pl['reachable_tuples'], labels=sorted(labels),
                    lookup=lookup_plan.describe(pl), lookup_plan=lookup_plan.counts(pl))
        prog['_LOOKUP_PLAN'] = pl           # the full plan (maps) for the gate templates, which must build exactly these stages

    answers = lib['answers']['labels']
    for lab in info['labels']:
        if lab not in answers:
            raise Refused('answer label %r is not in the answer library' % lab)
        if not answers[lab]['certified'] and 'kernel_certified' in lib:
            kc = lib['kernel_certified']
            raise Refused('answer label %r: answer token %s not kernel-certified (%s)' % (
                lab, answers[lab]['token'], 'no file %s beside the library folder' % KERNEL_CERTIFIED_4B if not kc['file'] else
                'not listed in %s, sha256 %s' % (kc['file'], kc['sha256'])))
        if not answers[lab]['certified']:
            raise Refused('answer label %r (token %s) has no certified answer head' % (lab, answers[lab]['token']))
    return info


# ------------------------------------------------------------------------------------------------ the library
KERNEL_CERTIFIED_4B = 'kernel_certified_4b.txt'
DEV_ENV = 'COMPILER_DEV_CERTIFIED'
DEV_NOTE = 'DEVELOPMENT BUILD, answers not kernel-checked'


def _token_list(path):
    ok = set()
    for line in open(path, encoding='utf-8'):
        line = line.split('#', 1)[0].strip()
        if line:
            ok.add(int(line.split()[0]))
    return sorted(ok)


def kernel_certified(lib_dir):
    """Qwen3-4B: the certification is a separate input, not part of the library: the file kernel_certified_4b.txt BESIDE the
    library folder (in its parent folder, e.g. library_4b/ for library_4b/qwen3_4b_v2) lists the answer tokens whose head
    certificates the Lean kernel has checked (one token id per line; text after # is ignored). The library folder itself
    never changes. Returns {file, sha256, tokens}; without the file no token is certified.
    Development option, for simulator runs before that list exists: the environment variable COMPILER_DEV_CERTIFIED names a
    DEV list file of the same form; then kernel_certified_4b.txt is never read, and every manifest and file summary of the
    build says DEVELOPMENT BUILD, answers not kernel-checked (such builds are never frozen or counted)."""
    dev = os.environ.get(DEV_ENV)
    if dev:
        return {'file': 'DEV list ' + os.path.basename(dev), 'sha256': sha256_file(dev), 'tokens': _token_list(dev),
                'development': True, 'note': DEV_NOTE}
    path = os.path.join(os.path.dirname(os.path.abspath(lib_dir)), KERNEL_CERTIFIED_4B)
    if not os.path.exists(path):
        return {'file': None, 'sha256': None, 'tokens': []}
    return {'file': KERNEL_CERTIFIED_4B, 'sha256': sha256_file(path), 'tokens': _token_list(path)}


def load_library(lib_dir):
    lib = {'dir': lib_dir}
    lib['answers'] = json.load(open(os.path.join(lib_dir, 'answers.json'), encoding='utf-8'))
    if lib['answers'].get('model') == 'Qwen/Qwen3-4B':
        # the certified flags of a Qwen3-4B library are not used: a label counts as certified exactly when its token is
        # listed in kernel_certified_4b.txt (kernel_certified)
        lib['kernel_certified'] = kernel_certified(lib_dir)
        ok = set(lib['kernel_certified']['tokens'])
        for e in lib['answers']['labels'].values():
            e['certified'] = e.get('token') is not None and int(e['token']) in ok
    cpath = os.environ.get('COMPILER_CLASSES') or os.path.join(lib_dir, 'classes.json')
    lib['classes'] = json.load(open(cpath, encoding='utf-8'))['classes'] if os.path.exists(cpath) else {}
    lib['u'] = {}
    for lab, e in lib['answers']['labels'].items():
        if e.get('certified'):
            t = e['token']
            if t not in lib['u']:
                path = os.path.join(lib_dir, e['u_file'])
                assert sha256_file(path) == e['u_sha256'], path
                lib['u'][t] = json.load(open(path))['u']
    return lib


# ------------------------------------------------------------------------------------------------ units -> rows
def exact(v, where):
    """an exact value given as [num, den] (den a power of two) -> bf16 bits; refuses anything else
    (plain whole numbers are refused here: in the block format they would be bit patterns)"""
    if isinstance(v, (list, tuple)) and len(v) == 2 and all(isinstance(x, int) and not isinstance(x, bool) for x in v):
        n, d = v
        if d <= 0 or d & (d - 1):
            raise Refused('%s: denominator %d is not a power of two' % (where, d))
        x = Fraction(n, d)
    else:
        raise Refused('%s: value %r is not [num, den]' % (where, v))
    try:
        return kit.bits(x)
    except ValueError as e:
        raise Refused('%s: %s' % (where, e))


def apply_units(layer, units, veto_exp, owner):
    """MLP units {gate: {col: val}, up: {col: val}, down: {channel: val}[, veto_exp: k]} -> rows g, u, dn of the layer.
    Units are numbered in order after the units already in the layer."""
    idx = layer.take_units(len(units), owner)
    for j, un in zip(idx, units):
        k = un.get('veto_exp', veto_exp)
        gate = {int(c): exact(v, '%s layer %d unit %d gate column %s' % (owner, layer.index, j, c)) for c, v in un.get('gate', {}).items()}
        up = {int(c): exact(v, '%s layer %d unit %d up column %s' % (owner, layer.index, j, c)) for c, v in un.get('up', {}).items()}
        if any(gate.values()) or k is not None:
            if k is None:
                raise Refused('%s layer %d unit %d: a nonzero gate row needs a veto part' % (owner, layer.index, j))
            try:
                layer.set_row('g', j, gate, veto_exp=k, owner=owner)
            except ValueError as e:
                raise Refused(str(e))
        if any(up.values()):
            layer.set_row('u', j, up, owner=owner)
        for c, v in un.get('down', {}).items():
            b = exact(v, '%s layer %d unit %d down channel %s' % (owner, layer.index, j, c))
            if b:
                layer.add_to_row('dn', int(c), {j: b}, owner=owner)
    return idx


# ------------------------------------------------------------------------------------------------ build and check
def _own_folder_first():
    """this compiler's folder at the front of the module path (the library's features module, which the reading template
    imports, puts the frozen compiler's folder there, and a template imported after it would come from that folder)"""
    while HERE in sys.path:
        sys.path.remove(HERE)
    sys.path.insert(0, HERE)


def template_modules():
    """the reading template and the gate templates, imported from this compiler's own folder (checked for the default
    names, so that no module of another compiler version is used)"""
    mods = {}
    for what, name in (('gate templates', GATES_MODULE), ('reading template', READING_MODULE)):
        _own_folder_first()
        try:
            mods[what] = importlib.import_module(name)
        except ImportError as e:
            raise Refused('%s %s not available (%s)' % (what, name, e))
    _own_folder_first()
    for what, name, default in (('gate templates', GATES_MODULE, 'gates'), ('reading template', READING_MODULE, 'reading')):
        where = os.path.dirname(os.path.abspath(mods[what].__file__))
        if name == default and where != HERE:
            raise Refused('%s %s imported from %s, not from this compiler\'s folder' % (what, name, where))
    return [mods['reading template'], mods['gate templates']]


def build(prog, info, model, lib):
    """read_requests(program, library) -> the columns the gates want the reading layer to write (optional);
    reading(program, library, requests) -> marker row, anchor, the attention rows of layer 0, read columns;
    build(program, library, reading) -> layers of MLP units (layer 0 = the reading layer) and their column map."""
    R, G = template_modules()

    def call(what, f, *args):
        """a template's own refusal (an exception class named Refused) becomes the program's stated reason"""
        try:
            return f(*args)
        except Exception as e:
            if type(e).__name__ == 'Refused':
                raise Refused('%s: %s' % (what, e))
            raise

    requests = call('gates', G.read_requests, prog, lib) if hasattr(G, 'read_requests') else None
    if len(inspect.signature(R.reading).parameters) >= 3:
        reading = call('reading', R.reading, prog, lib, requests)
    elif requests is not None:
        raise Refused('the gate templates ask for read columns, but the reading template takes no requests')
    else:
        reading = call('reading', R.reading, prog, lib)
    gates = call('gates', G.build, prog, lib, reading)
    st = kit.Stack(model)
    mr = reading['marker_row']
    if isinstance(mr, dict):
        row = [0] * model.d
        for c, v in mr.items():
            row[int(c)] = exact(v, 'reading: marker row column %s' % c)
        mr = row
    st.set_marker_row([int(b) for b in mr], int(reading['anchor']))
    L0 = st.layer(0)
    att = reading.get('layer', {})
    heads = set()
    for nm in ('q', 'k', 'v', 'o'):
        for r in att.get(nm, []):
            try:
                L0.set_row(nm, int(r['i']), {int(c): int(b) for c, b in r['rest']}, r.get('veto_exp'), owner='reading')
            except ValueError as e:
                raise Refused('reading: %s' % e)
            if nm == 'q':
                heads.add(int(r['i']) // model.head_dim)
    if heads:
        L0.take_heads(len(heads), 'reading', heads=sorted(heads))
    if att.get('beta'):
        L0.need_beta(Fraction(int(att['beta'][0]), int(att['beta'][1])))
    L0.set_qk_norm(att.get('qn'), att.get('kn'))
    if reading.get('units'):
        apply_units(L0, reading['units'], reading.get('veto_exp'), 'reading')
    for lay in gates['layers']:
        i = int(lay['layer'])
        if not 0 <= i < 64:
            raise Refused('gates: layer index %d' % i)
        apply_units(st.layer(i), lay['units'], lay.get('veto_exp'), 'gates')
    # code columns: disjoint between the two templates, never the anchor
    rc = {int(c) for cols in reading.get('columns', {}).values() for c in cols}
    gc = {int(c) for cols in gates.get('columns', {}).values() for c in cols}
    if rc & gc:
        raise Refused('code columns used by both templates: %s' % sorted(rc & gc)[:10])
    if st.anchor in rc | gc:
        raise Refused('a code is written into the anchor column %d' % st.anchor)
    bad = sorted(c for c in rc | gc if model.veto[c] != 0 or st.marker_row[c] not in (0, 32768))
    if bad:
        raise Refused('code columns on the veto or not 0 in the marker row: %s' % bad[:10])
    # uniform bound 1 (RMSNorm exact at the marker): codes 2^-14 z, z <= 255, W + sum over own columns of zmax^2 <= 2^19
    # sums programs: the stages built by the gate templates must be those of the fixed rule (DEVIATIONS 21:46:00Z)
    if info['template'] == 'sums':
        want = info['lookup_plan']
        sm = gates.get('summary', {})
        got = {'sum_classes': sm.get('sum_classes'), 'stages': sm.get('stages')}
        if got['sum_classes'] is None or got['stages'] is None:
            raise Refused('lookup: the gate templates do not report their stages (fixed rule: %s)' % lookup_plan.describe(want))
        got = {'sum_classes': [int(x) for x in got['sum_classes']], 'stages': [[int(y) for y in s] for s in got['stages']]}
        if 'period' in want:
            P = sm.get('period')
            if not isinstance(P, dict):
                raise Refused('lookup: the gate templates do not report the period stages (fixed rule: %s)'
                              % lookup_plan.describe(want))
            got['period'] = {'M': int(P.get('M', -1)), 'groups': [[int(p) for p in g] for g in P.get('groups', [])],
                             'rounds': [int(n) for n in P.get('rounds', [])]}
        if got != want:
            raise Refused('lookup: the gate templates built %s, the fixed rule gives %s' % (got, want))
        if int(sm.get('and_units', 0)) > 0 or 'AND' in str(sm.get('kind', '')):
            raise Refused('lookup: the gate templates used AND units in the lookup (not allowed by the fixed rule)')
    sq = gates.get('summary', {}).get('code_square_sum')
    st.bound1 = 'not reported' if sq is None else '%d <= %d (as computed by the gate templates)' % (sq, 2 ** 19)
    if sq is not None and sq > 2 ** 19:
        raise Refused('bound 1: sum of squares of the codes %d above 2^19' % sq)
    if 'zmax' in gates:
        zmax = {int(c): int(z) for c, z in gates['zmax'].items()}
        big = sorted(c for c, z in zmax.items() if not 0 <= z <= 255)
        if big:
            raise Refused('bound 1: code values above 255 in columns %s' % big[:10])
        n_read = len(reading.get('codes', {})) or info['W']
        total = n_read + sum(z * z for z in zmax.values())
        st.bound1 = '%d + %d = %d <= %d' % (n_read, total - n_read, total, 2 ** 19)
        if total > 2 ** 19:
            raise Refused('bound 1: W + sum of zmax^2 = %d above 2^19 = %d' % (total, 2 ** 19))
    st.template_outputs = {'reading': reading, 'gates': gates}
    return st


def run_checker(checker, cert_dir, name, path):
    p = subprocess.run([sys.executable, '-I', checker, '--block', path, '--cert', cert_dir, '--name', name],
                       capture_output=True, text=True)
    last = (p.stdout.strip().splitlines() or [''])[-1]
    return p.returncode == 0 and last.startswith('BLOCK PASSES'), last, p.stdout + p.stderr


def compile_program(path, lib_dir, out_root, checker, check_only=False):
    t0 = time.time()
    rec = {'program': os.path.splitext(os.path.basename(path))[0], 'template': '', 'W': '', 'S_or_m': '', 'layers': 0,
           'heads': '', 'gates': '', 'block_check': '', 'bound1': '', 'lookup': '', 'refusal': '', 'seconds': 0.0}
    try:
        lib = load_library(lib_dir)
        if lib.get('kernel_certified', {}).get('development'):
            rec['development_build'] = DEV_NOTE
        prog = load_program(path)
        rec['program'] = prog['NAME']
        info = validate(prog, lib)
        rec.update(template=info['template'], W=info['W'], S_or_m=info.get('S', info.get('m')), lookup=info.get('lookup', ''))
        if check_only:
            rec['refusal'] = ''
            rec['block_check'] = 'not built (check only)'
            return rec, info
        model = kit.Model(os.path.join(lib_dir, 'cert'))
        st = build(prog, info, model, lib)
        L = len(st.layers)
        rec['layers'] = L
        rec['bound1'] = st.bound1
        rec['heads'] = ' '.join(str(len(x.heads)) for x in st.layers)
        rec['gates'] = ' '.join(str(x.gates()) for x in st.layers)
        if L > MAX_LAYERS:
            raise Refused('%d added layers; at most %d' % (L, MAX_LAYERS))
        od = os.path.join(out_root, prog['NAME'])
        os.makedirs(od, exist_ok=True)
        files, verdicts, all_ok = [], [], True
        for j, J in enumerate(st.blocks()):
            fp = os.path.join(od, 'layer_%02d.json' % j)
            kit.write_json(J, fp)
            ok, last, full = run_checker(checker, os.path.join(lib_dir, 'cert'), model.name, fp)
            open(os.path.join(od, 'check_%02d.txt' % j), 'w').write(full)
            files.append((fp, J))
            verdicts.append('PASS' if ok else 'FAIL')
            all_ok &= ok
        rec['block_check'] = ' '.join(verdicts)
        kit.write_json({'token': model.marker, 'bits': st.marker_row}, os.path.join(od, 'marker_row.json'))
        outs = getattr(st, 'template_outputs', None)
        if outs:
            r = outs['reading']
            kit.write_json({k: v for k, v in r.items() if k != 'layer'}, os.path.join(od, 'reading.json'))
            for lay in outs['gates']['layers']:
                kit.write_json(lay, os.path.join(od, 'units_L%02d.json' % int(lay['layer'])))
            kit.write_json(outs['gates'].get('columns', {}), os.path.join(od, 'gate_columns.json'))
            kit.write_json({k: v for k, v in outs['gates'].items() if k not in ('layers', 'columns')},
                           os.path.join(od, 'gates_summary.json'))
        write_manifest(od, prog, info, model, lib, st, files, verdicts)
        if not all_ok:
            raise Refused('the block checker refuses layer(s) %s' % ' '.join(str(j) for j, v in enumerate(verdicts) if v != 'PASS'))
        return rec, info
    except Refused as e:
        rec['refusal'] = str(e)
        return rec, None
    finally:
        rec['seconds'] = round(time.time() - t0, 2)


def write_manifest(od, prog, info, model, lib, st, files, verdicts):
    ans = lib['answers']['labels']
    lines = ['marker %d' % model.marker,
             'program %s' % prog['NAME'],
             'program_sha256 %s' % sha256_file(prog['_path']),
             'template %s' % info['template'],
             'W %d' % info['W']]
    lines.append('S %d' % info['S'] if info['template'] == 'automaton' else 'm %d' % info['m'])
    for p in range(1, info['W'] + 1):
        lines.append('place %d classes %s' % (p, ' '.join(info['classes'][p])))
    for lab in info['labels']:
        e = ans[lab]
        lines.append('answer %s token %d head %s chain %s' % (lab, e['token'], e.get('head'), e.get('chain')))
    if 'kernel_certified' in lib:
        kc = lib['kernel_certified']
        if kc.get('development'):
            lines.append('%s (%s, sha256 %s, tokens %d)' % (DEV_NOTE, kc['file'], kc['sha256'], len(kc['tokens'])))
        else:
            lines.append('kernel_certified %s sha256 %s tokens %d' % (kc['file'], kc['sha256'], len(kc['tokens'])))
    lines.append('layers %d' % len(files))
    for (fp, J), v in zip(files, verdicts):
        nrows = ' '.join('%s %d' % (nm, len(J['matrices'][nm])) for nm in kit.MATRICES)
        lines.append('layer %s sha256 %s rows %s check %s' % (os.path.basename(fp), sha256_file(fp), nrows, v))
    cfiles = [f for f in sorted(os.listdir(HERE)) if f.endswith('.py')]
    tdir = os.path.join(HERE, 'templates')
    if os.path.isdir(tdir):
        cfiles += ['templates/' + f for f in sorted(os.listdir(tdir)) if f.endswith('.py')]
    for f in cfiles:
        lines.append('compiler_file %s sha256 %s' % (f, sha256_file(os.path.join(HERE, f))))
    lines.append('model %s revision %s' % (model.model_id, model.revision))
    lines.append('certificate %s veto_sha256 %s' % (model.name, model.veto_sha256))
    open(os.path.join(od, 'MANIFEST.txt'), 'w').write('\n'.join(lines) + '\n')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('program')
    ap.add_argument('--lib', default=os.path.join(ROOT, 'library', 'qwen3_06b'))
    ap.add_argument('--out', default=os.path.join(ROOT, 'out'))
    ap.add_argument('--checker', default=os.path.join(ROOT, 'checker', 'gen_block.py'))
    ap.add_argument('--check-only', action='store_true')
    a = ap.parse_args()
    rec, info = compile_program(a.program, a.lib, a.out, a.checker, a.check_only)
    print(json.dumps(rec))
    if info:
        print(json.dumps({k: v for k, v in info.items() if k != 'classes'}))
    sys.exit(1 if rec['refusal'] else 0)


if __name__ == '__main__':
    main()

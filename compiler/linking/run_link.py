"""Build a linking file (the reading's layer 0, then the gate layers of gates_link.build_file) with the unchanged block check
on every layer, and check calls of it in the exact simulator with the reading's exact layer-0 model (exact entries and bounded
intervals).

  python run_link.py build LIBRARY_DIR READING_JSON LAYER0_JSON PROGRAMS_DIR OUT_DIR NAMES [layers=A | writer=N]
  python run_link.py sim LIBRARY_DIR READING_JSON LAYER0_JSON EMBED_BIN VOCAB_JSON PROGRAMS_DIR OUT_DIR NAMES LETTER SETS
                     N_RANDOM CAP MCAP [part/parts]

build writes OUT_DIR/blocks/ (layer_XX.json, marker_row.json), OUT_DIR/file_summary.json (with the sha256 of the reading
files it was built from) and prints the block check of every layer. Without the last argument the file has the least depth at
which every program fits (small files). With "layers=A" its depth is fixed in advance: A added layers, the reading layer
included, so the writers sit in layer A - 1 ("writer=N" names that layer directly; a bare number is read as writer=N). The
file carries all A layers from its first program on, and a program that does not fit is refused, with the reason.
sim reads that file (the same NAMES and the same reading files, checked by sha256) and runs the calls of program LETTER:
  SETS: a comma list of random, structured, malformed, foreign_name, no_name, cross_name, too_long, prev_answer,
  name_suffix (or all: every one of them, the
  standard test set of a file; a program without malformed() has no malformed set), and the mark sets of a reading
  whose marks are keyed like tokens (an earlier mark reads as no class): mark_at, back_to_back, first_at_16,
  first_at_15 (below; for a reading of P places: mark_at over d = 1 .. P, and first_at_K for any K, answered when K >= P);
  N_RANDOM random calls; at most CAP structured, foreign-name, no-name and cross-name calls (0: all; the last three: 100);
  at most MCAP malformed and too-long calls (0: all of the program's malformed() and too_long());
  part/parts: only the calls whose index is part modulo parts;
  before=N:CACHE (optional, after part/parts): every call text gets real text in front, the tail of a text of the corpus
  cache CACHE (token ids), so that at least N tokens stand before the mark (the reading's condition on texts);
  before=N:FIRST puts copies of the text's own first token in front instead (a text shorter than the places read, under
  the second reading of places before the start of a text: as its first token).
cross_name: operands drawn as for P, called with the name of the next program of the file (cyclic), which must answer as
that program's ref() says (its answer, or no answer). too_long: the program's too_long() calls (programs without a delimiter
place), answered as its ref() says. prev_answer: an answer token of the file (a previous call's answer) stands right
before the call's newline; name_suffix: the operand's last token is a name of the file. Both must give exactly the
called program's ref() (its answer, or no answer for an operand that is malformed for it).
Calls: the program's generators give the text before the name (a newline, then the operand); the name token and the mark
are added here. A call of P on a well-formed operand must give P's answer in the certified form with every entry at most
Y = 1 (a call that holds only with the library's bound 2^39 is counted apart). A malformed operand (ref() gives None), a
name that no program of the file has, or a token that is no name must give no answer: every entry at the mark, exact or
bounded, at most Y, so no answer vector at all.
Mark sets (at most CAP texts each; the calls are drawn by the program's inputs(), some with their operand cut to its tail,
and the reference is the program's ref() on the call the final mark closes):
  mark_at: an earlier mark at reading place d = 1 .. 16 of the final mark (d = 1: in place of the name, no answer), with
    40 tokens of real text in front: a mark inside the operand is answered as ref() of the call with "%" (a token of no
    class) at that place, a mark in front of the call as ref() of the call;
  back_to_back: 16 tokens of real text, a call of a random program of the file with its name and mark, then at once the
    operand of the call (no answer and no newline in between) and its name; answered as ref() of the whole text with
    "%" for the first mark;
  first_at_16: exactly 16 tokens before the mark (the reading's least number), answered as ref() says;
  first_at_15: exactly 15 tokens before the mark, outside the reading's domain: the exact layer-0 model must refuse it
    (verdict "not exact"); an answered one is counted as not silent.
Results: OUT_DIR/results/<letter>.<set>[.partXXXofYYY].tsv (index, expected answer, verdict, detail, with "# expected N" and
"# done N") and one summary line per set.
"""
import hashlib, importlib, json, os, random, sys, time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, os.environ.get('LINK_COMPILER', 'compiler')))   # compiler version
sys.path.insert(0, os.path.join(ROOT, 'simulator'))
sys.path.insert(0, HERE)
import kit, gates, compile as driver, sim, sim_fast
import gates_link, sim_link
import reading as reading_mod


def layer0_module(reading):
    """the exact layer-0 model of the reading: linking/layer0_model_offset.py for a reading with offset separators (variant
    ..._offset, no added clause), linking/layer0_model_4b.py for the Qwen3-4B reading (variant ..._4b), linking/layer0_model.py
    otherwise"""
    variant = str(reading.get('report', {}).get('variant', ''))
    if variant.endswith('_4b'):
        return 'layer0_model_4b'
    return 'layer0_model_offset' if variant.endswith('_offset') else 'layer0_model'

Y = Fraction(1)
STANDARD = ('random', 'structured', 'malformed', 'foreign_name', 'no_name', 'cross_name', 'too_long', 'prev_answer',
            'name_suffix')
# texts with several marks (a reading whose heads key a mark like an ordinary token; at least 16 tokens before every mark):
# an earlier mark at reading place d = 1..16, back-to-back calls, the first mark at exactly position 16, and at position 15
# (outside the domain: the exact model must refuse it, so 'not exact' is the expected verdict there)
MARKS = ('mark_at', 'back_to_back', 'first_at_16', 'first_at_15')
SETS = STANDARD + MARKS


def mark_set(x):
    """a mark set: mark_at, back_to_back, or first_at_K for any K (first_at_16 and first_at_15 for a reading of 16 places)"""
    return x in MARKS or (x.startswith('first_at_') and x[9:].isdigit())
OPTIONAL = {'malformed': 'malformed', 'too_long': 'too_long'}      # sets that only a program with that function has


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def load_layer(L, J):
    for nm in kit.MATRICES:
        for r in J['matrices'].get(nm, []):
            L.set_row(nm, int(r['i']), {int(c): int(b) for c, b in r['rest']}, r.get('veto_exp'), owner='reading')
            if nm in ('g', 'u'):
                L.units[int(r['i'])] = 'reading'
            if nm == 'q':
                L.heads[int(r['i']) // L.m.head_dim] = 'reading'
    L.beta = Fraction(int(J['beta'][0]), int(J['beta'][1]))
    L.qn, L.kn = list(J.get('qn') or []), list(J.get('kn') or [])


def build(lib_dir, reading_json, layer0_json, prog_dir, out_dir, names, *extra):
    writer_layer = next((x for x in extra if not x.startswith('layer0_lib=')), None)
    layer0_lib = next((x[11:] for x in extra if x.startswith('layer0_lib=')), None)
    sys.path.insert(0, prog_dir)
    lib = driver.load_library(lib_dir)
    cert = os.path.join(lib_dir, 'cert')
    model = kit.Model(cert)
    reading = json.load(open(reading_json))
    progs = [driver.load_program(os.path.join(prog_dir, n + '.py')) for n in names.split(',')]
    t0 = time.time()
    if writer_layer is not None:
        w = str(writer_layer)
        writer_layer = int(w[7:]) - 1 if w.startswith('layers=') else int(w[7:]) if w.startswith('writer=') else int(w)
    F = gates_link.build_file(progs, lib, reading, model, writer_layer)
    s = F['summary']
    print('file %s: %d layers; units per gate layer %s; build %.1fs' % ('+'.join(s['programs']), s['layers'],
          [s['units_per_layer'][L] for L in sorted(s['units_per_layer'])], time.time() - t0), flush=True)
    st = kit.Stack(model)
    mr = reading['marker_row']
    row = [0] * model.d
    if isinstance(mr, dict):
        for c, v in mr.items():
            row[int(c)] = kit.bits(Fraction(int(v[0]), int(v[1])))
    else:
        row = [int(b) for b in mr]
    st.set_marker_row(row, int(reading['anchor']))
    load_layer(st.layer(0), json.load(open(layer0_json)))
    for lay in F['layers']:
        driver.apply_units(st.layer(int(lay['layer'])), lay['units'], None, 'gates')
    st.layer(int(s['layers']) - 1)              # every layer up to the writer layer exists, also an empty one
    for p, why in sorted(s.get('refused', {}).items()):
        print('program %s refused: %s' % (p, why), flush=True)
    od = os.path.join(out_dir, 'blocks')
    os.makedirs(od, exist_ok=True)
    files = []
    for i, Bk in enumerate(st.blocks()):
        f = os.path.join(od, 'layer_%02d.json' % i)
        kit.write_json(Bk, f)
        files.append(f)
    kit.write_json({'token': model.marker, 'bits': st.marker_row}, os.path.join(od, 'marker_row.json'))
    s = dict(s)
    s['names'] = names
    s['built_from'] = {'reading': sha256(reading_json), 'layer0': sha256(layer0_json)}
    if layer0_lib:                              # the layer-0 model's own library (its read_layer.json)
        s['layer0_lib'] = os.path.relpath(os.path.abspath(layer0_lib), ROOT)
        s['built_from']['layer0_lib'] = sha256(os.path.join(layer0_lib, 'read_layer.json'))
    s['layer0_model'] = layer0_module(reading)
    json.dump(s, open(os.path.join(out_dir, 'file_summary.json'), 'w'), indent=1, default=str)
    checker = os.path.join(ROOT, 'checker', 'gen_block.py')
    checks = [driver.run_checker(checker, cert, model.name, f) for f in files]
    print('block check: %s' % ', '.join('L%d %s' % (i, 'pass' if c[0] else 'FAIL ' + c[1]) for i, c in enumerate(checks)),
          flush=True)
    for p in s['programs']:
        left = s['per_program'][p]['classes_left_out']
        if left:
            print('program %s: classes left out at places %s' % (p, left), flush=True)
    sets = {p['LETTER']: [x for x in STANDARD if x not in OPTIONAL or callable(p.get(OPTIONAL[x]))] for p in progs}
    for p in s['programs']:
        s['per_program'][p]['sets'] = sets[p]
    json.dump(s, open(os.path.join(out_dir, 'file_summary.json'), 'w'), indent=1, default=str)
    return all(c[0] for c in checks)


def simulate(lib_dir, reading_json, layer0_json, embed, vocab_path, prog_dir, out_dir, names, letter, sets, n_rand, cap,
             mcap, part, parts, before_min=0, cache_path=None):
    sys.path.insert(0, prog_dir)
    lib = driver.load_library(lib_dir)
    cert = os.path.join(lib_dir, 'cert')
    model = kit.Model(cert)
    s = json.load(open(os.path.join(out_dir, 'file_summary.json')))
    if s.get('names') != names:
        raise SystemExit('the file in %s was built from %s, not %s' % (out_dir, s.get('names'), names))
    layer0_lib = os.path.join(ROOT, s['layer0_lib']) if s.get('layer0_lib') else lib_dir
    want_from = {'reading': sha256(reading_json), 'layer0': sha256(layer0_json)}
    if s.get('layer0_lib'):
        want_from['layer0_lib'] = sha256(os.path.join(layer0_lib, 'read_layer.json'))
    if s['built_from'] != want_from:
        raise SystemExit('the reading files differ from those the file was built from')
    progs = [driver.load_program(os.path.join(prog_dir, n + '.py')) for n in names.split(',')]
    progs = [p for p in progs if p['LETTER'] in s['programs']]      # the installed programs (a refused one is no name)
    prog = [p for p in progs if p['LETTER'] == letter]
    if len(prog) != 1:
        raise SystemExit('no single installed program %s in the file' % letter)
    prog = prog[0]
    od = os.path.join(out_dir, 'blocks')
    files = sorted(os.path.join(od, f) for f in os.listdir(od) if f.startswith('layer_') and f.endswith('.json'))
    # the exact layer-0 model of the reading. When the reading has its own constant unit, the model computes that column and
    # it must be exactly 2^-14; an added constant unit the model does not know, and its output (exactly 2^-14: gate 4 x 32 = 128
    # with the veto part 0 at the mark, up 32 / 32 = 1, down 2^-14 / 128) is added here
    model0 = s.get('layer0_model', 'layer0_model')
    if model0 != layer0_module(json.load(open(reading_json))):
        raise SystemExit('the file records the layer-0 model %s, which does not fit the reading' % model0)
    base = importlib.import_module(model0).make_layer0_checked(layer0_json, reading_json, layer0_lib, embed)
    const_col = int(s['constant_column'])
    added = not s.get('constant_from_reading')

    def layer0(ids):
        ex, iv = base(ids)
        ex = dict(ex)
        if added:
            ex[const_col] = Fraction(2) ** gates.CODE_EXP
        elif ex.get(const_col) != Fraction(2) ** gates.CODE_EXP:
            raise reading_mod.NotExact('the reading\'s constant column holds %s after layer 0' % ex.get(const_col))
        return ex, iv
    voc = json.load(open(vocab_path, encoding='utf-8'))
    tid = {}
    for c in range(32, 127):
        ch = chr(c)
        key = '\u0120' if ch == ' ' else ch
        if key in voc:
            tid[ch] = voc[key]
    tid['\n'] = voc['\u010a']
    FS = sim_link.LinkSim(files, os.path.join(od, 'marker_row.json'), cert)
    labels = lib['answers']['labels']
    eZ = int(lib['answers']['eZ'])
    letters_in_file = {p['LETTER'] for p in progs}
    reading = json.load(open(reading_json))
    if all(len(c) == 1 for c in letters_in_file):
        foreign = [c for c in 'ACFGJKMNTWYZ' if c not in letters_in_file][0]
    else:       # names of several letters, one token each (the Qwen3-4B reading): the first name of the reading not in the file
        foreign = [k[5:] for k in reading['codes']['1']['cols'] if k.startswith('name_') and k[5:] not in letters_in_file][0]
    for c in sorted(letters_in_file | {foreign}):
        if c not in tid and c in voc:
            tid[c] = voc[c]
    rd = os.path.join(out_dir, 'results')
    os.makedirs(rd, exist_ok=True)
    margins = base.margins_summary if isinstance(base.margins_summary, (list, tuple)) else \
        str(base.margins_summary).splitlines()
    cut = (lambda xs: xs[:cap]) if cap else (lambda xs: xs)
    mcut = (lambda xs: xs[:mcap]) if mcap else (lambda xs: xs)
    order = [p['LETTER'] for p in progs]
    other = progs[(order.index(letter) + 1) % len(progs)]
    # prev_answer: an answer token of the file (as a previous call's answer) right before the call's newline; name_suffix: the
    # operand's last token replaced by a name of the file. Both are answered as the called program's ref() says.
    answer_ids = sorted({int(lib['answers']['labels'][L]['token']) for p in progs for L in answer_labels(p)
                         if L is not None and L in lib['answers']['labels']})     # answer tokens by id (words too)
    rng_pa, rng_ns = random.Random(10), random.Random(11)
    pa_calls = prog['inputs'](random.Random(12), cap or 100)
    pa_prefix = [[rng_pa.choice(answer_ids)] for _ in pa_calls]
    ns_calls = [list(t[:-1]) + [rng_ns.choice(order)] for t in prog['inputs'](random.Random(13), cap or 100)]
    make = {'random': lambda: (prog['inputs'](random.Random(20261231), n_rand), letter, prog),
            'structured': lambda: (cut(prog['structured']()), letter, prog),
            'malformed': lambda: (mcut(prog['malformed']()), letter, prog),
            'foreign_name': lambda: (prog['inputs'](random.Random(7), cap or 100), foreign, None),
            'no_name': lambda: (prog['inputs'](random.Random(8), cap or 100), '\n', None),
            'cross_name': lambda: (prog['inputs'](random.Random(9), cap or 100), other['LETTER'], other),
            'too_long': lambda: (mcut(prog['too_long']()), letter, prog),
            'prev_answer': lambda: (pa_calls, letter, prog),
            'name_suffix': lambda: (ns_calls, letter, prog)}
    tag = '' if parts == 1 else '.part%03dof%03d' % (part, parts)
    corpus = json.load(open(cache_path, encoding='utf-8'))['ids'] if before_min and cache_path != 'FIRST' else None
    if any(mark_set(x) for x in sets) and corpus is None:
        raise SystemExit('the mark sets need real text in front (before=N:CACHE)')
    special = marks_sets(sets, prog, progs, letter, tid, model.marker, corpus, cap, len(reading['codes'])) \
        if any(mark_set(x) for x in sets) else {}
    for set_name in sets:
        if set_name in OPTIONAL and not callable(prog.get(OPTIONAL[set_name])):
            print('%s %s: the program has no %s()' % (letter, set_name, OPTIONAL[set_name]), flush=True)
            continue
        if set_name in special:
            seqs, name_tok, called = special[set_name], None, None
        else:
            seqs, name_tok, called = make[set_name]()
        idx = [i for i in range(len(seqs)) if i % parts == part]
        cnt = {'right': 0, 'right with Y 2^39 only': 0, 'wrong': 0, 'not exact': 0, 'silent': 0, 'not silent': 0,
               'no token id': 0}
        first = ''
        t0 = time.time()
        with open(os.path.join(rd, '%s.%s%s.tsv' % (letter, set_name, tag)), 'w') as out:
            out.write('index\texpected\tverdict\tdetail\n')
            for line in margins:
                out.write('# reading margins: %s\n' % line)
            out.write('# expected %d\n' % len(idx))
            for i in idx:
                if set_name in special:
                    ids, want = seqs[i]
                else:
                    toks = list(seqs[i])
                    want = called['ref'](toks) if called is not None else None
                    before = pa_prefix[i] if set_name == 'prev_answer' else []
                    ids = list(before) + [tid.get(t) for t in toks] + [tid[name_tok]]
                if set_name not in special and before_min and len(ids) < before_min and cache_path == 'FIRST':
                    ids = [ids[0]] * (before_min - len(ids)) + ids     # places before the text read as its first token
                elif set_name not in special and before_min and len(ids) < before_min:
                    rt = random.Random('%s %s %d' % (letter, set_name, i))       # real text in front, the same for a call
                    text = corpus[rt.randrange(len(corpus))]
                    need = before_min - len(ids)
                    while len(text) < need:
                        text = corpus[rt.randrange(len(corpus))] + text
                    ids = [int(x) for x in text[-need:]] + ids
                if None in ids:
                    cnt['no token id'] += 1
                    out.write('%d\t%s\tno token id\t\n' % (i, want))
                    continue
                try:
                    x, _ = FS.run(tokens=ids, layer0=layer0)
                    unk = FS.last_unknown
                except (sim.Fail, reading_mod.NotExact) as e:
                    cnt['not exact'] += 1
                    if want != 'outside the domain':
                        first = first or str(e)[:120]
                    out.write('%d\t%s\tnot exact\t%s\n' % (i, want, str(e)[:200]))
                    continue
                if want == 'outside the domain':
                    cnt['not silent'] += 1
                    first = first or 'a text outside the domain was answered'
                    out.write('%d\toutside the domain\tanswered\t\n' % i)
                    continue
                if want is None:
                    big = max([abs(v) for v in x.values()] + [max(abs(a), abs(b)) for a, b in unk.values()] + [0])
                    ok = big <= Y
                    cnt['silent' if ok else 'not silent'] += 1
                    if not ok:
                        first = first or 'an entry of size %s at a call without an answer' % float(big)
                    out.write('%d\tNone\t%s\tlargest entry %s\n' % (i, 'silent' if ok else 'not silent', float(big)))
                    continue
                u = lib['u'][labels[want]['token']]
                ok, why = sim_fast.held_bounded(x, unk, u, eZ, model.d, Y)
                verdict = 'right' if ok else 'wrong'
                if not ok and sim_fast.held_bounded(x, unk, u, eZ, model.d)[0]:
                    verdict = 'right with Y 2^39 only'
                cnt[verdict] += 1
                if not ok:
                    first = first or '%s: %s' % (want, why)
                out.write('%d\t%s\t%s\t%s\n' % (i, want, verdict, why))
            out.write('# done %d\n' % len(idx))
        print('%s %s%s: %d calls: %s%s; %.1fs' % (letter, set_name, tag, len(idx),
                                                 ', '.join('%s %d' % kv for kv in cnt.items() if kv[1]),
                                                 (' [' + first + ']') if first else '', time.time() - t0), flush=True)


def answer_labels(p):
    """the labels a program can answer: OUT of an automaton, LOOKUP at the reachable tuples of a sums program"""
    if p.get('TEMPLATE') == 'sums':
        import lookup_plan
        return {p['LOOKUP'](t) for t in lookup_plan.reachable(p['W'], p['CLASSES'], p['VALUES'])[1]}
    return set(p['OUT'])


def marks_sets(sets, prog, progs, letter, tid, marker, corpus, cap, places=16):
    """the texts of the mark sets as (token ids before the final mark, expected answer); the reference is the program's own
    ref() on the call that the final mark closes, with a token that a mark replaces read as no class. places: the number of
    places the reading reads (16 for the Qwen3-0.6B readings, 17 for the Qwen3-4B reading)"""
    n = cap or 100

    def text(rng, k):
        t = []
        while len(t) < k:
            t = list(corpus[rng.randrange(len(corpus))]) + t
        return [int(x) for x in t[-k:]] if k else []

    def ids_of(toks):
        return [tid.get(t) for t in toks]

    def tail(call, m):
        """the call with only the last m tokens of its operand (the newline in front kept)"""
        lead = 1 if call and call[0] == '\n' else 0
        return call[:lead] + call[max(lead, len(call) - m):]

    out = {}
    rng = random.Random('%s marks' % letter)
    calls = prog['inputs'](random.Random(14), 4 * n)
    if 'mark_at' in sets:
        lst = []
        per = max(1, n // places)
        for d in range(1, places + 1):
            for k in range(per):
                call = list(calls[(d * per + k) % len(calls)])
                # every third call as drawn; every third with its operand cut so that the earlier mark replaces the
                # call's newline; every third cut so that the earlier mark stands one to three tokens in front of the
                # newline (a call short enough already is kept); the reference decides the answer of a cut call
                mode = k % 3
                if mode == 1 and d >= 3 and call[0] == '\n' and len(call) >= d - 1:
                    call = tail(call, d - 2)
                elif mode == 2 and d >= 4 and call[0] == '\n' and len(call) >= d - 1:
                    call = tail(call, max(1, d - 3 - (k // 3) % 3))
                full = text(rng, 40) + ids_of(call) + [tid[letter]]
                full[len(full) - d] = marker
                if d == 1:
                    want = None
                elif d - 1 <= len(call):
                    c2 = list(call)
                    c2[len(call) - (d - 1)] = '%'
                    want = prog['ref'](c2)
                else:
                    want = prog['ref'](call)
                lst.append((full, want))
        out['mark_at'] = lst
    if 'back_to_back' in sets:
        lst = []
        for k in range(n):
            q = progs[rng.randrange(len(progs))]
            prev = list(q['inputs'](random.Random(1000 + k), 1)[0])
            call = list(calls[k % len(calls)])
            if k % 2 == 1 and call[0] == '\n':
                call = tail(call, 1 + (k // 2) % 13)    # a short second call: the first mark among its reading places
            op2 = call[1:] if call[0] == '\n' else call   # no newline in between: the first mark ends the operand
            full = text(rng, 16) + ids_of(prev) + [tid[q['LETTER']], marker] + ids_of(op2) + [tid[letter]]
            lst.append((full, prog['ref'](prev + [q['LETTER'], '%'] + op2)))
        out['back_to_back'] = lst
    for name, before in sorted(((x, int(x[9:])) for x in set(sets) if x.startswith('first_at_') and x[9:].isdigit()),
                               key=lambda t: -t[1]):
        if name in sets:
            lst = []
            fits = [c for c in calls if len(c) + 1 <= before]
            for k in range(n):
                if k % 2 == 0 and fits:
                    call = list(fits[(k // 2) % len(fits)])
                else:                           # the call's last tokens, so that they and the name fill the places (a
                    call = list(calls[(k + 7) % len(calls)])  # program that does not read the newline still answers)
                    call = call[len(call) - (before - 1):] if len(call) + 1 > before else call
                body = ids_of(call) + [tid[letter]]
                full = text(rng, before - len(body)) + body
                lst.append((full, prog['ref'](call) if before >= places else 'outside the domain'))
            out[name] = lst
    return out


def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'build':
        ok = build(*sys.argv[2:])
        sys.exit(0 if ok else 1)
    if len(sys.argv) > 1 and sys.argv[1] == 'sim':
        a = sys.argv[2:]
        sets = STANDARD if a[9] == 'all' else tuple(a[9].split(','))
        if any(x not in SETS and not mark_set(x) for x in sets):
            raise SystemExit('unknown set in %s' % a[9])
        part, parts = (int(x) for x in a[13].split('/')) if len(a) > 13 else (0, 1)
        before_min, cache_path = 0, None
        if len(a) > 14 and a[14].startswith('before='):
            n, cache_path = a[14][7:].split(':', 1)
            before_min = int(n)
        simulate(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], sets, int(a[10]), int(a[11]), int(a[12]),
                 part, parts, before_min, cache_path)
        return
    raise SystemExit(__doc__)


if __name__ == '__main__':
    main()

"""Exact-simulator test of a program compiled stand-alone (compile.py) whose calls may have no answer.

  python3 -I -B test_noanswer.py LIBRARY_DIR PROGRAM.py BUILD_DIR VOCAB_JSON RESULT_DIR [--calls CALLS_JSON] [--n N]

BUILD_DIR is out/NAME/ as compile.py wrote it. The calls are the program's own: inputs() (N of them, default 1,000, seed
20261231), structured() and malformed(), each answered as its ref() says; or, with --calls, a JSON list of [tokens, label]
pairs (label null: no answer), as a set named after the file. Every call runs through the added layers in the exact
simulator (simulator/sim_fast.py) with the reading layer's exact attention model (read_margins.make_attention_checked),
under both readings of places before the start of the text: "as read" (the text as it is; the heads read such a place as
the reading does) and "first token" (W copies of the text's first token in front, so every place before the start holds
that token). A call with an answer must hold it in the certified form with every entry at most Y = 1 (simulator
held_bounded); a call without an answer must be silent: every entry at the marker, exact or bounded, at most Y. Anything
the simulator cannot do exactly is counted as "not exact". Writes RESULT_DIR/<set>.<reading>.tsv and prints one line per
set and reading, then the totals.
"""
import argparse, json, os, random, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, 'simulator'))
import kit, compile as driver, read_margins, sim, sim_fast
import reading as reading_mod

Y = Fraction(1)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lib'), ap.add_argument('program'), ap.add_argument('build'), ap.add_argument('vocab')
    ap.add_argument('results')
    ap.add_argument('--calls')
    ap.add_argument('--n', type=int, default=1000)
    a = ap.parse_args()
    prog = driver.load_program(a.program)
    W = int(prog['W'])
    lib = driver.load_library(a.lib)
    cert = os.path.join(a.lib, 'cert')
    model = kit.Model(cert)
    labels, eZ = lib['answers']['labels'], int(lib['answers']['eZ'])
    voc = json.load(open(a.vocab, encoding='utf-8'))
    tid = {}
    for c in range(32, 127):
        key = '\u0120' if chr(c) == ' ' else chr(c)
        if key in voc:
            tid[chr(c)] = voc[key]
    tid['\n'] = voc['\u010a']
    files = sorted(os.path.join(a.build, f) for f in os.listdir(a.build) if f.startswith('layer_') and f.endswith('.json'))
    att = read_margins.make_attention_checked(files[0], a.lib)
    F = sim_fast.FastSim(files, os.path.join(a.build, 'marker_row.json'), cert, attention=att)
    sets = []
    if a.calls:
        sets.append((os.path.splitext(os.path.basename(a.calls))[0],
                     [(list(t), lab) for t, lab in json.load(open(a.calls, encoding='utf-8'))]))
    else:
        ref = prog['ref']
        sets.append(('random', [(list(t), ref(list(t))) for t in prog['inputs'](random.Random(20261231), a.n)]))
        if callable(prog.get('structured')):
            sets.append(('structured', [(list(t), ref(list(t))) for t in prog['structured']()]))
        if callable(prog.get('malformed')):
            sets.append(('malformed', [(list(t), ref(list(t))) for t in prog['malformed']()]))
    os.makedirs(a.results, exist_ok=True)
    total = {}
    for name, calls in sets:
        for rd in ('as read', 'first token'):
            cnt = {'right': 0, 'wrong': 0, 'silent': 0, 'not silent': 0, 'not exact': 0, 'no token id': 0,
                   'no certified head': 0}
            first = ''
            with open(os.path.join(a.results, '%s.%s.tsv' % (name, rd.replace(' ', '_'))), 'w', encoding='utf-8') as out:
                out.write('index\ttokens\texpected\tverdict\tdetail\n')
                for i, (toks, want) in enumerate(calls):
                    ids = [tid.get(t) for t in toks]
                    if rd == 'first token' and ids:
                        ids = [ids[0]] * W + ids
                    if None in ids:
                        cnt['no token id'] += 1
                        out.write('%d\t%r\t%s\tno token id\t\n' % (i, toks, want))
                        continue
                    try:
                        x, _ = F.run(tokens=ids)
                        unk = F.last_unknown
                    except (sim.Fail, reading_mod.NotExact) as e:
                        cnt['not exact'] += 1
                        first = first or str(e)[:160]
                        out.write('%d\t%r\t%s\tnot exact\t%s\n' % (i, toks, want, str(e)[:200]))
                        continue
                    if want is None:
                        big = max([abs(v) for v in x.values()] + [max(abs(l), abs(h)) for l, h in unk.values()] + [0])
                        v = 'silent' if big <= Y else 'not silent'
                        cnt[v] += 1
                        if v != 'silent':
                            first = first or 'an entry of size %s at a call without an answer' % float(big)
                        out.write('%d\t%r\tNone\t%s\tlargest entry %s\n' % (i, toks, v, float(big)))
                        continue
                    if want not in labels or not labels[want].get('certified'):
                        cnt['no certified head'] += 1
                        out.write('%d\t%r\t%s\tno certified head\t\n' % (i, toks, want))
                        continue
                    ok, why = sim_fast.held_bounded(x, unk, lib['u'][labels[want]['token']], eZ, model.d, Y)
                    cnt['right' if ok else 'wrong'] += 1
                    if not ok:
                        first = first or '%s: %s' % (want, why)
                    out.write('%d\t%r\t%s\t%s\t%s\n' % (i, toks, want, 'right' if ok else 'wrong', why))
            for k, v in cnt.items():
                total[k] = total.get(k, 0) + v
            print('%s %s, %s: %d calls (%d with an answer): %s%s' % (
                prog['NAME'], name, rd, len(calls), sum(1 for _, w in calls if w is not None),
                ', '.join('%s %d' % kv for kv in cnt.items() if kv[1]), (' [' + first + ']') if first else ''), flush=True)
    bad = sum(v for k, v in total.items() if k not in ('right', 'silent'))
    print('%s total: %s; %s' % (prog['NAME'], ', '.join('%s %d' % kv for kv in total.items() if kv[1]),
                                'every call as expected' if not bad else '%d calls NOT as expected' % bad))
    sys.exit(0 if not bad else 1)


if __name__ == '__main__':
    main()

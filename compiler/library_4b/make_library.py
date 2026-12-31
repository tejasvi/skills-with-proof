"""Adapter: the Qwen3-4B answer library (answers_4b.json, or a later version of it) -> a library folder in the
compiler's format, for compiler_4b and linking/ (compile.load_library reads answers.json and answer_vectors/<token>.json).

  python3 -I -B make_library.py ANSWERS_JSON EXPECTED_SHA256 CERT_DIR OUT_DIR EZ [KERNEL_CHECKED_JSON]

A label is marked certified only when its token is in KERNEL_CHECKED_JSON (a JSON list of the token ids whose answer-head
certificate the Lean kernel has checked); without that file no label is certified (the compiler then refuses every
program; the file's margins come from Python, not from the kernel).

Checks, before anything is written:
- the file's sha256 equals EXPECTED_SHA256;
- for every token: u has d entries (d from CERT_DIR/MANIFEST.txt), every entry a whole number of size at most umax, and the
  sha256 of u as int8 equals the token's u_sha256_int8;
- no label is claimed by two tokens; every token has at least one label.
Writes OUT_DIR (which must not exist yet):
- answer_vectors/<token>.json: {"u": [...]};
- answers.json: model, revision, marker, eZ (the writer's exponent, which must equal the one of the survival chain), umax,
  the source file and its sha256, certified_tokens, and labels {label: {text, token, certified, u_file, u_sha256, source}};
- cert: a relative symbolic link to CERT_DIR (P.lean, MANIFEST.txt; shape.json beside it or one folder up);
- MANIFEST.sha256: the sha256 of every file written.
The frozen library/ is never written.
"""
import hashlib, json, os, struct, sys


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    with open(path, 'rb') as f:
        return sha256_bytes(f.read())


def main():
    src, expected, cert_dir, out_dir, ez = sys.argv[1:6]
    ez = int(ez)
    checked = set(int(x) for x in json.load(open(sys.argv[6]))) if len(sys.argv) > 6 else set()
    if sha256_file(src) != expected:
        raise SystemExit('the answer file\'s sha256 is %s, not %s' % (sha256_file(src), expected))
    man = {}
    for line in open(os.path.join(cert_dir, 'MANIFEST.txt'), encoding='utf-8'):
        if ' ' in line:
            k, v = line.rstrip('\n').split(' ', 1)
            man[k] = v
    d = int(man['d'])
    A = json.load(open(src, encoding='utf-8'))
    umax = int(A['umax'])
    labels, seen = {}, {}
    for t in A['tokens']:
        tok, u = int(t['r']), t['u']
        if len(u) != d:
            raise SystemExit('token %d: u has %d entries, not %d' % (tok, len(u), d))
        if any(int(x) != x or abs(int(x)) > umax for x in u):
            raise SystemExit('token %d: an entry of u is not a whole number of size at most %d' % (tok, umax))
        h = sha256_bytes(struct.pack('<%db' % d, *[int(x) for x in u]))
        if h != t['u_sha256_int8']:
            raise SystemExit('token %d: sha256 of u as int8 is %s, the file says %s' % (tok, h, t['u_sha256_int8']))
        if not t.get('labels'):
            raise SystemExit('token %d has no label' % tok)
        for L in t['labels']:
            if L in seen:
                raise SystemExit('label %s is claimed by tokens %d and %d' % (L, seen[L], tok))
            seen[L] = tok
    if os.path.exists(out_dir):
        raise SystemExit('%s exists already' % out_dir)
    os.makedirs(os.path.join(out_dir, 'answer_vectors'))
    written = []
    for t in A['tokens']:
        tok = int(t['r'])
        rel = 'answer_vectors/%d.json' % tok
        path = os.path.join(out_dir, rel)
        with open(path, 'w', encoding='utf-8') as f:
            json.dump({'token': tok, 'text': t['text'], 'u': [int(x) for x in t['u']]}, f, separators=(',', ':'))
            f.write('\n')
        written.append(rel)
        h = sha256_file(path)
        for L in t['labels']:
            labels[L] = {'text': t['text'], 'token': tok, 'certified': tok in checked, 'u_file': rel, 'u_sha256': h,
                         'source': 'token %d of %s (mu %s, competitor %s)' % (tok, os.path.basename(src), t.get('mu'),
                                                                         t.get('competitor'))}
    out = {'model': A['model'], 'revision': A['revision'], 'marker': int(A['marker']), 'eZ': ez, 'umax': umax,
           'form': A.get('form'), 'source': {'file': os.path.basename(src), 'sha256': expected},
           'certified_tokens': sorted(checked & {int(t['r']) for t in A['tokens']}),
           'certified_means': 'the token\'s answer-head certificate checked by the Lean kernel (list given to the adapter)',
           'kernel_checked_file': (os.path.basename(sys.argv[6]) + ' sha256 ' + sha256_file(sys.argv[6])) if len(sys.argv) > 6 else None,
           'labels': dict(sorted(labels.items()))}
    with open(os.path.join(out_dir, 'answers.json'), 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
        f.write('\n')
    written.append('answers.json')
    os.symlink(os.path.relpath(os.path.abspath(cert_dir), os.path.abspath(out_dir)), os.path.join(out_dir, 'cert'))
    with open(os.path.join(out_dir, 'MANIFEST.sha256'), 'w', encoding='utf-8') as f:
        for rel in written:
            f.write('%s  %s\n' % (sha256_file(os.path.join(out_dir, rel)), rel))
    print('library written to %s: %d tokens, %d labels (%d certified by the kernel list), eZ %d, d %d; source sha256 %s' % (
        out_dir, len(A['tokens']), len(labels), sum(1 for v in labels.values() if v['certified']), ez, d, expected))


if __name__ == '__main__':
    main()

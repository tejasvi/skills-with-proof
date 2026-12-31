"""Runs the frozen linking/check_removal.py unchanged, with one exception: the folder for its rewritten blocks,
LARGE_DIR/minus_<LETTERS joined by _>[_planted], gets a short name when that name is longer than a file name may be (255
bytes; with 89 or 99 programs of two letters it is 272 or 302 bytes, and check_removal.py stops with "File name too long").
The short name: minus_<number of letters>_<first 16 hex digits of the sha256 of the comma list LETTERS>[_planted]; the
wrapper prints it with the length of the long name. Every check of check_removal.py, its printed lines and its exit status
are its own (check_removal.py's code is loaded from its file and its main() is called).

  python3 -B removal_long.py SMALL_DIR LARGE_DIR LETTERS [--plant]      (LINK_COMPILER as for check_removal.py)

SHORT_ABOVE (environment, default 255) is the length above which the name is shortened; a test can set it lower.
"""
import hashlib, importlib.util, os, sys

VC = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TOOL = os.path.join(VC, 'linking', 'check_removal.py')
LIMIT = int(os.environ.get('SHORT_ABOVE', '255'))


class _Path:
    """os.path with join shortening a long minus_ folder name"""

    def __getattr__(self, k):
        return getattr(os.path, k)

    def join(self, *a):
        if len(a) == 2 and a[1].startswith('minus_') and len(a[1].encode()) > LIMIT:
            planted = a[1].endswith('_planted')
            letters = [x for x in sys.argv[1:] if not x.startswith('--')][2]
            short = 'minus_%d_%s%s' % (len(letters.split(',')), hashlib.sha256(letters.encode()).hexdigest()[:16],
                                       '_planted' if planted else '')
            print('output folder: minus_<letters>%s is %d bytes long, written as %s' % (
                '_planted' if planted else '', len(a[1].encode()), os.path.join(a[0], short)), flush=True)
            return os.path.join(a[0], short)
        return os.path.join(*a)


class _OS:
    """the os module with the path above"""
    path = _Path()

    def __getattr__(self, k):
        return getattr(os, k)


def main():
    print('check_removal.py sha256 %s' % hashlib.sha256(open(TOOL, 'rb').read()).hexdigest(), flush=True)
    spec = importlib.util.spec_from_file_location('check_removal', TOOL)
    cr = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(cr)
    cr.os = _OS()
    sys.argv = [TOOL] + sys.argv[1:]
    cr.main()


if __name__ == '__main__':
    main()

"""How a table over several sums is looked up in steps (the compiler's rule, with the weaker rule for classes).

The sums are taken one after the other.  First the values of every sum are put into classes, then the class of the sums so far and the class of the next
sum are joined to one number (at most 256 values), which is put into classes again.  Two values may share a class if no combination of the other
numbers that occurs with BOTH gives different answers; a value joins the first class with all of whose members it agrees, in increasing order.  When the
values of one sum are put into classes, the sums before it already stand as classes; so every step keeps the answers of all combinations that occur.
"""
import numpy as np

WIDTH = 256


def code(columns, n):
    g = np.zeros(n, dtype=np.int64)
    for c in columns:
        _, g = np.unique(g * (int(c.max()) + 1) + c, return_inverse=True)
        g = g.ravel()
    return g


def first_fit(v, rest, y):
    """v: values 0 ... k-1 of the combinations; rest: a number for the other sums; y: answers.  Returns class of every value."""
    order = np.lexsort((rest, v))
    v2, r2, y2 = v[order], rest[order], y[order]
    starts = np.flatnonzero(np.concatenate([[True], v2[1:] != v2[:-1]])).tolist() + [len(v2)]
    size, classes, out = int(rest.max()) + 1, [], np.zeros(int(v.max()) + 1, dtype=np.int64)
    for a, b in zip(starts, starts[1:]):
        r, l = r2[a:b], y2[a:b]
        for i, c in enumerate(classes):
            have = c[r]
            if not np.any((have >= 0) & (have != l)):
                c[r] = l
                out[v2[a]] = i
                break
        else:
            if len(classes) > WIDTH:
                return None
            c = np.full(size, -1, dtype=np.int32)
            c[r] = l
            classes.append(c)
            out[v2[a]] = len(classes) - 1
    return out


def plan(S, y, order):
    """S: the sums of all combinations that occur, one row each; y: their answers (0, 1, ...).  (largest joint number, classes of each sum, classes after each step), or None and the reason."""
    n, cols = len(y), []
    for j in order:
        _, c = np.unique(S[:, j], return_inverse=True)
        cols.append(c.ravel().astype(np.int64))
    for i in range(len(cols)):
        t = first_fit(cols[i], code(cols[:i] + cols[i + 1:], n), y)
        if t is None:
            return None, "a sum with more than %d classes" % WIDTH
        cols[i] = t[cols[i]]
    sizes = [int(c.max()) + 1 for c in cols]
    most, acc, after = sizes[0], cols[0], []
    for k in range(1, len(cols)):
        joint = (int(acc.max()) + 1) * sizes[k]
        if joint > WIDTH:
            return None, "%d x %d classes" % (int(acc.max()) + 1, sizes[k])
        most = max(most, joint)
        both = acc * sizes[k] + cols[k]
        t = first_fit(both, code(cols[k + 1:], n) if k + 1 < len(cols) else np.zeros(n, dtype=np.int64), y)
        if t is None:
            return None, "a step with more than %d classes" % WIDTH
        acc = t[both]
        after.append(int(acc.max()) + 1)
    if len(cols) == 1:
        t = first_fit(acc, np.zeros(n, dtype=np.int64), y)
        acc = t[acc]
    last = int(acc.max()) + 1
    for c in range(last):                                                       # the finished steps against the table, on every combination that occurs
        assert len(np.unique(y[acc == c])) == 1
    return dict(most=most, sizes=sizes, after=after, last=last), None


def strict(S, y, order):
    """The rule of the compiler as it is frozen: two values share a class only if they also OCCUR with the same values of the other sums.  Same results as plan()."""
    n, cols = len(y), []
    for j in order:
        _, c = np.unique(S[:, j], return_inverse=True)
        cols.append(c.ravel().astype(np.int64))
    noise = np.uint64(0x9E3779B97F4A7C15), np.uint64(0xC2B2AE3D27D4EB4F), np.uint64(0x94D049BB133111EB)

    def classes(v, rest):
        r = code(rest + [y], n).astype(np.uint64) + np.uint64(1)
        h = r * noise[0]
        h = (h ^ (h >> np.uint64(29))) * noise[1]
        h = (h ^ (h >> np.uint64(32))) * noise[2]
        h ^= h >> np.uint64(31)
        order = np.lexsort((h, v))
        v2, h2 = v[order], h[order]
        keep = np.concatenate([[True], (v2[1:] != v2[:-1]) | (h2[1:] != h2[:-1])])
        k = int(v.max()) + 1
        s, c = np.zeros(k, dtype=np.uint64), np.zeros(k, dtype=np.int64)
        np.add.at(s, v2[keep], h2[keep])
        np.add.at(c, v2[keep], 1)
        _, new = np.unique(np.stack([s, c.astype(np.uint64)], 1), axis=0, return_inverse=True)
        return new.ravel()[v]
    red = [classes(cols[k], cols[:k] + cols[k + 1:]) for k in range(len(cols))]
    sizes = [int(np.unique(r).size) for r in red]
    red = [np.unique(r, return_inverse=True)[1].ravel() for r in red]
    most, acc, after = sizes[0], red[0], []
    for k in range(1, len(red)):
        joint = (int(acc.max()) + 1) * sizes[k]
        if joint > WIDTH:
            return None, "%d x %d classes" % (int(acc.max()) + 1, sizes[k])
        most = max(most, joint)
        acc = classes(acc * sizes[k] + red[k], red[k + 1:])
        _, acc = np.unique(acc, return_inverse=True)
        acc = acc.ravel()
        after.append(int(acc.max()) + 1)
    return dict(most=most, sizes=sizes, after=after, last=int(acc.max()) + 1), None

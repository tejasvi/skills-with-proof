"""Runs a plain Python function and writes down the whole numbers that it works with.

The text of the function is rewritten: every sum, product, division, remainder, comparison and call is passed through a small recorder that keeps the
value and gives it on unchanged.  Nothing about the function's answers changes.  From the record store.py finds the numbers that are sums over the
characters of the input; a table over a few such sums can be stored even if a table over the characters cannot.
"""
import ast
from fractions import Fraction

MOST = 24                                                     # so many values of one place in the text are kept (loops)


class Rewrite(ast.NodeTransformer):
    def __init__(self):
        self.n = 0
        self.constants = set()

    def number(self):
        self.n += 1
        return ast.Constant(self.n)

    def call(self, name, *args):
        return ast.Call(func=ast.Name(id=name, ctx=ast.Load()), args=list(args), keywords=[])

    def visit_BinOp(self, node):
        self.generic_visit(node)
        kind = {ast.Mod: "mod", ast.FloorDiv: "floor", ast.Div: "div"}.get(type(node.op))
        if kind:
            return self.call("_watch_" + kind, self.number(), node.left, node.right)
        if isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
            return self.call("_watch", self.number(), node)
        return node

    def visit_Compare(self, node):
        self.generic_visit(node)
        left, parts = node.left, []
        if len(node.ops) == 1 and isinstance(node.ops[0], (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq)):
            return self.call("_watch_compare", self.number(), ast.Constant(type(node.ops[0]).__name__), left, node.comparators[0])
        names = [type(o).__name__ for o in node.ops]
        if all(n in ("Lt", "LtE", "Gt", "GtE", "Eq", "NotEq") for n in names):
            return self.call("_watch_chain", self.number(), ast.Constant(tuple(names)), left, *node.comparators)
        return node

    def visit_Call(self, node):
        self.generic_visit(node)
        return self.call("_watch", self.number(), node)

    def visit_Subscript(self, node):
        self.generic_visit(node)
        return self.call("_watch", self.number(), node) if isinstance(node.ctx, ast.Load) else node

    def visit_Constant(self, node):
        v = node.value
        if type(v) in (int, float) and abs(v) < 10 ** 7:
            self.constants.add(Fraction(str(v)))
        elif type(v) is str and v.isdecimal() and len(v) <= 6:
            self.constants.add(Fraction(int(v)))
        return node

    def visit_JoinedStr(self, node):                          # texts are left as they are
        return node

    def visit_AugAssign(self, node):
        if isinstance(node.target, ast.Name):                 # x += y is written as x = x + y
            return self.visit(ast.Assign(targets=[ast.Name(id=node.target.id, ctx=ast.Store())], value=ast.BinOp(left=ast.Name(id=node.target.id, ctx=ast.Load()), op=node.op, right=node.value)))
        node.value = self.visit(node.value)
        return node

    def visit_AnnAssign(self, node):
        if node.value is not None:
            node.value = self.visit(node.value)
        return node

    def visit_arguments(self, node):
        return node


class Watched:
    """The function answer(x) of a program text, with and without the recorder."""
    def __init__(self, text):
        self.plain = {"__name__": "program"}
        exec(compile(text, "program", "exec"), self.plain)
        self.f = self.plain.get("answer")
        self.example = self.plain.get("example")
        self.log = None
        try:
            tree, r = ast.parse(text), Rewrite()
            tree = ast.fix_missing_locations(r.visit(tree))
            self.own = {"__name__": "program", "_watch": self.watch, "_watch_mod": self.mod, "_watch_floor": self.floor, "_watch_div": self.div, "_watch_compare": self.compare, "_watch_chain": self.chain}
            exec(compile(tree, "program", "exec"), self.own)
            self.constants, self.watched = r.constants, self.own.get("answer")
        except Exception:
            self.constants, self.watched = set(), None

    def keep(self, key, value):
        if self.log is None or type(value) not in (int, float, Fraction, bool):
            return
        n = self.count.get(key, 0)
        if n < MOST:
            self.count[key] = n + 1
            self.log[key + (n,)] = value

    def watch(self, i, value):
        if type(value) is str and len(value) == 1:
            self.keep((i, "char"), ord(value))
        elif type(value) is str and value.isdecimal() and len(value) <= 9:
            self.keep((i, "digits"), int(value))
        else:
            self.keep((i, "value"), value)
        return value

    def mod(self, i, a, b):
        r = a % b
        if type(a) in (int, float, Fraction) and type(b) is int and b > 1:
            self.keep((i, "mod", b), a)
        self.keep((i, "value"), r)
        return r

    def floor(self, i, a, b):
        r = a // b
        if type(a) in (int, float, Fraction) and type(b) in (int, float) and b > 0:
            self.keep((i, "floor", b), a)
        self.keep((i, "value"), r)
        return r

    def div(self, i, a, b):
        r = a / b
        if type(a) in (int, float, Fraction) and type(b) in (int, float, Fraction):
            self.keep((i, "over"), a)
            self.keep((i, "under"), b)
        self.keep((i, "value"), r)
        return r

    def pair(self, i, k, op, a, b):
        if type(a) in (int, float, Fraction, bool) and type(b) in (int, float, Fraction, bool):
            self.keep((i, "compare", k, op), a - b)
        elif type(a) is str and type(b) is str:
            if len(a) == 1 and len(b) == 1:
                self.keep((i, "compare", k, op), ord(a) - ord(b))
            elif a.isdecimal() and b.isdecimal() and len(a) == len(b) <= 9:
                self.keep((i, "compare", k, op), int(a) - int(b))

    def compare(self, i, op, a, b):
        self.pair(i, 0, op, a, b)
        return (a < b if op == "Lt" else a <= b if op == "LtE" else a > b if op == "Gt" else a >= b if op == "GtE" else a == b if op == "Eq" else a != b)

    def chain(self, i, ops, *values):
        result = True
        for k, op in enumerate(ops):
            result = self.compare_quiet(op, values[k], values[k + 1]) and result
            self.pair(i, k, op, values[k], values[k + 1])
        return result

    @staticmethod
    def compare_quiet(op, a, b):
        return (a < b if op == "Lt" else a <= b if op == "LtE" else a > b if op == "Gt" else a >= b if op == "GtE" else a == b if op == "Eq" else a != b)

    def record(self, x):
        """{place in the text: number} for one input, or None if the function fails there."""
        self.log, self.count = {}, {}
        try:
            self.watched(x)
            return self.log
        except Exception:
            return None
        finally:
            self.log = None

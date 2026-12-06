"""Parse a btor2lean-generated Lean model into SMT-LIB terms (bitvector only, no arrays).

Exposes `Model(path)` with:
  states: [(name, width)], inputs: [(name, width)]
  init[name]   -> SMT term over o_*/i_* (oracle/input vars)
  next[name]   -> SMT term over s_*/i_*
  constraint   -> SMT Bool term over s_*/i_*
  bad          -> SMT Bool term over s_*/i_*
Variables are named <prefix>_<k> where k is the field index.
"""
import re

TOK = re.compile(r"\s*(«[^»]*»|\(|\)|0x[0-9a-fA-F]+#\d+|\d+#\d+|\d+|[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*|\.|~~~|&&&|\|\|\||\^\^\^|<<<|==|\|\||&&|:=|:|\+|-|\*)")


def tokenize(s):
    out, pos = [], 0
    s = s.strip()
    while pos < len(s):
        m = TOK.match(s, pos)
        if not m or m.end() == pos:
            raise ValueError(f"cannot tokenize at {s[pos:pos+40]!r}")
        out.append(m.group(1))
        pos = m.end()
    return out


class Parser:
    def __init__(self, toks, env):
        self.t, self.p, self.env = toks, 0, env  # env: name -> (kind, width, smt)

    def peek(self, k=0):
        return self.t[self.p + k] if self.p + k < len(self.t) else None

    def eat(self, x=None):
        if x == ")" and self.peek() == ":":
            # type ascription `(e : BitVec w)`; the width is already tracked
            assert self.t[self.p + 1] == "BitVec", self.t[self.p + 1]
            self.p += 3
        tok = self.t[self.p]
        if x is not None and tok != x:
            raise ValueError(f"expected {x}, got {tok} near {' '.join(self.t[self.p-5:self.p+5])}")
        self.p += 1
        return tok

    # a term is ('bv', w, smt) or ('bool', None, smt)
    def atom(self):
        tok = self.peek()
        if tok == "(":
            return self.paren()
        if re.fullmatch(r"(0x[0-9a-fA-F]+|\d+)#\d+", tok):
            self.eat()
            v, w = tok.split("#"); v, w = int(v, 0), int(w)
            return ("bv", w, f"(_ bv{v % (1 << w)} {w})")
        if tok in ("true", "false"):
            self.eat()
            return ("bool", None, tok)
        if tok in ("s", "i", "o") and self.peek(1) == ".":
            self.eat(); self.eat(".")
            name = self.eat()
            return self.env[(tok, name)]
        if re.fullmatch(r"[A-Za-z_]\w*", tok) and tok in self.env:
            self.eat()
            return self.env[tok]
        raise ValueError(f"unexpected token {tok}")

    def paren(self):
        self.eat("(")
        tok = self.peek()
        if tok == "if":
            self.eat()
            c = self.expr()
            self.eat("then"); a = self.expr()
            self.eat("else"); b = self.expr()
            self.eat(")")
            return (a[0], a[1], f"(ite {bool_of(c)} {a[2]} {b[2]})")
        if tok == "~~~":
            self.eat(); a = self.expr(); self.eat(")")
            return ("bv", a[1], f"(bvnot {a[2]})")
        if tok == "-":
            self.eat(); a = self.expr(); self.eat(")")
            return ("bv", a[1], f"(bvneg {a[2]})")
        if tok and tok.startswith("BitVec."):
            f = self.eat()[7:]
            if f == "ofBool":
                a = self.expr(); self.eat(")")
                return ("bv", 1, f"(ite {bool_of(a)} #b1 #b0)")
            if f == "extractLsb":
                hi, lo = int(self.eat()), int(self.eat()); a = self.expr(); self.eat(")")
                return ("bv", hi - lo + 1, f"((_ extract {hi} {lo}) {a[2]})")
            if f in ("zeroExtend", "signExtend"):
                w = int(self.eat()); a = self.expr(); self.eat(")")
                op = "zero_extend" if f == "zeroExtend" else "sign_extend"
                if w >= a[1]:
                    return ("bv", w, f"((_ {op} {w - a[1]}) {a[2]})")
                return ("bv", w, f"((_ extract {w-1} 0) {a[2]})")
            if f in ("ushiftRight", "sshiftRight"):
                a = self.expr(); b = self.tonat(); self.eat(")")
                op = "bvlshr" if f == "ushiftRight" else "bvashr"
                return ("bv", a[1], f"({op} {a[2]} {fit(b, a[1])})")
            a = self.expr(); b = self.expr(); self.eat(")")
            if f == "append":
                return ("bv", a[1] + b[1], f"(concat {a[2]} {b[2]})")
            cmp = {"ult": "bvult", "ule": "bvule", "slt": "bvslt", "sle": "bvsle"}
            if f in cmp:
                return ("bool", None, f"({cmp[f]} {a[2]} {b[2]})")
            arith = {"smtUDiv": "bvudiv", "smtSDiv": "bvsdiv", "umod": "bvurem", "srem": "bvsrem",
                     "smod": "bvsmod"}
            if f in arith:
                return ("bv", a[1], f"({arith[f]} {a[2]} {b[2]})")
            raise ValueError(f"unknown BitVec function {f}")
        a = self.expr()
        if self.peek() == ")":
            self.eat()
            return a
        op = self.eat()
        if op == "<<<":
            b = self.tonat(); self.eat(")")
            return ("bv", a[1], f"(bvshl {a[2]} {fit(b, a[1])})")
        b = self.expr()
        self.eat(")")
        if op == "==":
            if a[0] == "bool":
                return ("bool", None, f"(= {a[2]} {b[2]})")
            return ("bool", None, f"(= {a[2]} {b[2]})")
        binop = {"+": "bvadd", "-": "bvsub", "*": "bvmul", "&&&": "bvand", "|||": "bvor", "^^^": "bvxor"}
        if op in binop:
            return ("bv", a[1], f"({binop[op]} {a[2]} {b[2]})")
        if op in ("||", "&&"):
            return ("bool", None, f"({'or' if op == '||' else 'and'} {bool_of(a)} {bool_of(b)})")
        raise ValueError(f"unknown op {op}")

    def tonat(self):
        # `(B).toNat`
        self.eat("(")
        b = self.expr()
        self.eat(")")
        self.eat(".")
        self.eat("toNat")
        return b

    def expr(self):
        a = self.atom()
        # top-level `||` / `&&` chains (bad / constraint bodies)
        while self.peek() in ("||", "&&"):
            op = self.eat()
            b = self.atom()
            a = ("bool", None, f"({'or' if op == '||' else 'and'} {bool_of(a)} {bool_of(b)})")
        return a


def bool_of(t):
    return t[2] if t[0] == "bool" else f"(= {t[2]} #b1)"


def fit(b, w):
    """Shift amount `b` (any width) as a w-bit value with the same Nat value, saturating."""
    bw = b[1]
    if bw == w:
        return b[2]
    if bw < w:
        return f"((_ zero_extend {w - bw}) {b[2]})"
    # if the amount does not fit in w bits, the shift result is 0 (or sign fill); saturate to w
    hi = f"((_ extract {bw-1} {w}) {b[2]})"
    sat = f"(_ bv{w if w < (1 << w) else (1 << w) - 1} {w})"
    return f"(ite (= {hi} (_ bv0 {bw - w})) ((_ extract {w-1} 0) {b[2]}) {sat})"


def fields(src, struct):
    """Fields of a structure as (name, width), flattening `$Chunk` sub-structures."""
    body = src.split(f"structure {struct} where\n", 1)[1].split("\n\n", 1)[0]
    out = []
    for m in re.finditer(r"(«[^»]*») : (?:BitVec (\d+)|(\S+))", body):
        out += [(m.group(1), int(m.group(2)))] if m.group(2) else fields(src, m.group(3))
    return out


def section(src, start, end):
    return src[src.index(start) + len(start):src.index(end)]


class Model:
    def __init__(self, path):
        src = open(path).read()
        self.states = fields(src, "State")
        self.inputs = fields(src, "Input")
        self.decls = []
        base = {}
        for k, (n, w) in enumerate(self.states):
            for pre in ("s", "o"):
                base[(pre, n)] = ("bv", w, f"{pre}_{k}")
        for k, (n, w) in enumerate(self.inputs):
            base[("i", n)] = ("bv", w, f"i_{k}")
        self.base = base
        sysdef = src[src.index("_sys : TransSys"):]
        self.init = self._record(section(sysdef, "init := fun (o : State) (i : Input) =>", "next := "), "o")
        self.next = self._record(section(sysdef, "next := fun (s : State) (i : Input) =>", "constraint := "), "s")
        self.constraint = self._pred(section(sysdef, "constraint := fun (s : State) (i : Input) =>", "bad := "))
        self.bad = self._pred(section(sysdef, "bad := fun (s : State) (i : Input) =>", "\n}\n"))

    def _lets(self, body, tag):
        """Return (env, rest, let-defs) after parsing leading `let` lines."""
        env = dict(self.base)
        defs = []
        lines = body.strip().strip("(").strip().split("\n")
        rest = []
        for ln in lines:
            m = re.match(r"\s*let (t\d+) : BitVec (\d+) := (.*)$", ln)
            if m:
                name, w, e = m.group(1), int(m.group(2)), m.group(3)
                t = Parser(tokenize(e), env).expr()
                fn = f"{tag}_{name}"
                defs.append((fn, w, t[2]))
                env[name] = ("bv", w, fn)
            else:
                rest.append(ln)
        return env, "\n".join(rest), defs

    def _record(self, body, tag):
        env, rest, defs = self._lets(body, tag)
        self.decls += [(tag, d) for d in defs]
        out = {}
        for m in re.finditer(r"^\s*(«[^»]*») := (.*)$", rest, re.M):
            if m.group(2).strip() == "{":
                continue  # `«$cK» := {` opens a chunk sub-record
            out[m.group(1)] = Parser(tokenize(m.group(2)), env).expr()[2]
        return out

    def _pred(self, body):
        body = body.strip().rstrip(",").strip()
        assert body.startswith("(") and body.endswith(")")
        env, rest, defs = self._lets(body[1:-1], f"p{len(self.decls)}")
        self.decls += [("p", d) for d in defs]
        return bool_of(Parser(tokenize(rest.strip()), env).expr())

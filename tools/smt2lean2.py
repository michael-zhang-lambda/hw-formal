"""SMT candidates over S(k) -> Lean Prop, with width inference.
Supports =, and, =>, not, true, bvule/bvult/bvsle/bvslt, extract, concat, bvadd, zero_extend, (_ bvN W), #b literals."""
import re, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean2smt import fields
names = fields(open(sys.argv[1]).read(), "State")   # list of (lean_name, width)
def parse(s):
    toks = re.findall(r"\(|\)|[^\s()]+", s); pos = 0
    def go():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == "(":
            out = []
            while toks[pos] != ")": out.append(go())
            pos += 1; return out
        return t
    return go()
def term(t):
    """returns (lean, width)"""
    if isinstance(t, str):
        if t.startswith("#b"): return f"{int(t[2:], 2)}#{len(t) - 2}", len(t) - 2
        raise ValueError(t)
    if t[0] == "S": raise ValueError(t)
    if t[0] == "_" and t[1].startswith("bv"): return f"{t[1][2:]}#{t[2]}", int(t[2])
    h = t[0]
    if isinstance(h, list) and h[0] == "_" and h[1] == "extract":
        a, w = term(t[1]); hi, lo = int(h[2]), int(h[3]); return f"(BitVec.extractLsb {hi} {lo} {a})", hi - lo + 1
    if isinstance(h, list) and h[0] == "_" and h[1] == "zero_extend":
        a, w = term(t[1]); n = int(h[2]); return f"(BitVec.zeroExtend {w + n} {a})", w + n
    if h == "concat":
        a, wa = term(t[1]); b, wb = term(t[2]); return f"({a} ++ {b})", wa + wb
    if h == "bvadd":
        a, w = term(t[1]); b, _ = term(t[2]); return f"({a} + {b})", w
    raise ValueError(t)
def sref(t):
    m = re.fullmatch(r"S\((\d+)\)", t)
    return m
def prop(t):
    if t == "true": return "True"
    h = t[0]
    if h == "and": return "(" + " ∧ ".join(prop(x) for x in t[1:]) + ")"
    if h == "=>": return f"({prop(t[1])} → {prop(t[2])})"
    if h == "not": return f"¬{prop(t[1])}"
    if h == "=":
        a, _ = term(t[1]); b, _ = term(t[2]); return f"{a} = {b}"
    if h in ("bvule", "bvult", "bvsle", "bvslt"):
        a, _ = term(t[1]); b, _ = term(t[2]); return f"(BitVec.{h[2:]} {a} {b} = true)"
    raise ValueError(t)
def fix(s):  # turn S(k) into a pseudo-token the parser keeps whole
    return re.sub(r"S\((\d+)\)", r"S_\1", s)
_term = term
def term(t):  # noqa: F811
    if isinstance(t, str) and t.startswith("S_"):
        k = int(t[2:]); return f"s.{names[k][0]}", names[k][1]
    return _term(t)
lines = [l for l in open(sys.argv[2]).read().splitlines() if l.strip()]
print(" ∧\n  ".join(prop(parse(fix(l))) for l in lines))

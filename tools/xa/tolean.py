"""tolean.py CANDS > inv.lean : SMT candidates (S(k), Q(N)) -> Lean `Inv` for xepic_a12."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import re, sys
sys.path.insert(0, _TOOLS)
from hou import m
SN = [n for n, _ in m.states]; SW = [w for _, w in m.states]
QF = {328: ("«_state_884»", None), 130: ("«_state_887»", None), 138: ("«_state_900»", None), 135: ("«_state_903»", "lo2")}
def parse(s):
    toks = re.findall(r"S\(\d+\)|Q\(\d+\)|\(|\)|[^\s()]+", s); pos = [0]
    def go():
        t = toks[pos[0]]; pos[0] += 1
        if t != "(": return t
        out = []
        while toks[pos[0]] != ")": out.append(go())
        pos[0] += 1; return out
    return go()
def term(t):
    if isinstance(t, str):
        if t.startswith("#b"): return f"{int(t[2:], 2)}#{len(t)-2}", len(t) - 2
        if t.startswith("#x"): return f"{int(t[2:], 16)}#{4*(len(t)-2)}", 4 * (len(t) - 2)
        g = re.fullmatch(r"S\((\d+)\)", t)
        if g: k = int(g.group(1)); return f"s.{SN[k]}", SW[k]
        g = re.fullmatch(r"Q\((\d+)\)", t)
        if g:
            f, kind = QF[int(g.group(1))]
            if kind == "lo2": return f"(if BitVec.extractLsb 1 0 (Nq s).{f} = 3#2 then 1#1 else 0#1)", 1
            return f"(Nq s).{f}", dict(zip(SN, SW))[f]
        raise ValueError(t)
    h = t[0]
    if h == "_": return f"{t[1][2:]}#{t[2]}", int(t[2])
    if isinstance(h, list):
        if h[1] == "extract":
            a, _ = term(t[1]); hi, lo = int(h[2]), int(h[3]); return f"(BitVec.extractLsb {hi} {lo} {a})", hi - lo + 1
        if h[1] == "zero_extend":
            a, w = term(t[1]); n = int(h[2]); return f"(BitVec.zeroExtend {w+n} {a})", w + n
        raise ValueError(h)
    if h == "concat":
        xs = [term(a) for a in t[1:]]; return "(" + " ++ ".join(x for x, _ in xs) + ")", sum(w for _, w in xs)
    if h in ("bvadd", "bvand", "bvsub"):
        op = {"bvadd": "+", "bvand": "&&&", "bvsub": "-"}[h]
        xs = [term(a) for a in t[1:]]; return "(" + f" {op} ".join(x for x, _ in xs) + ")", xs[0][1]
    if h == "ite":
        a, w = term(t[2]); b, _ = term(t[3]); return f"(if {prop(t[1])} then {a} else {b})", w
    raise ValueError(t)
def prop(t):
    if t == "true": return "True"
    h = t[0]
    if h == "and": return "(" + " ∧ ".join(prop(a) for a in t[1:]) + ")"
    if h == "or": return "(" + " ∨ ".join(prop(a) for a in t[1:]) + ")"
    if h == "=>": return f"({prop(t[1])} → {prop(t[2])})"
    if h == "not": return f"¬{prop(t[1])}"
    if h == "=": return f"({term(t[1])[0]} = {term(t[2])[0]})"
    ops = {"bvule": "≤", "bvult": "<"}
    if h in ops: return f"({term(t[1])[0]} {ops[h]} {term(t[2])[0]})"
    if h == "bvuge": return f"({term(t[2])[0]} ≤ {term(t[1])[0]})"
    raise ValueError(t)
cands = [l.strip() for l in open(sys.argv[1]) if l.strip()]
inp = ", ".join(f"{n} := 0" for n, _ in m.inputs)
print("/-- All-zero input: no response, no request grant, no branch. -/")
print(f"def qi : Input := {{ {inp} }}\n")
print("/-- What the fetch unit's registers present with no input activity (the quiet output). -/")
print("def Nq (s : State) : State := xepic_a12_sys.next s qi\n")
print("def Inv (s : State) : Prop :=")
print(" ∧\n".join("  " + prop(parse(c)) for c in cands))

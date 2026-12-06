"""Convert Houdini SMT candidates (over S(k)) into a Lean proposition over `s`."""
import re, sys
sys.path.insert(0, __import__("os").path.dirname(__file__))
from lean2smt import fields
names = fields(open(sys.argv[1]).read(), "State")
def term(t):
    t = t.strip()
    m = re.fullmatch(r"S\((\d+)\)", t)
    if m: return f"s.{names[int(m.group(1))][0]}"
    m = re.fullmatch(r"\(_ bv(\d+) (\d+)\)", t); 
    if m: return f"{m.group(1)}#{m.group(2)}"
    if t == "#b1": return "1#1"
    if t == "#b0": return "0#1"
    raise ValueError(t)
def args(s):
    out, d, cur = [], 0, ""
    for c in s:
        if c == "(": d += 1
        if c == ")": d -= 1
        if c == " " and d == 0:
            if cur: out.append(cur); cur = ""
            continue
        cur += c
    if cur: out.append(cur)
    return out
def prop(c):
    c = c.strip()
    assert c[0] == "(" and c[-1] == ")"
    head, *rest = args(c[1:-1])
    if head == "=": return f"{term(rest[0])} = {term(rest[1])}"
    if head == "and": return "(" + " ∧ ".join(prop(x) for x in rest) + ")"
    if head == "=>": return f"({prop(rest[0])} → {prop(rest[1])})"
    raise ValueError(c)
cs = [l for l in open(sys.argv[2]) if l.strip()]
print(" ∧\n  ".join(prop(c) for c in cs) if cs else "True")

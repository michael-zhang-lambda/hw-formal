"""Convert a btor2 witness (single bad) into Lean `cex_o` and `cex_inp`, reading the
State/Input layout (including `$Chunk` sub-structures) from the generated Lean file.
usage: wit2lean.py MODEL.lean WITNESS"""
import re, sys
src = open(sys.argv[1]).read()

def layout(struct):
    """List of field widths, or nested lists for chunk sub-structures."""
    body = src.split(f"structure {struct} where\n", 1)[1].split("\n\n", 1)[0]
    out = []
    for m in re.finditer(r"«[^»]*» : (BitVec (\d+)|(\S+))", body):
        out.append(int(m.group(2)) if m.group(2) else layout(m.group(3)))
    return out

def flat(lay):
    return [w for x in lay for w in (flat(x) if isinstance(x, list) else [x])]

def lit(lay, vals, it):
    parts = []
    for x in lay:
        if isinstance(x, list):
            parts.append(lit(x, vals, it))
        else:
            k = next(it); parts.append(f"{vals.get(k, 0)}#{x}")
    return "⟨" + ", ".join(parts) + "⟩"

lines = [l.strip() for l in open(sys.argv[2]) if l.strip()]
state, frames, cur = {}, [], None
for l in lines[2:]:
    if l == ".": break
    if l.startswith("#"): cur = state; continue
    if l.startswith("@"): cur = {}; frames.append(cur); continue
    idx, val = l.split()[:2]
    cur[int(idx)] = int(val, 2)
S, I = layout("State"), layout("Input")
n = len(frames) - 1
print("/-- Oracle for uninitialized states (from the BMC witness). -/")
print(f"def cex_o : State := {lit(S, state, iter(range(len(flat(S)))))}\n")
print(f"/-- Counterexample inputs (from the BMC witness); the bad state is reached at step {n}. -/")
print("def cex_inp : Nat → Input := fun k =>")
for k, f in enumerate(frames[:-1]):
    print(f"  {'if' if k == 0 else 'else if'} k = {k} then {lit(I, f, iter(range(len(flat(I)))))}")
print(f"  else {lit(I, frames[-1], iter(range(len(flat(I)))))}")

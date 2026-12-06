"""Houdini that logs which candidates drop in each round (init phase and step phase)."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, os
sys.path.insert(0, _TOOLS)
model, cfile = sys.argv[1], sys.argv[2]
sys.argv = [sys.argv[0], model]; os.environ['PAIRS'] = '0'
src = open(_os.path.join(_TOOLS, 'houdini.py')).read().split('# --- candidates')[0]
exec(src)
cands = [l.strip() for l in open(cfile) if l.strip() and not l.startswith(';')]
tag = {c: f"#{j}" for j, c in enumerate(cands)}
def rounds(cands, pre, post, label):
    r = 0
    while True:
        r += 1
        defs = [f"(define-fun c_{j} () Bool {inst(c, post)})" for j, c in enumerate(cands)]
        global HDR
        saved = HDR; HDR = HDR + "\n" + "\n".join(defs)
        res, mdl = solve(pre(cands) + ["(not (and " + " ".join(f"c_{j}" for j in range(len(cands))) + " true))"], [f"c_{j}" for j in range(len(cands))])
        HDR = saved
        if res == "unsat": return cands
        f = set(int(x) for x in re.findall(r"\(c_(\d+) false\)", mdl))
        print(f"[{label} r{r}] drop " + " ".join(tag[cands[j]] for j in sorted(f)), flush=True)
        cands = [c for j, c in enumerate(cands) if j not in f]
init_eqs = [f"(= s_{k} z_{k})" for k in range(N)]
cands = rounds(cands, lambda cs: init_eqs + [m.constraint], "s", "init")
cands = rounds(cands, lambda cs: [inst(c, "s") for c in cs] + [m.constraint], "n", "step")
res, _ = solve([inst(c, "s") for c in cands] + [m.constraint, m.bad])
print("SAFE" if res == "unsat" else "NOT SUFFICIENT", len(cands))
open(cfile + ".surv", "w").write("\n".join(cands) + "\n")

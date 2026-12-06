"""ctiat.py CANDS IDX: replay Houdini until IDX drops; write the alive set to CANDS.at, then run cti.py on it."""
import os, sys, re, subprocess
from hou import *
cfile, target = sys.argv[1], int(sys.argv[2]); cands = load(cfile); tc = cands[target]
init_eqs = [f"(= s_{k} z_{k})" for k in range(N)]
def run(cs, pre, post):
    while True:
        defs = "\n".join(f"(define-fun c_{j} () Bool {inst(c, post)})" for j, c in enumerate(cs))
        res, mdl = solve(pre(cs) + ["(not (and " + " ".join(f"c_{j}" for j in range(len(cs))) + " true))"], [f"c_{j}" for j in range(len(cs))], defs)
        if res == "unsat": return cs, False
        f = set(int(x) for x in re.findall(r"\(c_(\d+) false\)", mdl))
        if tc in [cs[j] for j in f]: return cs, True
        cs = [c for j, c in enumerate(cs) if j not in f]
cs, hit = run(cands, lambda cs: init_eqs + [m.constraint], "s")
if hit: print("dropped at init"); sys.exit()
cs, hit = run(cs, lambda cs: [inst(c, "s") for c in cs] + [m.constraint], "n")
if not hit: print("target survives"); sys.exit()
open(cfile + ".at", "w").write("\n".join(cs) + "\n")
subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)), "cti.py"), cfile, str(target), cfile + ".at"])

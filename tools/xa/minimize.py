"""minimize.py SURV: safety unsat core closed under next-step cores. Writes SURV.min"""
import sys, re, os, subprocess, tempfile
from hou import *
I = load(sys.argv[1])
def core(goal):
    q = HDR.replace("(set-option :produce-models true)", "(set-option :produce-unsat-cores true)") + "\n"
    q += "\n".join(f"(assert (! {inst(c, 's')} :named p{j}))" for j, c in enumerate(I))
    q += f"\n(assert {m.constraint})\n(assert {goal})\n(check-sat)\n(get-unsat-core)\n"
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as f: f.write(q)
    r = subprocess.run(["bitwuzla", f.name], capture_output=True, text=True, timeout=7200); os.unlink(f.name)
    assert r.stdout.startswith("unsat"), r.stdout[:200] + r.stderr[:500]
    return {int(x) for x in re.findall(r"p(\d+)", r.stdout.split("\n", 1)[1])}
J = core(m.bad); print("safety core", len(J), flush=True); done = set()
while True:
    todo = sorted(J - done)
    if not todo: break
    J |= core("(not (and " + " ".join(inst(I[j], 'n') for j in todo) + " true))"); done |= set(todo)
    print("closure", len(J), flush=True)
init_eqs = [f"(= s_{k} z_{k})" for k in range(N)]
Jl = [I[j] for j in sorted(J)]
r1, _ = solve(init_eqs + [m.constraint, "(not (and " + " ".join(inst(c, 's') for c in Jl) + " true))"])
r2, _ = solve([inst(c, 's') for c in Jl] + [m.constraint, "(not (and " + " ".join(inst(c, 'n') for c in Jl) + " true))"])
r3, _ = solve([inst(c, 's') for c in Jl] + [m.constraint, m.bad])
print("init", r1, "step", r2, "safe", r3)
open(sys.argv[1] + ".min", "w").write("\n".join(Jl) + "\n"); print("MIN", len(J))

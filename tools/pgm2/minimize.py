"""Shrink an inductive invariant: J := premises (unsat core) needed for safety, then close J under
'premises needed to prove J at the next step'.  Output: subset that is still inductive."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, os, subprocess, tempfile
sys.path.insert(0, _TOOLS)
model, cfile = sys.argv[1], sys.argv[2]
sys.argv = [sys.argv[0], model]; os.environ['PAIRS'] = '0'
exec(open(_os.path.join(_TOOLS, 'houdini.py')).read().split('# --- candidates')[0])
I = [l.strip() for l in open(cfile) if l.strip()]
def core(goal):
    q = HDR.replace("(set-option :produce-models true)", "(set-option :produce-unsat-cores true)") + "\n"
    q += "\n".join(f"(assert (! {inst(c, 's')} :named p{j}))" for j, c in enumerate(I))
    q += f"\n(assert {m.constraint})\n(assert {goal})\n(check-sat)\n(get-unsat-core)\n"
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as f: f.write(q)
    r = subprocess.run(["bitwuzla", f.name], capture_output=True, text=True, timeout=7200); os.unlink(f.name)
    assert r.stdout.startswith("unsat"), r.stdout[:200] + r.stderr[:500]
    return {int(x) for x in re.findall(r"p(\d+)", r.stdout.split("\n", 1)[1])}
J = core(m.bad); print("safety core", len(J), flush=True)
done = set()
while True:
    todo = sorted(J - done)
    if not todo: break
    goal = "(not (and " + " ".join(inst(I[j], 'n') for j in todo) + " true))"
    new = core(goal); done |= set(todo)
    J |= new; print("closure", len(J), flush=True)
open(cfile + ".min", "w").write("\n".join(I[j] for j in sorted(J)) + "\n")
print("MIN", len(J))

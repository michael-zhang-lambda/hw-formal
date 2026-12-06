"""Ad-hoc SMT queries over a btor2lean model. usage: smtq.py MODEL.lean 'assert1' 'assert2' ..."""
import sys, subprocess, tempfile, os, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lean2smt import Model
m = Model(sys.argv[1])
def header():
    out = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
    for k, (_, w) in enumerate(m.states):
        out += [f"(declare-const s_{k} (_ BitVec {w}))", f"(declare-const o_{k} (_ BitVec {w}))"]
    for k, (_, w) in enumerate(m.inputs):
        out.append(f"(declare-const i_{k} (_ BitVec {w}))")
    for _, (fn, w, body) in m.decls:
        out.append(f"(define-fun {fn} () (_ BitVec {w}) {body})")
    for k, (n, w) in enumerate(m.states):
        out.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})")
    out.append(f"(define-fun bad () Bool {m.bad})")
    return out
def sidx(name): return [k for k,(n,_) in enumerate(m.states) if n.strip("«»")==name][0]
asserts = [re.sub(r"S\{(\w+)\}", lambda g: f"s_{sidx(g.group(1))}", re.sub(r"N\{(\w+)\}", lambda g: f"n_{sidx(g.group(1))}", a)) for a in sys.argv[2:]]
q = "\n".join(header()) + "\n" + "\n".join(f"(assert {a})" for a in asserts) + "\n(check-sat)\n"
f = tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False); f.write(q); f.close()
r = subprocess.run(["bitwuzla", f.name], capture_output=True, text=True); os.unlink(f.name)
print(r.stdout.strip()[:2000], r.stderr[:500])

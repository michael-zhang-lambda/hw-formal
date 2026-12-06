"""Houdini for xepic_a12 with quiet-input copies Q(tN) of helper terms.
usage: hou.py CANDS            -> logs drops, writes CANDS.surv, reports SAFE/NOT SUFFICIENT
Candidates use S(k) for state k and Q(N) for helper s_tN with response inputs zeroed."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, subprocess, tempfile, os
sys.path.insert(0, _TOOLS)
from lean2smt import Model
MODEL=_os.path.join(_BENCH, 'xepic_a12.lean')
m = Model(MODEL)
W = [w for _, w in m.states]; N = len(W)
IW = [w for _, w in m.inputs]
QUIET = {k: 0 for k in range(48)}
sdecls = [(fn, w, b) for tag, (fn, w, b) in m.decls if fn.startswith('s_t')]
def hdr():
    out = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
    for k, w in enumerate(W):
        out += [f"(declare-const s_{k} (_ BitVec {w}))", f"(declare-const o_{k} (_ BitVec {w}))"]
    for k, w in enumerate(IW): out.append(f"(declare-const i_{k} (_ BitVec {w}))")
    for _, (fn, w, b) in m.decls: out.append(f"(define-fun {fn} () (_ BitVec {w}) {b})")
    for k, (n, w) in enumerate(m.states):
        out.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})")
        out.append(f"(define-fun z_{k} () (_ BitVec {w}) {m.init[n]})")
    for pre in "sn":
        for fn, w, b in sdecls:
            b2 = re.sub(r'\bs_t(\d+)\b', lambda g: f"q{pre}_t{g.group(1)}", b)
            b2 = re.sub(r'\bi_(\d+)\b', lambda g: f"(_ bv{QUIET[int(g.group(1))]} {IW[int(g.group(1))]})" if int(g.group(1)) in QUIET else g.group(0), b2)
            if pre == 'n': b2 = re.sub(r'\bs_(\d+)\b', r'n_\1', b2)
            out.append(f"(define-fun q{pre}_{fn[2:]} () (_ BitVec {w}) {b2})")
    return "\n".join(out)
HDR = hdr()
def inst(c, pre):
    c = re.sub(r"Q\((\d+)\)", lambda g: f"q{pre}_t{g.group(1)}", c)
    return re.sub(r"S\((\d+)\)", lambda g: f"{pre}_{g.group(1)}", c)
def solve(assertions, values=(), extra=""):
    q = HDR + "\n" + extra + "\n" + "\n".join(f"(assert {a})" for a in assertions) + "\n(check-sat)\n"
    if values: q += "(get-value (" + " ".join(values) + "))\n"
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as f: f.write(q)
    r = subprocess.run(["bitwuzla", f.name], capture_output=True, text=True, timeout=7200)
    os.unlink(f.name)
    lines = r.stdout.strip().split("\n")
    if r.stderr.strip() or lines[0] not in ("sat", "unsat"): raise RuntimeError(r.stdout[:2000] + r.stderr[:2000])
    return lines[0], "\n".join(lines[1:])
def load(f): return [l.strip() for l in open(f) if l.strip() and not l.startswith(';')]
def rounds(cands, pre, post, label, tag):
    r = 0
    while True:
        r += 1
        defs = "\n".join(f"(define-fun c_{j} () Bool {inst(c, post)})" for j, c in enumerate(cands))
        res, mdl = solve(pre(cands) + ["(not (and " + " ".join(f"c_{j}" for j in range(len(cands))) + " true))"], [f"c_{j}" for j in range(len(cands))] or ["true"], defs)
        if res == "unsat": return cands
        f = set(int(x) for x in re.findall(r"\(c_(\d+) false\)", mdl))
        print(f"[{label} r{r}] drop " + " ".join(tag[cands[j]] for j in sorted(f)), flush=True)
        cands = [c for j, c in enumerate(cands) if j not in f]
if __name__ == '__main__':
    cfile = sys.argv[1]; cands = load(cfile)
    tag = {c: f"#{j}" for j, c in enumerate(cands)}
    init_eqs = [f"(= s_{k} z_{k})" for k in range(N)]
    cands = rounds(cands, lambda cs: init_eqs + [m.constraint], "s", "init", tag)
    cands = rounds(cands, lambda cs: [inst(c, "s") for c in cs] + [m.constraint], "n", "step", tag)
    res, _ = solve([inst(c, "s") for c in cands] + [m.constraint, m.bad])
    print("SAFE" if res == "unsat" else "NOT SUFFICIENT", len(cands))
    open(cfile + ".surv", "w").write("\n".join(cands) + "\n")

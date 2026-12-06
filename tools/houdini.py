"""Houdini invariant search over a btor2lean model, using bitwuzla.

usage: houdini.py MODEL.lean [extra candidate file]
Prints the surviving candidate set and whether it implies safety.
Candidates are written over symbolic state names; `S(k)` is replaced by the state var.
"""
import itertools, re, subprocess, sys, tempfile, os
sys.path.insert(0, os.path.dirname(__file__))
from lean2smt import Model

m = Model(sys.argv[1])
W = [w for _, w in m.states]
N = len(W)


def header():
    out = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
    for k, w in enumerate(W):
        out += [f"(declare-const s_{k} (_ BitVec {w}))", f"(declare-const o_{k} (_ BitVec {w}))"]
    for k, (_, w) in enumerate(m.inputs):
        out.append(f"(declare-const i_{k} (_ BitVec {w}))")
    for _, (fn, w, body) in m.decls:
        out.append(f"(define-fun {fn} () (_ BitVec {w}) {body})")
    for k, (n, w) in enumerate(m.states):
        out.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})")
        out.append(f"(define-fun z_{k} () (_ BitVec {w}) {m.init[n]})")
    return out


HDR = "\n".join(header())


def inst(c, pre):
    return re.sub(r"S\((\d+)\)", lambda g: f"{pre}_{g.group(1)}", c)


def solve(assertions, values=()):
    q = HDR + "\n" + "\n".join(f"(assert {a})" for a in assertions) + "\n(check-sat)\n"
    if values:
        q += "(get-value (" + " ".join(values) + "))\n"
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False) as f:
        f.write(q)
    r = subprocess.run(["bitwuzla", f.name], capture_output=True, text=True, timeout=3600)
    os.unlink(f.name)
    lines = r.stdout.strip().split("\n")
    if lines[0] not in ("sat", "unsat"):
        raise RuntimeError(r.stdout + r.stderr)
    return lines[0], "\n".join(lines[1:])


def lit(w):
    return lambda v: f"(_ bv{v} {w})"


# --- candidates
cands = []
for a in range(N):
    cands.append(f"(= S({a}) (_ bv0 {W[a]}))")
    if W[a] == 1:
        cands.append(f"(= S({a}) #b1)")
if os.environ.get("PAIRS", "1") != "0":  # PAIRS=0 skips the all-pairs equalities
    for a, b in itertools.combinations(range(N), 2):
        if W[a] == W[b]:
            cands.append(f"(= S({a}) S({b}))")
guard = os.environ.get("GUARD")  # e.g. "2" -> also add (S(2) = 1 -> a = b)
if guard:
    g = int(guard)
    for a, b in itertools.combinations(range(N), 2):
        if W[a] == W[b] and g not in (a, b):
            cands.append(f"(=> (= S({g}) #b1) (= S({a}) S({b})))")
if len(sys.argv) > 2:
    cands += [l.strip() for l in open(sys.argv[2]) if l.strip() and not l.startswith(";")]

# --- each candidate as a named boolean, so one query can find many failures
def drop_loop(cands, pre_assert, post_pre):
    while True:
        defs = [f"(define-fun c_{j} () Bool {inst(c, post_pre)})" for j, c in enumerate(cands)]
        global HDR
        saved = HDR
        HDR = HDR + "\n" + "\n".join(defs)
        res, model = solve(pre_assert(cands) + ["(not (and " + " ".join(f"c_{j}" for j in range(len(cands))) + " true))"],
                           [f"c_{j}" for j in range(len(cands))])
        HDR = saved
        if res == "unsat":
            return cands
        falsified = set(int(x) for x in re.findall(r"\(c_(\d+) false\)", model))
        assert falsified
        cands = [c for j, c in enumerate(cands) if j not in falsified]
        print(f"  dropped {len(falsified)}, {len(cands)} left", file=sys.stderr)


init_eqs = [f"(= s_{k} z_{k})" for k in range(N)]
print(f"{len(cands)} candidates", file=sys.stderr)
cands = drop_loop(cands, lambda cs: init_eqs + [m.constraint], "s")
print(f"after init: {len(cands)}", file=sys.stderr)
cands = drop_loop(cands, lambda cs: [inst(c, "s") for c in cs] + [m.constraint], "n")
print(f"inductive: {len(cands)}", file=sys.stderr)
res, _ = solve([inst(c, "s") for c in cands] + [m.constraint, m.bad])
print("SAFE" if res == "unsat" else "NOT SUFFICIENT", file=sys.stderr)
for c in cands:
    print(c)

# --- optional greedy minimization (MINIMIZE=1): drop conjuncts while still inductive and safe
if os.environ.get("MINIMIZE") and res == "unsat":
    def ok(cs):
        a = [inst(c, "s") for c in cs] + [m.constraint]
        if solve(a + [m.bad])[0] != "unsat":
            return False
        return solve(a + ["(not (and " + " ".join(inst(c, "n") for c in cs) + " true))"])[0] == "unsat"
    keep = list(cands)
    # try the more general (shorter) candidates last so they tend to be kept
    for c in sorted(cands, key=len, reverse=True):
        trial = [x for x in keep if x != c]
        if ok(trial):
            keep = trial
    print(f"minimized: {len(keep)}", file=sys.stderr)
    print("---MIN---")
    for c in keep:
        print(c)

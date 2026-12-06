"""CTI-guided strengthening with lemmas mined from the explicit reachable set.
Candidates: unary value sets and pairwise value tables, each guarded by dve_invalid = 0.
usage: cegar.py MODEL.lean pairs.txt OUT"""
import sys, os, re, subprocess, tempfile, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from lean2smt import Model
m = Model(sys.argv[1]); W = [w for _, w in m.states]; N = len(W)
names = [n.strip('«»') for n, _ in m.states]
INV = names.index('dve_invalid')
U, P = {}, {}
for l in open(sys.argv[2]):
    p = l.split(); i, j = int(p[0]), int(p[1])
    if j == -1: U[i] = set(int(v) for v in p[2:])
    else: P[(i, j)] = set(tuple(map(int, x.split(','))) for x in p[2:])
def lit(X, k, v): return f"(= {X}_{k} (_ bv{v} {W[k]}))"
def smt(c, X):
    if c[0] == 'u':
        k = c[1]; body = "(or " + " ".join(lit(X, k, v) for v in sorted(U[k])) + " false)"
    else:
        _, i, j = c; body = "(or " + " ".join(f"(and {lit(X,i,a)} {lit(X,j,b)})" for a, b in sorted(P[(i, j)])) + " false)"
    return f"(=> (= {X}_{INV} #b0) {body})"
def hdr():
    out = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
    for k, w in enumerate(W): out.append(f"(declare-const s_{k} (_ BitVec {w}))")
    for k, (_, w) in enumerate(m.inputs): out.append(f"(declare-const i_{k} (_ BitVec {w}))")
    for _, (fn, w, body) in m.decls: out.append(f"(define-fun {fn} () (_ BitVec {w}) {body})")
    for k, (n, w) in enumerate(m.states): out.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})")
    out.append(f"(define-fun bad () Bool {m.bad})")
    return "\n".join(out)
H = hdr()
def solve(asserts, vals):
    q = H + "\n" + "\n".join(f"(assert {a})" for a in asserts) + "\n(check-sat)\n"
    if vals: q += "(get-value (" + " ".join(vals) + "))\n"
    f = tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False); f.write(q); f.close()
    r = subprocess.run(["bitwuzla", f.name], capture_output=True, text=True); os.unlink(f.name)
    ls = r.stdout.split("\n", 1)
    if ls[0] not in ("sat", "unsat"): raise RuntimeError(r.stdout + r.stderr)
    return ls[0], (ls[1] if len(ls) > 1 else "")
def parse_vals(txt):
    d = {}
    for name, val in re.findall(r"\((\w+) (#b[01]+|true|false)\)", txt):
        d[name] = val == "true" if val in ("true", "false") else int(val[2:], 2)
    return d
def violated(st):
    out = []
    for k in U:
        if st[k] not in U[k]: out.append(('u', k))
    for (i, j), t in P.items():
        if (st[i], st[j]) not in t: out.append(('p', i, j))
    return out
C = [('u', k) for k in range(N) if k != INV]
dropped = set()
it = 0
while True:
    it += 1
    nm = [f"c{j}" for j in range(len(C))]
    defs = [f"(= c{j} {smt(c, 'n')})" for j, c in enumerate(C)]
    q = [smt(c, 's') for c in C]
    # name each next-state candidate via a Bool constant
    Hs = H
    H = Hs + "\n" + "\n".join(f"(declare-const c{j} Bool)" for j in range(len(C)))
    res, txt = solve(q + defs + ["(not (and " + " ".join(nm) + " true))"], [f"s_{k}" for k in range(N)] + nm)
    H = Hs
    if res == "sat":
        d = parse_vals(txt); st = [d[f"s_{k}"] for k in range(N)]
        fail = [C[j] for j in range(len(C)) if not d[f"c{j}"]]
        v = [c for c in violated(st) if c not in C]
        if st[INV] == 0 and v:
            v.sort(key=lambda c: len(P[c[1:]]) if c[0] == 'p' else 0)
            C += v[:40]
            print(f"[{it}] consecution CTI: +{len(v[:40])} lemmas ({len(v)} violated), |C|={len(C)}", file=sys.stderr, flush=True)
        else:
            for c in fail: C.remove(c); dropped.add(c)
            print(f"[{it}] drop {len(fail)} (pre-state satisfies all mined pairs), |C|={len(C)}", file=sys.stderr, flush=True)
        continue
    res, txt = solve([smt(c, 's') for c in C] + ["bad"], [f"s_{k}" for k in range(N)])
    if res == "unsat":
        print(f"SAFE with {len(C)} lemmas", file=sys.stderr)
        break
    d = parse_vals(txt); st = [d[f"s_{k}"] for k in range(N)]
    v = [c for c in violated(st) if c not in C]
    if not v:
        print("STUCK: bad CTI satisfies all mined unary/pair lemmas", file=sys.stderr); break
    v.sort(key=lambda c: len(P[c[1:]]) if c[0] == 'p' else 0)
    C += v[:40]
    print(f"[{it}] safety CTI: +{len(v[:40])} lemmas, |C|={len(C)}", file=sys.stderr, flush=True)
with open(sys.argv[3], "w") as f:
    for c in C: f.write(repr(c) + "\n")

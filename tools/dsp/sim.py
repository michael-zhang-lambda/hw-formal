import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, os
sys.path.insert(0, _TOOLS)
from lean2smt import Model
import subprocess, tempfile
m = Model(sys.argv[1]); W = [w for _, w in m.states]; N = len(W)
names = [n.strip('«»') for n, _ in m.states]; inames = [n.strip('«»') for n, _ in m.inputs]
H = ["(set-logic QF_BV)", "(set-option :produce-models true)"]
for k, w in enumerate(W): H.append(f"(declare-const s_{k} (_ BitVec {w}))"); H.append(f"(declare-const o_{k} (_ BitVec {w}))")
for k, (_, w) in enumerate(m.inputs): H.append(f"(declare-const i_{k} (_ BitVec {w}))")
for _, (fn, w, body) in m.decls: H.append(f"(define-fun {fn} () (_ BitVec {w}) {body})")
for k, (n, w) in enumerate(m.states):
    H.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})"); H.append(f"(define-fun z_{k} () (_ BitVec {w}) {m.init[n]})")
H = "\n".join(H)
def q(asserts, vals):
    t = H + "\n" + "\n".join(f"(assert {a})" for a in asserts) + "\n(check-sat)\n(get-value (" + " ".join(vals) + "))\n"
    f = tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False); f.write(t); f.close()
    r = subprocess.run(["bitwuzla", f.name], capture_output=True, text=True).stdout
    if not r.startswith("sat"): return None
    return {nm: int(v[2:], 2) for nm, v in re.findall(r"\((\w+) (#b[01]+)\)", r)}
idx0 = [n.strip("«»") for n, _ in m.states].index("_state_0")
ii = {n: k for k, n in enumerate(inames)}
def bv(v, w): return f"(_ bv{v % (1 << w)} {w})"
def fixin(d): return [f"(= i_{ii[n]} {bv(v, m.inputs[ii[n]][1])})" for n, v in d.items()]
st = q([f"(= s_{k} z_{k})" for k in range(N)] + [f"(= o_{idx0} (_ bv128 9))"], [f"s_{k}" for k in range(N)])
st = [st[f"s_{k}"] for k in range(N)]
plan = [dict(i_reset=1, i_tap_wr=1, i_tap=256, i_ce=1, i_sample=0), dict(i_reset=1, i_tap_wr=0, i_ce=1, i_sample=0)] + [dict(i_reset=0, i_tap_wr=0, i_ce=1, i_sample=0)] * 2 \
     + [dict(i_reset=0, i_tap_wr=0, i_ce=1, i_sample=128)] + [dict(i_reset=0, i_tap_wr=0, i_ce=1, i_sample=0)] * 16
idx = {n: k for k, n in enumerate(names)}
show = ['f_counts_since_impulse', 'f_counts_to_clear', 'FILTER[15].tapk.o_acc', 'FILTER[0].tapk.tap', 'f_past_valid']
for t, p in enumerate(plan):
    fix = [f"(= s_{k} {bv(st[k], W[k])})" for k in range(N)]
    # first check whether bad is possible right now
    b = q(fix + [m.constraint, m.bad], ["s_0"])
    if b is not None:
        print(f"step {t}: BAD reachable here"); print({n: st[idx[n]] for n in show}); break
    r = q(fix + fixin(p) + [m.constraint], [f"n_{k}" for k in range(N)])
    if r is None: print(f"step {t}: inputs violate constraint", p); break
    st = [r[f"n_{k}"] for k in range(N)]
    print(t, {n: st[idx[n]] for n in show})
else:
    fix = [f"(= s_{k} {bv(st[k], W[k])})" for k in range(N)]
    print("final bad?", q(fix + [m.constraint, m.bad], ["s_0"]) is not None)


def args(t):
    t = t.strip(); assert t[0] == "("
    body = t[1:-1]; out = []; d = 0; cur = ""
    for ch in body:
        if ch == "(": d += 1
        elif ch == ")": d -= 1
        if ch == " " and d == 0:
            if cur: out.append(cur); cur = ""
        else: cur += ch
    if cur: out.append(cur)
    return out
def flat(t):
    t = t.strip()
    if t.startswith("(and "):
        r = []
        for a in args(t)[1:]: r += flat(a)
        return r
    return [t]
fix = [f"(= s_{k} {bv(st[k], W[k])})" for k in range(N)]
parts = flat(m.constraint); print(len(parts), "conjuncts")
badj = [j for j, c in enumerate(parts) if q(fix + fixin(dict(i_reset=0, i_tap_wr=0, i_ce=1, i_sample=0)) + [c], ["s_0"]) is None]
print("failing conjuncts:", badj); [print(parts[j][:800]) for j in badj[:3]]
F = fixin(dict(i_reset=0, i_tap_wr=0, i_ce=1, i_sample=0))
lo, hi = 0, len(parts)
while hi - lo > 1:  # smallest prefix that is unsat
    mid = (lo + hi) // 2
    if q(fix + F + parts[:mid], ["s_0"]) is None: hi = mid
    else: lo = mid
last = hi - 1; core = [last]
pre = list(range(last))
lo2, hi2 = 0, last
while hi2 - lo2 > 1:  # largest start index s.t. parts[s:last]+last still unsat
    mid = (lo2 + hi2) // 2
    if q(fix + F + [parts[j] for j in range(mid, last)] + [parts[last]], ["s_0"]) is None: lo2 = mid
    else: hi2 = mid
print("conflict involves", lo2, "and", last)
for j in (lo2, last): print(j, parts[j][:1500]); print()

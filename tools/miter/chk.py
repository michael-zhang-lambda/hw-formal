"""bitwuzla check of init / safe / step for the invariant in inv.json."""
import sys,json,subprocess,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from lean2smt import Model
m=Model('m.lean')
idx={n.strip('«»'):k for k,(n,w) in enumerate(m.states)}
W=[w for _,w in m.states]
inv=json.load(open('inv.json')); FW=inv['FW']; fa=idx[inv['fa']]; fb=idx[inv['fb']]
def terms(p):
    t=[f"(= {p}_{fa} {p}_{fb})","(or "+" ".join(f"(= {p}_{fa} (_ bv{1<<k} {FW}))" for k in range(FW))+")"]
    for a,b,k,g in inv['conj']:
        e=f"(= {p}_{idx[a]} {p}_{idx[b]})"
        if g: e=f"(=> (= {p}_{idx[g]} #b1) {e})"
        t.append(f"(=> (bvuge {p}_{fa} (_ bv{1<<k} {FW})) {e})")
    return t
hdr=["(set-logic QF_BV)"]
for k,w in enumerate(W): hdr+=[f"(declare-const s_{k} (_ BitVec {w}))",f"(declare-const o_{k} (_ BitVec {w}))"]
for k,(_,w) in enumerate(m.inputs): hdr.append(f"(declare-const i_{k} (_ BitVec {w}))")
for _,(fn,w,body) in m.decls: hdr.append(f"(define-fun {fn} () (_ BitVec {w}) {body})")
for k,(n,w) in enumerate(m.states):
    hdr.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})"); hdr.append(f"(define-fun z_{k} () (_ BitVec {w}) {m.init[n]})")
def solve(asserts):
    open('q.smt2','w').write("\n".join(hdr)+"\n"+"\n".join(f"(assert {a})" for a in asserts)+"\n(check-sat)\n")
    r=subprocess.run(['bitwuzla','q.smt2'],capture_output=True,text=True); return (r.stdout+r.stderr).strip()
S=terms('s'); Z=terms('z'); N=terms('n')
res=[solve([m.constraint,"(not (and "+" ".join(Z)+"))"]), solve(S+[m.constraint,m.bad]), solve(S+[m.constraint,"(not (and "+" ".join(N)+"))"])]
print('init',res[0]); print('safe',res[1]); print('step',res[2])
sys.exit(0 if res==['unsat']*3 else 1)

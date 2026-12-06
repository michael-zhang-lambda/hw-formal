import sys,json,subprocess,tempfile,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from lean2smt import Model
m=Model('m.lean')
idx={n.strip('«»'):k for k,(n,w) in enumerate(m.states)}
W=[w for _,w in m.states]
cands=json.load(open('cands.json')); FW=cands[0][3]
fa=idx[cands[0][1]]
def terms(p):
    t=[f"(= {p}_{idx[cands[0][1]]} {p}_{idx[cands[0][2]]})",
       "(or "+" ".join(f"(= {p}_{fa} (_ bv{1<<k} {FW}))" for k in range(FW))+")"]
    for _,a,b,k in cands[1:]:
        t.append(f"(=> (bvuge {p}_{fa} (_ bv{1<<k} {FW})) (= {p}_{idx[a]} {p}_{idx[b]}))")
    return t
hdr=["(set-logic QF_BV)"]
for k,w in enumerate(W): hdr+= [f"(declare-const s_{k} (_ BitVec {w}))",f"(declare-const o_{k} (_ BitVec {w}))"]
for k,(_,w) in enumerate(m.inputs): hdr.append(f"(declare-const i_{k} (_ BitVec {w}))")
for _,(fn,w,body) in m.decls: hdr.append(f"(define-fun {fn} () (_ BitVec {w}) {body})")
for k,(n,w) in enumerate(m.states):
    hdr.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})")
    hdr.append(f"(define-fun z_{k} () (_ BitVec {w}) {m.init[n]})")
def solve(asserts):
    q="\n".join(hdr)+"\n"+"\n".join(f"(assert {a})" for a in asserts)+"\n(check-sat)\n"
    open('q.smt2','w').write(q)
    r=subprocess.run(['bitwuzla','q.smt2'],capture_output=True,text=True)
    return r.stdout.strip()+r.stderr.strip()
S=terms('s'); Z=terms('z'); N=terms('n')
print('init', solve([m.constraint,"(not (and "+" ".join(Z)+"))"]))
print('safe', solve(S+[m.constraint,m.bad]))
r=solve(S+[m.constraint,"(not (and "+" ".join(N)+"))"]); print("step",r)

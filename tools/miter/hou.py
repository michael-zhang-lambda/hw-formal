"""Houdini over the miter candidates (bitwuzla).
Candidates, from the schedule (stages.json), the syntactic pass (first.json from flow.py) and the
conditional writes (condw.json); one threshold k per register:
  fsm_A = fsm_B, fsm_A one-hot;
  every register r:                 2^k <= fsm -> A.r = B.r
  conditional write `if (g) r <= ...`: also 2^(w+1) <= fsm -> g_A = 1 -> A.r = B.r
where k = first.json[r] if flow.py shows r equal; otherwise w+1 for a register written only in
state w, and for a register updated every cycle, one past the largest k of the registers it reads.
Writes inv.json: the surviving conjuncts [a, b, k, g] (g may be null), minimal k per (r, g)."""
import os,sys,json,re,subprocess
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D); sys.path.insert(0,os.path.join(D,'..'))
from ev import *
from lean2smt import Model
m=Model('m.lean')
idx={n.strip('«»'):k for k,(n,w) in enumerate(m.states)}
Fn=[re.match(r'«(.*)» : BitVec (\d+)',l).groups() for l in open('fields.txt')]
S=[t for t in L if t[1]=='state']
assert len(Fn)==len(S)
for (fn,w),t in zip(Fn,S): assert int(w)==W(t[0]),(fn,name[t[0]])
b2l={name[t[0]]:fn for (fn,w),t in zip(Fn,S)}
st=json.load(open('stages.json')); cw=json.load(open('condw.json')); first=json.load(open('first.json'))
def guard(r):
    c=cw[r][1]; t=nodes[c.lstrip('-')]
    regs=[name[x.lstrip('-')] for x in t[3:] if x.lstrip('-') in name and name[x.lstrip('-')].startswith('instance_A.')]
    assert t[1]=='and' and len(regs)==1 and W(byname[regs[0]])==1 and not c.startswith('-'), (r,t)
    return regs[0]
def supp(r):
    out=set(); seen=set()
    def go(i):
        j=i.lstrip('-')
        if j in seen: return
        seen.add(j); t=nodes[j]
        if t[1]=='state': out.add(name[j]); return
        if t[1] in('input','const','constd','consth','zero','one','ones','sort'): return
        for x in (t[3:4] if t[1] in('slice','uext','sext') else t[3:]): go(x)
    go(nxt[byname[r]]); return {x for x in out if x.startswith('instance_A.') and x!='instance_A.ap_CS_fsm'}
K={}
for r,ss in st.items():
    if r in first: K[r]=first[r]
    elif len(ss)<FW: K[r]=ss[0]+1
every=[r for r,ss in st.items() if len(ss)==FW and r not in first]
for _ in range(FW):
    ch=False
    for r in every:
        ds=[K.get(x,FW) for x in supp(r) if x!=r]
        k=max(ds,default=1)+1 if ds else 1
        if K.get(r)!=k: K[r]=k; ch=True
    if not ch: break
cands=[]
for r,ss in st.items():
    B=r.replace('instance_A.','instance_B.')
    if r in K and K[r]<FW: cands.append((r,B,K[r],None))
    if r in cw and ss[0]+1<FW: cands.append((r,B,ss[0]+1,guard(r)))
cands.sort(key=lambda c:(c[2],c[0],c[3] or ''))   # by threshold: bitwuzla is sensitive to the order
print(len(cands),'candidates',file=sys.stderr)
fa=idx[b2l['instance_A.ap_CS_fsm']]; fb=idx[b2l['instance_B.ap_CS_fsm']]
def term(c,p):
    a,b,k,g=c; e=f"(= {p}_{idx[b2l[a]]} {p}_{idx[b2l[b]]})"
    if g: e=f"(=> (= {p}_{idx[b2l[g]]} #b1) {e})"
    return f"(=> (bvuge {p}_{fa} (_ bv{1<<k} {FW})) {e})"
base=lambda p:[f"(= {p}_{fa} {p}_{fb})","(or "+" ".join(f"(= {p}_{fa} (_ bv{1<<k} {FW}))" for k in range(FW))+")"]
hdr=["(set-logic QF_BV)","(set-option :produce-models true)"]
for k,(_,w) in enumerate(m.states): hdr+=[f"(declare-const s_{k} (_ BitVec {w}))",f"(declare-const o_{k} (_ BitVec {w}))"]
for k,(_,w) in enumerate(m.inputs): hdr.append(f"(declare-const i_{k} (_ BitVec {w}))")
for _,(fn,w,body) in m.decls: hdr.append(f"(define-fun {fn} () (_ BitVec {w}) {body})")
for k,(n,w) in enumerate(m.states):
    hdr.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})"); hdr.append(f"(define-fun z_{k} () (_ BitVec {w}) {m.init[n]})")
HDR="\n".join(hdr)
def _run(q):
    open('hq.smt2','w').write(q)
    r=subprocess.run(['bitwuzla','hq.smt2'],capture_output=True,text=True)
    if r.stderr.strip() or not r.stdout.startswith(('sat','unsat')): raise RuntimeError(r.stdout+r.stderr)
    return r.stdout.split('\n',1)[0], r.stdout
def solve(asserts,vals=()):
    # First without model production: it can block bitwuzla's preprocessing and make unsat
    # queries very slow. Only a sat answer is re-asked with models, to read the failing candidates.
    body="\n"+"\n".join(f"(assert {a})" for a in asserts)+"\n(check-sat)\n"
    res,out=_run(HDR.replace("(set-option :produce-models true)\n","")+body)
    if res=='unsat' or not vals: return res,out
    return _run(HDR+body+"(get-value ("+" ".join(vals)+"))\n")
def drop(cs,pre,post):
    while True:
        defs=[f"(define-fun c{i} () Bool {term(c,post)})" for i,c in enumerate(cs)]
        global HDR
        h=HDR; HDR=h+"\n"+"\n".join(defs)
        res,out=solve(pre(cs)+["(not (and "+" ".join(base(post)+[f"c{i}" for i in range(len(cs))])+"))"],[f"c{i}" for i in range(len(cs))])
        HDR=h
        if res=='unsat': return cs
        bad={int(x) for x,v in re.findall(r'\(c(\d+) (true|false)\)',out) if v=='false'}
        if not bad: raise RuntimeError('base invariant (fsm) not inductive')
        cs=[c for i,c in enumerate(cs) if i not in bad]
        print(' ',len(cs),file=sys.stderr)
cands=drop(cands,lambda cs:[f"(= s_{k} z_{k})" for k in range(len(m.states))]+[m.constraint],'s')
print('after init',len(cands),file=sys.stderr)
cands=drop(cands,lambda cs:base('s')+[term(c,'s') for c in cs]+[m.constraint],'n')
res,_=solve(base('s')+[term(c,'s') for c in cands]+[m.constraint,m.bad])
print('SAFE' if res=='unsat' else 'NOT SUFFICIENT',len(cands))
best={}
for c in cands:
    key=(c[0],c[3])
    if key not in best or c[2]<best[key][2]: best[key]=c
inv=sorted(best.values(),key=lambda c:(c[2],c[0]))
json.dump({'FW':FW,'fa':b2l['instance_A.ap_CS_fsm'],'fb':b2l['instance_B.ap_CS_fsm'],
           'conj':[[b2l[a],b2l[b],k,b2l[g] if g else None] for a,b,k,g in inv]},open('inv.json','w'))

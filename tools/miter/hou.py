"""Houdini over the miter candidates (bitwuzla).
Candidates, from the schedule (stages.json) and the conditional writes (condw.json):
  fsm_A = fsm_B, fsm_A one-hot;
  single-write register r written in state w:  2^(w+1) <= fsm -> A.r = B.r
  conditional write `if (g) r <= ...`:         2^(w+1) <= fsm -> g_A = 1 -> A.r = B.r
  register updated every cycle:                2^k <= fsm -> A.r = B.r   for every k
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
st=json.load(open('stages.json')); cw=json.load(open('condw.json'))
def guard(r):
    c=cw[r][1]; t=nodes[c.lstrip('-')]
    regs=[name[x.lstrip('-')] for x in t[3:] if x.lstrip('-') in name and name[x.lstrip('-')].startswith('instance_A.')]
    assert t[1]=='and' and len(regs)==1 and W(byname[regs[0]])==1 and not c.startswith('-'), (r,t)
    return regs[0]
cands=[]
for r,ss in st.items():
    B=r.replace('instance_A.','instance_B.')
    if len(ss)==FW: ks=range(1,FW)
    elif ss[0]+1<FW: ks=[ss[0]+1]
    else: ks=[]
    for k in ks:
        cands.append((r,B,k,None))
        if r in cw: cands.append((r,B,k,guard(r)))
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
def solve(asserts,vals=()):
    q=HDR+"\n"+"\n".join(f"(assert {a})" for a in asserts)+"\n(check-sat)\n"
    if vals: q+="(get-value ("+" ".join(vals)+"))\n"
    open('hq.smt2','w').write(q)
    r=subprocess.run(['bitwuzla','hq.smt2'],capture_output=True,text=True)
    if r.stderr.strip() or not r.stdout.startswith(('sat','unsat')): raise RuntimeError(r.stdout+r.stderr)
    return r.stdout.split('\n',1)[0], r.stdout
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

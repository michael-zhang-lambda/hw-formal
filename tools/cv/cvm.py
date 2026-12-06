"""SMT model for p530 with two copies (pre: s/i, post: n/j) and V(btorid) visible values."""
import sys, re, subprocess, tempfile, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from lean2smt import Model
import bt
m=Model('m.lean')
W=[w for _,w in m.states]; IW=[w for _,w in m.inputs]
SIDX={n:k for k,(n,_) in enumerate(m.states)}; IIDX={n:k for k,(n,_) in enumerate(m.inputs)}
# btor id -> lean name
BN={}; cnt=0
for t in bt.L:
    if t[1]=='state':
        if len(t)>3: BN[t[0]]='«'+t[3]+'»' if '«' not in t[3] else t[3]
        else: BN[t[0]]=f'«_state_{cnt}»'; cnt+=1
def lname(j):
    n=BN[j]
    for cand in (n, n.strip('«»'), '«'+n.strip('«»')+'»'):
        if cand in SIDX: return ('s',SIDX[cand])
        if cand in IIDX: return ('i',IIDX[cand])
    raise KeyError(j)
# sanity: widths match
for j,n in BN.items():
    kind,k=lname(j); w=(W if kind=='s' else IW)[k]
    assert w==bt.W(j),(j,n,w,bt.W(j))
CLK=lname('7'); RST=lname('21'); assert CLK[0]=='i' and RST[0]=='i'
DECLN={fn for _,(fn,w,b) in m.decls}
_TOK=re.compile(r'[A-Za-z_][A-Za-z0-9_]*')
def _sub_post(b):
    def f(g):
        t=g.group(0)
        if t in DECLN: return 'P_'+t
        mm=re.fullmatch(r's_(\d+)',t)
        if mm: return 'n_'+mm.group(1)
        mm=re.fullmatch(r'i_(\d+)',t)
        if mm: return 'j_'+mm.group(1)
        return t
    return _TOK.sub(f,b)
def hdr():
    out=["(set-logic QF_BV)"]
    for k,w in enumerate(W): out += [f"(declare-const s_{k} (_ BitVec {w}))", f"(declare-const o_{k} (_ BitVec {w}))"]
    for k,w in enumerate(IW): out += [f"(declare-const i_{k} (_ BitVec {w}))", f"(declare-const j_{k} (_ BitVec {w}))"]
    for _,(fn,w,b) in m.decls: out.append(f"(define-fun {fn} () (_ BitVec {w}) {b})")
    for k,(n,w) in enumerate(m.states):
        out.append(f"(define-fun n_{k} () (_ BitVec {w}) {m.next[n]})")
        out.append(f"(define-fun z_{k} () (_ BitVec {w}) {m.init[n]})")
    for _,(fn,w,b) in m.decls:
        out.append(f"(define-fun P_{fn} () (_ BitVec {w}) {_sub_post(b)})")
    for k,(n,w) in enumerate(m.states):
        out.append(f"(define-fun nn_{k} () (_ BitVec {w}) {_sub_post(m.next[n])})")
    out.append(f"(define-fun cons_pre () Bool {m.constraint})")
    out.append(f"(define-fun cons_post () Bool {_sub_post(m.constraint)})")
    out.append(f"(define-fun bad_pre () Bool {m.bad})")
    return "\n".join(out)
HDR=None
def header():
    global HDR
    if HDR is None: HDR=hdr()
    return HDR
def inst(c, phase):
    """V(id): visible value; S(id): raw state. phase 'pre' or 'post' or 'init'"""
    def V(g):
        kind,k=lname(g.group(1)); assert kind=='s'
        return {'pre':f'n_{k}','post':f'nn_{k}'}[phase]
    def S(g):
        kind,k=lname(g.group(1)); assert kind=='s'
        return {'pre':f's_{k}','post':f'n_{k}'}[phase]
    c=re.sub(r'V\((\d+)\)',V,c); c=re.sub(r'S\((\d+)\)',S,c)
    return c
def solve(assertions, values=(), extra="", timeout=7200):
    q=header()+"\n"+extra+"\n"+"\n".join(f"(assert {a})" for a in assertions)+"\n(check-sat)\n"
    if values: q+="(get-value ("+" ".join(values)+"))\n"
    fd,fn=tempfile.mkstemp(suffix='.smt2'); os.write(fd,q.encode()); os.close(fd)
    r=subprocess.run(["bitwuzla","-m",fn],capture_output=True,text=True,timeout=timeout)
    os.unlink(fn)
    lines=r.stdout.strip().split("\n")
    if lines[0] not in("sat","unsat"): raise RuntimeError(r.stdout[:2000]+r.stderr[:2000])
    return lines[0],"\n".join(lines[1:])

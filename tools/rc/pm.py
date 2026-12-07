"""SMT model (pre: s/i, post: n/j) for plain-register BTOR2 designs.
S(id) = state now, N(id) = state after one step (post copy uses nn_)."""
import sys, re, subprocess, tempfile, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cv'))
from lean2smt import Model
import bt
m=Model('m.lean')
W=[w for _,w in m.states]; IW=[w for _,w in m.inputs]
SIDX={n:k for k,(n,_) in enumerate(m.states)}; IIDX={n:k for k,(n,_) in enumerate(m.inputs)}
BS=[t[0] for t in bt.L if t[1]=='state']; BI=[t[0] for t in bt.L if t[1]=='input']
_SP={j:k for k,j in enumerate(BS)}; _IP={j:k for k,j in enumerate(BI)}
BN={j:m.states[k][0] for j,k in _SP.items()}
def sidx(j): return _SP[j]
def iidx(j): return _IP[j]
for j in BN: assert W[sidx(j)]==bt.W(j),(j,BN[j])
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
    out.append(f"(define-fun bad_post () Bool {_sub_post(m.bad)})")
    return "\n".join(out)
HDR=None
def header():
    global HDR
    if HDR is None: HDR=hdr()
    return HDR
def inst(c, phase):
    """S(id): state; I(id): input. phase 'pre' (s,i) or 'post' (n,j)."""
    c=re.sub(r'S\((\d+)\)',lambda g:('s_' if phase=='pre' else 'n_')+str(sidx(g.group(1))),c)
    c=re.sub(r'I\((\d+)\)',lambda g:('i_' if phase=='pre' else 'j_')+str(iidx(g.group(1))),c)
    return c
def solve(assertions, values=(), extra="", timeout=7200):
    q=header()+"\n"+extra+"\n"+"\n".join(f"(assert {a})" for a in assertions)+"\n(check-sat)\n"
    if values: q+="(get-value ("+" ".join(values)+"))\n"
    fd,fn=tempfile.mkstemp(suffix='.smt2',dir='.'); os.write(fd,q.encode()); os.close(fd)
    r=subprocess.run(["bitwuzla","-m",fn],capture_output=True,text=True,timeout=timeout)
    os.unlink(fn)
    lines=r.stdout.strip().split("\n")
    if lines[0] not in("sat","unsat"): raise RuntimeError(r.stdout[:2000]+r.stderr[:2000])
    return lines[0],"\n".join(lines[1:])

"""Evaluate candidate SMT terms (with V(id)/S(id)) on simulator states."""
import re, sim
from bt import NXT, W as BW
def parse(s):
    toks=re.findall(r'\(|\)|[^\s()]+',s)
    def rd(i):
        if toks[i]=='(':
            out=[]; i+=1
            while toks[i]!=')':
                x,i=rd(i); out.append(x)
            return out,i+1
        return toks[i],i+1
    s2=re.sub(r'([VS])\((\d+)\)',r'\1_\2',s)
    toks=re.findall(r'\(|\)|[^\s()]+',s2)
    return rd(0)[0]
def width_of(t,E): return t[1]
def ev(t,E,S):
    """returns (value, width) ; Bool as (0/1, 0)"""
    if isinstance(t,str):
        if t in('true','false'): return (1 if t=='true' else 0, 0)
        if t.startswith('#b'): return (int(t[2:],2), len(t)-2)
        if t.startswith('V_'): j=t[2:]; return (sim.val(E,NXT[j]), BW(j))
        if t.startswith('S_'): j=t[2:]; return (S[j], BW(j))
        raise Exception(t)
    h=t[0]
    if isinstance(h,list):
        if h[0]=='_' and h[1]=='extract':
            v,w=ev(t[1],E,S); hi,lo=int(h[2]),int(h[3]); return ((v>>lo)&((1<<(hi-lo+1))-1), hi-lo+1)
        if h[0]=='_' and h[1]=='zero_extend':
            v,w=ev(t[1],E,S); return (v, w+int(h[2]))
        raise Exception(h)
    if h=='_': return (int(t[1][2:]), int(t[2]))
    a=[ev(x,E,S) for x in t[1:]] if h!='ite' else None
    if h=='and': return (int(all(x[0] for x in a)),0)
    if h=='or': return (int(any(x[0] for x in a)),0)
    if h=='not': return (1-a[0][0],0)
    if h=='=>': return (int((not a[0][0]) or a[1][0]),0)
    if h=='=': return (int(a[0][0]==a[1][0]),0)
    if h=='ite':
        cnd=ev(t[1],E,S)[0]; return ev(t[2] if cnd else t[3],E,S)
    w=a[0][1]; m=(1<<w)-1
    if h=='bvult': return (int(a[0][0]<a[1][0]),0)
    if h=='bvule': return (int(a[0][0]<=a[1][0]),0)
    if h=='bvadd': return ((a[0][0]+a[1][0])&m,w)
    if h=='bvsub': return ((a[0][0]-a[1][0])&m,w)
    if h=='concat': return ((a[0][0]<<a[1][1])|a[1][0], a[0][1]+a[1][1])
    raise Exception(h)
class Cands:
    def __init__(s,lines): s.lines=lines; s.trees=[parse(l) for l in lines]
    def check(s,E,S): return [ev(t,E,S)[0] for t in s.trees]

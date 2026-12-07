import sys,re
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'cv'))
from bt import *
NAME={}
for t in L:
    if t[1] in('state','input') and len(t)>3: NAME[t[0]]=t[3]
def short(j):
    n=NAME.get(j)
    if not n: return ('s' if j in NXT else 'IN')+j
    n=n.replace('RTL.gpr_regfile.regfile.','').replace('__recorder','R').replace('_sn_condmet','CM').replace('_sn_vhold','VH')
    return n+'@'+j
def isconst(i):
    j=i.lstrip('-'); t=N[j]
    if t[1]=='const': v=int(t[3],2); w=len(t[3])
    elif t[1]=='zero': v=0;w=W(j)
    elif t[1]=='one': v=1;w=W(j)
    elif t[1]=='ones': w=W(j); v=(1<<w)-1
    else: return None
    if i.startswith('-'): v=(~v)&((1<<w)-1)
    return v
def pf(i,d):
    neg=i.startswith('-'); j=i.lstrip('-'); t=N[j]; op=t[1]
    if op=='ite':
        c=isconst(t[3])
        if c is not None: return ('!' if neg else '')+pf(t[4] if c else t[5],d)
    if op in('state','input'): s=short(j)
    elif op in LEAF: s=lit(t)
    elif d<=0: s='#'+j
    else:
        a=t[3:]
        if op=='slice': s=f"{pf(a[0],d-1)}[{a[1]}:{a[2]}]" if a[1]!=a[2] else f"{pf(a[0],d-1)}[{a[1]}]"
        elif op in('uext','sext'): s=f"{op}{a[1]}({pf(a[0],d-1)})"
        elif op=='ite': s=f"({pf(a[0],d-1)} ? {pf(a[1],d-1)} : {pf(a[2],d-1)})"
        elif op=='not': s=f"!{pf(a[0],d-1)}"
        elif op=='output': s=pf(a[0],d)
        else:
            sym={'and':'&','or':'|','xor':'^','eq':'==','neq':'!=','add':'+','sub':'-','ult':'<u','concat':'++'}.get(op)
            if sym and len(a)==2: s=f"({pf(a[0],d-1)} {sym} {pf(a[1],d-1)})"
            else: s=f"{op}({','.join(pf(x,d-1) for x in a)})"
    return ('!' if neg else '')+s
if __name__=='__main__':
    d=int(sys.argv[1])
    for x in sys.argv[2:]:
        if x.startswith('n'): x=NXT[x[1:]]
        print(x,':',pf(x,d))

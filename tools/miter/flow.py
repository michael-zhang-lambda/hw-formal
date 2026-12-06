import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ev import *
import json
sys.setrecursionlimit(100000)
regs=[n for n in byname if n.startswith('instance_A.') and n!='instance_A.ap_CS_fsm']
def fold(i,fix,memo):
    """returns ('c',val) or ('v',support set)"""
    neg=i.startswith('-'); j=i.lstrip('-')
    if j not in memo:
        t=nodes[j]; op=t[1]
        if op in('state','input'):
            n=name[j]; r=('c',fix[n]) if n in fix else ('v',frozenset([n]))
        elif op in('const','constd','consth','zero','one','ones'):
            r=('c',ev(j,{},{}))
        else:
            argi=[3] if op in('slice','uext','sext') else list(range(3,len(t)))
            if op=='ite':
                c=fold(t[3],fix,memo)
                if c[0]=='c': r=fold(t[4] if c[1] else t[5],fix,memo); memo[j]=r; return negate(r,j,neg)
            subs=[fold(t[k],fix,memo) for k in argi]
            if all(s[0]=='c' for s in subs):
                # evaluate with constants
                env={}
                r=('c',ev_const(j,fix))
            else:
                sup=frozenset().union(*[s[1] for s in subs if s[0]=='v'])
                # and with const 0 / or with ones shortcut
                w=W(j)
                if op=='and' and any(s==('c',0) for s in subs): r=('c',0)
                elif op=='or' and any(s==('c',(1<<w)-1) for s in subs): r=('c',(1<<w)-1)
                else: r=('v',sup)
        memo[j]=r
    return negate(memo[j],j,neg)
def negate(r,j,neg):
    if neg and r[0]=='c': return ('c',~r[1]&((1<<W(j))-1))
    return r
def ev_const(j,fix):
    return ev(j,fix,{})
shared={n for n in byname if not n.startswith('instance_')}
V={0:set()}
need={}
for s in range(FW-1):
    fix={'instance_A.ap_CS_fsm':1<<s}
    if s==0: fix['ap_start_internal']=1
    memo={}
    newV=set()
    for r in regs:
        f=fold(nxt[byname[r]],fix,memo)
        if f[0]=='c': newV.add(r); continue
        sup=f[1]
        if all(x in shared or x in V[s] for x in sup): newV.add(r)
    V[s+1]=newV
    print(s+1,len(newV),file=sys.stderr)
json.dump({k:sorted(v) for k,v in V.items()},open('V.json','w'))
pass

miss=[r for r in regs if r not in V[FW-1]]
print('registers never shown equal:',len(miss),miss[:10])
mono=all(V[s]<=V[s+1] for s in range(1,FW-1))
print('monotone',mono)
first={r:min(s for s in V if r in V[s]) for r in regs if r in V[FW-1]}
json.dump(first,open('first.json','w'))

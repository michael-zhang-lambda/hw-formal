import sys
sys.setrecursionlimit(100000)
L=[l.split() for l in open('m.btor2') if l.strip() and not l.startswith(';')]
nodes={t[0]:t for t in L}
init={};nxt={}
for t in L:
    if t[1]=='init': init[t[3]]=t[4]
    if t[1]=='next': nxt[t[3]]=t[4]
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ev import name
memo={}
def canon(i,side):
    # replace instance_X. by inst.
    key=(i,side)
    if key in memo: return memo[key]
    neg=i.startswith('-'); j=i.lstrip('-')
    t=nodes[j]; op=t[1]
    if op in('state','input'):
        n=name[j]
        r=('S',n.replace('instance_A.','INST.').replace('instance_B.','INST.'))
    elif op in('const','constd','consth','zero','one','ones'):
        r=(op,t[2],tuple(t[3:4]))
    elif op=='sort': r=('sort',)+tuple(t[2:])
    else:
        args=[]
        # btor2 op format: id op sort args... (some have numeric params)
        nargs={'slice':1,'uext':1,'sext':1}
        rest=t[3:]
        if op in('slice',): a=[canon(rest[0],side)]+rest[1:3]
        elif op in('uext','sext'): a=[canon(rest[0],side),rest[1]]
        else: a=[canon(x,side) for x in rest if not x.startswith(';')]
        r=(op,nodes[t[2]][3] if nodes[t[2]][2]=='bitvec' else 'arr',tuple(map(str,a)) if False else tuple(a))
    if neg: r=('neg',r)
    r=hash(r)
    memo[key]=r
    return r
diff=0;same=0
for j,n in name.items():
    if n.startswith('instance_A.'):
        b=[k for k,m in name.items() if m==n.replace('instance_A.','instance_B.')]
        if not b: print('noB',n); continue
        b=b[0]
        if j not in nxt: continue
        if canon(nxt[j],'A')==canon(nxt[b],'B'): same+=1
        else: diff+=1; print('DIFF',n)
print('same',same,'diff',diff)

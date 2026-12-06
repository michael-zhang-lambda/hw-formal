import sys
sys.setrecursionlimit(100000)
L=[l.split(';')[0].split() for l in open('m.btor2') if l.strip() and not l.startswith(';')]
nodes={t[0]:t for t in L}
nxt={t[3]:t[4] for t in L if t[1]=='next'}
name={t[0]:(t[3] if len(t)>3 else 'in'+t[0]) for t in L if t[1] in('state','input')}
# unnamed states: the first half belong to instance_A, the second half to instance_B (same order)
_anon=[t[0] for t in L if t[1]=='state' and len(t)<=3]
for _k,_j in enumerate(_anon):
    _h=len(_anon)//2
    name[_j]=f"instance_{'A' if _k<_h else 'B'}.anon{_k%_h if _h else _k}"
assert len(_anon)%2==0 and all(nodes[_anon[k]][2]==nodes[_anon[k+len(_anon)//2]][2] for k in range(len(_anon)//2)), 'unnamed states do not pair up'

byname={v:k for k,v in name.items()}
def W(j): return int(nodes[nodes[j][2]][3])
def ev(i,env,memo):
    neg=i.startswith('-'); j=i.lstrip('-')
    if j in memo: v=memo[j]
    else:
        t=nodes[j]; op=t[1]; w=W(j); m=(1<<w)-1
        a=lambda k: ev(t[k],env,memo)
        if op in('state','input'): v=env[name[j]]
        elif op=='const': v=int(t[3],2)
        elif op=='constd': v=int(t[3])&m
        elif op=='consth': v=int(t[3],16)
        elif op=='zero': v=0
        elif op=='one': v=1
        elif op=='ones': v=m
        elif op=='slice': v=(a(3)>>int(t[5]))&m
        elif op=='uext': v=a(3)
        elif op=='sext':
            x=a(3); wx=W(t[3].lstrip('-')); v=(x-(1<<wx) if x>>(wx-1)&1 else x)&m
        elif op=='not': v=~a(3)&m
        elif op=='and': v=a(3)&a(4)
        elif op=='or': v=a(3)|a(4)
        elif op=='xor': v=a(3)^a(4)
        elif op=='eq': v=int(a(3)==a(4))
        elif op=='neq': v=int(a(3)!=a(4))
        elif op=='ite': v=a(4) if a(3) else a(5)
        elif op=='concat': v=(a(3)<<W(t[4].lstrip('-')))|a(4)
        elif op=='redor': v=int(a(3)!=0)
        elif op=='redand': v=int(a(3)==(1<<W(t[3].lstrip('-')))-1)
        elif op=='add': v=(a(3)+a(4))&m
        elif op=='sub': v=(a(3)-a(4))&m
        elif op=='ult': v=int(a(3)<a(4))
        elif op=='mul': v=(a(3)*a(4))&m
        elif op=='sll': b=a(4); v=(a(3)<<b)&m if b<w else 0
        elif op=='srl': b=a(4); v=a(3)>>b if b<w else 0
        elif op=='sra':
            x=a(3); b=a(4); sx=x-(1<<w) if x>>(w-1)&1 else x
            v=(sx>>min(b,w))&m
        else: raise Exception(op)
        memo[j]=v
    if neg: v=~v&((1<<W(j))-1)
    return v

# FSM width and the free 'bx default inputs of each FSM's next-state function
FW = W(byname['instance_A.ap_CS_fsm'])
def _undef(inst):
    seen=set(); out=[]
    def go(i):
        j=i.lstrip('-')
        if j in seen: return
        seen.add(j); t=nodes[j]
        if t[1]=='input': out.append(name[j]); return
        if t[1] in('state','const','constd','consth','zero','one','ones','sort'): return
        for x in (t[3:4] if t[1] in('slice','uext','sext') else t[3:]): go(x)
    go(nxt[byname[f'instance_{inst}.ap_CS_fsm']]); return out
UNDEF = {k:_undef(k) for k in 'AB'}

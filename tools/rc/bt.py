import sys,re
sys.setrecursionlimit(100000)
L=[l.split(';')[0].split() for l in open('m.btor2') if l.strip() and not l.startswith(';')]
N={t[0]:t for t in L}
NXT={t[3]:t[4] for t in L if t[1]=='next'}
INIT={t[3]:t[4] for t in L if t[1]=='init'}
def W(j):
    j=j.lstrip('-'); s=N[N[j][2]]; return int(s[3])
LEAF=('state','input','const','constd','consth','zero','one','ones')
def lit(t):
    op=t[1]
    if op=='const': return f"{int(t[3],2)}'{len(t[3])}"
    if op=='constd': return f"{t[3]}'d"
    if op=='consth': return f"0x{t[3]}"
    return {'zero':'0','one':'1','ones':'~0'}[op]
uses={}
for t in L:
    if t[1] in LEAF or t[1] in('sort','next','init'): continue
    for x in t[3:]:
        x=x.lstrip('-')
        if x in N and N[x][1]!='sort': uses[x]=uses.get(x,0)+1
def pp(i,d):
    neg=i.startswith('-'); j=i.lstrip('-'); t=N[j]; op=t[1]
    if op in('state','input'): s=('s' if j in NXT else 'IN')+j
    elif op in LEAF: s=lit(t)
    elif d<=0: s='#'+j
    else:
        a=[x for x in t[3:]]
        if op=='slice': s=f"{pp(a[0],d-1)}[{a[1]}:{a[2]}]" if a[1]!=a[2] else f"{pp(a[0],d-1)}[{a[1]}]"
        elif op in('uext','sext'): s=f"{op}{a[1]}({pp(a[0],d-1)})"
        elif op=='ite': s=f"({pp(a[0],d-1)} ? {pp(a[1],d-1)} : {pp(a[2],d-1)})"
        elif op=='not': s=f"!{pp(a[0],d-1)}"
        elif op=='concat':
            parts=[];
            def flat(x):
                if not x.startswith('-') and N[x][1]=='concat' and uses.get(x,0)<=1: flat(N[x][3]); flat(N[x][4])
                else: parts.append(x)
            flat(j); s='{'+','.join(pp(p,d-1) for p in parts)+'}'
        else:
            sym={'and':'&','or':'|','xor':'^','eq':'==','neq':'!=','add':'+','sub':'-','ult':'<u','ulte':'<=u','ugt':'>u','ugte':'>=u','slt':'<s','slte':'<=s','sgt':'>s','sgte':'>=s','mul':'*','sll':'<<','srl':'>>','sra':'>>>','implies':'->'}.get(op)
            if sym and len(a)==2: s=f"({pp(a[0],d-1)} {sym} {pp(a[1],d-1)})"
            else: s=f"{op}({','.join(pp(x,d-1) for x in a)})"
    return ('!' if neg else '')+s
def cone(roots,through_state=False):
    seen=set(); st=set(); stack=list(roots)
    while stack:
        j=stack.pop().lstrip('-')
        if j in seen: continue
        seen.add(j); t=N[j]
        if t[1] in('state','input'):
            st.add(j)
            if through_state and j in NXT: stack.append(NXT[j])
            continue
        if t[1] in LEAF: continue
        for x in (t[3:4] if t[1] in('slice','uext','sext') else t[3:]): stack.append(x)
    return st
if __name__=='__main__':
    d=int(sys.argv[1])
    for x in sys.argv[2:]:
        if x.startswith('n'): x=NXT[x[1:]]; 
        print(x, 'w=%d'%W(x), ':', pp(x,d)); print()

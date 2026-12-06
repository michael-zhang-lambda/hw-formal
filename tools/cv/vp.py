from bt import *
import bt
# map visible-value nodes to names
VIS={}
QD={}
for q,n in NXT.items():
    t=N[n]
    # pattern: ite IN21 (ite s18 r (ite edge D Q)) r
    if t[1]=='ite' and t[3]=='21':
        inner=t[4]; ti=N[inner.lstrip('-')]
        if ti[1]=='ite' and ti[3]=='18':
            e=N[ti[5]]
            if e[1]=='ite' and e[5]==q:
                VIS[n]='V'+q; VIS[inner]='v'+q; VIS[ti[5]]='w'+q; QD[q]=e[4]
SEEN=set()
def pp2(i,d):
    neg=i.startswith('-'); j=i.lstrip('-')
    if j in VIS: return ('!' if neg else '')+VIS[j]
    t=N[j]; op=t[1]
    if op in('state','input'): s=('s' if j in NXT else 'IN')+j
    elif op in LEAF: s=lit(t)
    elif d<=0: s='#'+j; SEEN.add(j)
    else:
        a=t[3:]
        if op=='slice': s=f"{pp2(a[0],d-1)}[{a[1]}:{a[2]}]" if a[1]!=a[2] else f"{pp2(a[0],d-1)}[{a[1]}]"
        elif op in('uext','sext'): s=f"{op}{a[1]}({pp2(a[0],d-1)})"
        elif op=='ite': s=f"({pp2(a[0],d-1)} ? {pp2(a[1],d-1)} : {pp2(a[2],d-1)})"
        elif op=='not': s=f"!{pp2(a[0],d-1)}"
        elif op=='concat':
            parts=[]
            def flat(x):
                if not x.startswith('-') and x not in VIS and N[x][1]=='concat' and uses.get(x,0)<=1: flat(N[x][3]); flat(N[x][4])
                else: parts.append(x)
            flat(j); s='{'+','.join(pp2(p,d-1) for p in parts)+'}'
        else:
            sym={'and':'&','or':'|','xor':'^','eq':'==','neq':'!=','add':'+','sub':'-','ult':'<u','ulte':'<=u','ugt':'>u','ugte':'>=u','slt':'<s','slte':'<=s','sgt':'>s','sgte':'>=s','mul':'*','sll':'<<','srl':'>>','sra':'>>>','implies':'->'}.get(op)
            if sym and len(a)==2: s=f"({pp2(a[0],d-1)} {sym} {pp2(a[1],d-1)})"
            else: s=f"{op}({','.join(pp2(x,d-1) for x in a)})"
    return ('!' if neg else '')+s
if __name__=='__main__':
    import sys
    d=int(sys.argv[1]); todo=sys.argv[2:]
    rec = d<0; d=abs(d)
    done=set()
    while todo:
        x=todo.pop(0)
        if x.startswith('D'): x=NXT[QD[x[1:]]]
        elif x.startswith('n'): x=NXT[x[1:]]
        if x in done: continue
        done.add(x); SEEN.clear()
        print(f"#{x} w={W(x)} := {pp2(x,d)}\n")
        if rec: todo += sorted(SEEN-done, key=int)

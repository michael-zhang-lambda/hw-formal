import random, sys
from bt import *
sys.setrecursionlimit(1000000)
STATES=[t[0] for t in L if t[1]=='state']
REGS=[j for j in STATES if j in NXT]
INS=[j for j in STATES if j not in NXT]
CONS=[t[2] for t in L if t[1]=='constraint']
BAD=[t[2] for t in L if t[1]=='bad']
ORDER=[]  # topological order of combinational nodes
def topo():
    seen=set()
    roots=list(NXT.values())+list(INIT.values())+CONS+BAD
    for r in roots:
        stack=[(r.lstrip('-'),0)]
        while stack:
            j,k=stack.pop()
            if k==0:
                if j in seen: continue
                seen.add(j); t=N[j]
                if t[1] in LEAF: ORDER.append(j); continue
                stack.append((j,1))
                args=t[3:4] if t[1] in('slice','uext','sext') else t[3:]
                for a in args:
                    a=a.lstrip('-')
                    if a not in seen: stack.append((a,0))
            else: ORDER.append(j)
topo()
def mk():
    # compile to python source
    lines=['def ev(E):']
    def ref(x):
        if x.startswith('-'):
            j=x[1:]; return f"(~E['{j}']&{(1<<W(j))-1})"
        return f"E['{x}']"
    for j in ORDER:
        t=N[j]; op=t[1]
        if op in('state','input'): continue
        w=W(j); m=(1<<w)-1
        a=lambda k: ref(t[k])
        if op=='const': e=str(int(t[3],2))
        elif op=='constd': e=str(int(t[3])&m)
        elif op=='consth': e=str(int(t[3],16))
        elif op=='zero': e='0'
        elif op=='one': e='1'
        elif op=='ones': e=str(m)
        elif op=='slice': e=f"(({a(3)}>>{t[5]})&{m})"
        elif op=='uext': e=a(3)
        elif op=='sext':
            wx=W(t[3]); e=f"(({a(3)}|{((1<<w)-1)^((1<<wx)-1)}) if ({a(3)}>>{wx-1})&1 else {a(3)})"
        elif op=='not': e=f"(~{a(3)}&{m})"
        elif op=='neg': e=f"((-{a(3)})&{m})"
        elif op=='and': e=f"({a(3)}&{a(4)})"
        elif op=='or': e=f"({a(3)}|{a(4)})"
        elif op=='xor': e=f"({a(3)}^{a(4)})"
        elif op=='xnor': e=f"(~({a(3)}^{a(4)})&{m})"
        elif op=='nand': e=f"(~({a(3)}&{a(4)})&{m})"
        elif op=='nor': e=f"(~({a(3)}|{a(4)})&{m})"
        elif op=='eq': e=f"int({a(3)}=={a(4)})"
        elif op=='neq': e=f"int({a(3)}!={a(4)})"
        elif op=='ite': e=f"({a(4)} if {a(3)} else {a(5)})"
        elif op=='concat': e=f"(({a(3)}<<{W(t[4])})|{a(4)})"
        elif op=='redor': e=f"int({a(3)}!=0)"
        elif op=='redand': e=f"int({a(3)}=={(1<<W(t[3]))-1})"
        elif op=='redxor': e=f"(bin({a(3)}).count('1')&1)"
        elif op=='add': e=f"(({a(3)}+{a(4)})&{m})"
        elif op=='sub': e=f"(({a(3)}-{a(4)})&{m})"
        elif op=='mul': e=f"(({a(3)}*{a(4)})&{m})"
        elif op=='ult': e=f"int({a(3)}<{a(4)})"
        elif op=='ulte': e=f"int({a(3)}<={a(4)})"
        elif op=='ugt': e=f"int({a(3)}>{a(4)})"
        elif op=='ugte': e=f"int({a(3)}>={a(4)})"
        elif op in('slt','slte','sgt','sgte'):
            wx=W(t[3]); s=lambda v:f"(({v})-((({v})>>{wx-1})&1)*{1<<wx})"
            o={'slt':'<','slte':'<=','sgt':'>','sgte':'>='}[op]
            e=f"int({s(a(3))}{o}{s(a(4))})"
        elif op=='sll': e=f"(({a(3)}<<{a(4)})&{m} if {a(4)}<{w} else 0)"
        elif op=='srl': e=f"({a(3)}>>{a(4)} if {a(4)}<{w} else 0)"
        elif op=='sra':
            e=f"((((({a(3)})-((({a(3)})>>{w-1})&1)*{1<<w}))>>min({a(4)},{w}))&{m})"
        elif op=='implies': e=f"int((not {a(3)}) or {a(4)})"
        elif op=='iff': e=f"int({a(3)}=={a(4)})"
        elif op=='udiv': e=f"(({a(3)}//{a(4)}) if {a(4)} else {m})"
        elif op=='urem': e=f"(({a(3)}%{a(4)}) if {a(4)} else {a(3)})"
        else: raise Exception(op)
        lines.append(f" E['{j}']={e}")
    return '\n'.join(lines)
src=mk()
G={}
exec(compile(src,'gen','exec'),G)
EV=G['ev']
def val(E,x):
    j=x.lstrip('-'); v=E[j]
    return (~v&((1<<W(j))-1)) if x.startswith('-') else v
def init_state(rng):
    E={}
    for j in STATES: E[j]=rng.getrandbits(W(j))
    for t in L:
        if t[1]=='input': E[t[0]]=rng.getrandbits(W(t[0]))
    # evaluate inits (they're constants or over states)
    EV(E)
    S={}
    for j in REGS:
        S[j]=val(E,INIT[j]) if j in INIT else E[j]
    return S
def step(S,I):
    E=dict(S); E.update(I); EV(E)
    return E, {j:val(E,NXT[j]) for j in REGS}
def cons_ok(E): return all(val(E,c) for c in CONS)
def bad(E): return any(val(E,b) for b in BAD)

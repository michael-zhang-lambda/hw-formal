"""Generic BTOR2 simulator with arrays (tuples). Usage: import asim; m=asim.Model(path)."""
import sys
sys.setrecursionlimit(1000000)
class Model:
    def __init__(s,path):
        L=[l.split(';')[0].split() for l in open(path) if l.strip() and not l.startswith(';')]
        s.L=L; N={t[0]:t for t in L}; s.N=N
        s.SORT={t[0]:t for t in L if t[1]=='sort'}
        s.NXT={t[3]:t[4] for t in L if t[1]=='next'}; s.INIT={t[3]:t[4] for t in L if t[1]=='init'}
        s.STATES=[t[0] for t in L if t[1]=='state']; s.INPS=[t[0] for t in L if t[1]=='input']
        s.CONS=[t[2] for t in L if t[1]=='constraint']; s.BAD=[t[2] for t in L if t[1]=='bad']
        s.compile()
    def sort(s,j): return s.SORT[s.N[j.lstrip('-')][2]]
    def isarr(s,j): return s.sort(j)[2]=='array'
    def W(s,j):
        t=s.sort(j)
        return int(t[3]) if t[2]=='bitvec' else int(s.SORT[t[4]][3])
    def IW(s,j): return int(s.SORT[s.sort(j)[3]][3])
    def compile(s):
        N=s.N; LEAF=('state','input','const','constd','consth','zero','one','ones')
        order=[]; seen=set()
        roots=list(s.NXT.values())+list(s.INIT.values())+s.CONS+s.BAD
        for r in roots:
            stack=[(r.lstrip('-'),0)]
            while stack:
                j,k=stack.pop()
                if k==0:
                    if j in seen: continue
                    seen.add(j); t=N[j]
                    if t[1] in LEAF: order.append(j); continue
                    stack.append((j,1))
                    args=t[3:4] if t[1] in('slice','uext','sext') else t[3:]
                    for a in args:
                        a=a.lstrip('-')
                        if a in N and N[a][1]!='sort' and a not in seen: stack.append((a,0))
                else: order.append(j)
        lines=['def ev(E):']
        def ref(x):
            if x.startswith('-'):
                j=x[1:]; return f"(~E['{j}']&{(1<<s.W(j))-1})"
            return f"E['{x}']"
        for j in order:
            t=N[j]; op=t[1]
            if op in('state','input'): continue
            a=lambda k: ref(t[k])
            if op=='read': e=f"{a(3)}[{a(4)}]"
            elif op=='write': e=f"({a(3)}[:{a(4)}]+({a(5)},)+{a(3)}[{a(4)}+1:])"
            elif op=='ite': e=f"({a(4)} if {a(3)} else {a(5)})"
            elif op in('eq','neq') and s.isarr(t[3]):
                e=f"int({a(3)}{'==' if op=='eq' else '!='}{a(4)})"
            else:
                w=s.W(j); m=(1<<w)-1
                if op=='const': e=str(int(t[3],2))
                elif op=='constd': e=str(int(t[3])&m)
                elif op=='consth': e=str(int(t[3],16))
                elif op=='zero': e='0'
                elif op=='one': e='1'
                elif op=='ones': e=str(m)
                elif op=='slice': e=f"(({a(3)}>>{t[5]})&{m})"
                elif op=='uext': e=a(3)
                elif op=='sext':
                    wx=s.W(t[3]); e=f"(({a(3)}|{((1<<w)-1)^((1<<wx)-1)}) if ({a(3)}>>{wx-1})&1 else {a(3)})"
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
                elif op=='concat': e=f"(({a(3)}<<{s.W(t[4])})|{a(4)})"
                elif op=='redor': e=f"int({a(3)}!=0)"
                elif op=='redand': e=f"int({a(3)}=={(1<<s.W(t[3]))-1})"
                elif op=='redxor': e=f"(bin({a(3)}).count('1')&1)"
                elif op=='add': e=f"(({a(3)}+{a(4)})&{m})"
                elif op=='sub': e=f"(({a(3)}-{a(4)})&{m})"
                elif op=='mul': e=f"(({a(3)}*{a(4)})&{m})"
                elif op=='ult': e=f"int({a(3)}<{a(4)})"
                elif op=='ulte': e=f"int({a(3)}<={a(4)})"
                elif op=='ugt': e=f"int({a(3)}>{a(4)})"
                elif op=='ugte': e=f"int({a(3)}>={a(4)})"
                elif op in('slt','slte','sgt','sgte'):
                    wx=s.W(t[3]); sg=lambda v:f"(({v})-((({v})>>{wx-1})&1)*{1<<wx})"
                    o={'slt':'<','slte':'<=','sgt':'>','sgte':'>='}[op]
                    e=f"int({sg(a(3))}{o}{sg(a(4))})"
                elif op=='sll': e=f"(({a(3)}<<{a(4)})&{m} if {a(4)}<{w} else 0)"
                elif op=='srl': e=f"({a(3)}>>{a(4)} if {a(4)}<{w} else 0)"
                elif op=='sra': e=f"((((({a(3)})-((({a(3)})>>{w-1})&1)*{1<<w}))>>min({a(4)},{w}))&{m})"
                elif op=='implies': e=f"int((not {a(3)}) or {a(4)})"
                elif op=='iff': e=f"int({a(3)}=={a(4)})"
                elif op=='udiv': e=f"(({a(3)}//{a(4)}) if {a(4)} else {m})"
                elif op=='urem': e=f"(({a(3)}%{a(4)}) if {a(4)} else {a(3)})"
                else: raise Exception(op)
            lines.append(f" E['{j}']={e}")
        G={}; exec(compile('\n'.join(lines),'gen','exec'),G); s.EV=G['ev']
    def val(s,E,x):
        j=x.lstrip('-'); v=E[j]
        return (~v&((1<<s.W(j))-1)) if x.startswith('-') else v
    def step(s,S,I):
        E=dict(S); E.update(I); s.EV(E)
        return E,{j:s.val(E,s.NXT[j]) for j in s.STATES if j in s.NXT}
    def cons_ok(s,E): return all(s.val(E,c) for c in s.CONS)
    def bad(s,E): return any(s.val(E,b) for b in s.BAD)

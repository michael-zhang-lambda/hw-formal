"""Decode-stage branches as speculation sources; mpft_valid tracks decode+dispatched branches."""
from gen_rc import S,b,imp,AND,OR,NOT
from gen_spec import H,G,kill
IDV={k:NOT(b(S(f'RTL.inv{k}_id'))) for k in (1,2)}
IDB={k:AND(IDV[k],b(S(f'RTL.isbranch{k}_id'))) for k in (1,2)}
SP={k:S(f'RTL.sptag{k}_id') for k in (1,2)}
GA=[(g[0],g[2]) for g in G]+[(IDB[k],SP[k]) for k in (1,2)]
C=[]
for (bh,th,sh,nh) in H:
    for k in (1,2): C.append(imp(AND(bh,IDB[k]),NOT(kill(sh,SP[k]))))
C+=[imp(AND(IDV[1],IDB[2]),NOT(kill(SP[1],SP[2]))), imp(AND(IDV[2],IDB[1]),kill(SP[2],SP[1]))]
for k in (1,2): C.append(imp(IDB[k],kill(SP[k],SP[k])))
mv=S('RTL.mpft.mpft_valid')
for j in range(5):
    oh=f"#b{1<<j:05b}"
    C.append(imp(f"(= ((_ extract {j} {j}) {mv}) #b1)", OR(*[AND(g,f"(= {s} {oh})") for g,s in GA])))
    for g,s in GA: C.append(imp(AND(g,f"(= {s} {oh})"),f"(= ((_ extract {j} {j}) {mv}) #b1)"))
for i in range(len(GA)):
    for j in range(i+1,len(GA)): C.append(imp(AND(GA[i][0],GA[j][0]),NOT(f"(= {GA[i][1]} {GA[j][1]})")))
for c in C: print(c)

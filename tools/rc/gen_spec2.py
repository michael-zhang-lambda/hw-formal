"""Rotation relations between speculation tags, and mpft_valid vs in-flight branch tags."""
from gen_rc import S,b,imp,AND,OR,NOT
from gen_spec import H,G
def rot(x,k):  # rotate left by k (5 bits)
    k%=5
    return x if k==0 else f"((_ rotate_left {k}) {x})"
X=[('true',S('RTL.taggen.tagreg'),'tagreg')]
for k in (1,2):
    X.append((NOT(b(S(f'RTL.inv{k}_id'))),S(f'RTL.sptag{k}_id'),f'id{k}'))
    X.append((AND(NOT(b(S(f'RTL.inv{k}_id'))),b(S(f'RTL.isbranch{k}_id'))),S(f'RTL.sptag{k}_id'),f'idbr{k}'))
X+= [(g[0],g[2],g[3]) for g in G]
Y=X+[(h[0],h[2],h[3]) for h in H if h not in G]
C=[]
for (gx,x,nx) in X:
    for (gy,y,ny) in Y:
        if nx==ny: continue
        for k in range(5):
            C.append(imp(AND(gx,gy) if gx!='true' else gy, f"(= {y} {rot(x,k)})"))
mv=S('RTL.mpft.mpft_valid')
for j in range(5):
    oh=f"#b{1<<j:05b}"
    C.append(imp(f"(= ((_ extract {j} {j}) {mv}) #b1)", OR(*[AND(g[0],f"(= {g[2]} {oh})") for g in G])))
    for g in G: C.append(imp(AND(g[0],f"(= {g[2]} {oh})"),f"(= ((_ extract {j} {j}) {mv}) #b1)"))
for c in C: print(c)

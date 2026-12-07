"""mpft structure: valid tags form a cyclic interval ending at tagreg; value_i[j] = (i at/after j) among valid tags."""
from gen_rc import S,imp,AND,OR
tr=S('RTL.taggen.tagreg'); mv=S('RTL.mpft.mpft_valid')
def oh(t): return f"#b{1<<t:05b}"
def bit(x,k): return f"(= ((_ extract {k} {k}) {x}) #b1)"
C=[]
for t in range(5):
    masks=[0]+[sum(1<<((t-d)%5) for d in range(n)) for n in range(1,6)]
    C.append(imp(f"(= {tr} {oh(t)})",OR(*[f"(= {mv} #b{m:05b})" for m in masks])))
    C.append(imp(f"(= {tr} {oh(t)})",OR(*[f"(= {mv} #b{m:05b})" for m in masks if m])))
    for i in range(5):
        for j in range(5):
            v=int((i-j)%5 <= (t-j)%5)
            C.append(imp(AND(f"(= {tr} {oh(t)})",bit(mv,i),bit(mv,j)), bit(S(f'RTL.mpft.value{i}'),j) if v else f"(not {bit(S(f'RTL.mpft.value{i}'),j)})"))
for c in C: print(c)

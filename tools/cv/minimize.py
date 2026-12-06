import sys,cvm
from hou import load
cands=load(sys.argv[1])
def ok(cs):
    pre=[cvm.inst(c,"pre") for c in cs]
    r,_=cvm.solve(["cons_pre","bad_pre"]+pre)
    if r!='unsat': return False
    r,_=cvm.solve(["cons_pre"]+pre+["cons_post","(not (and "+" ".join(cvm.inst(c,"post") for c in cs)+" true))"])
    return r=='unsat'
assert ok(cands)
order=sorted(range(len(cands)),key=lambda j:-len(cands[j]))
keep=list(cands)
for j in order:
    c=cands[j]; trial=[x for x in keep if x!=c]
    if ok(trial): keep=trial; print('drop',j,len(keep),flush=True)
open(sys.argv[1]+'.min','w').write("\n".join(keep)+"\n")
print('kept',len(keep))

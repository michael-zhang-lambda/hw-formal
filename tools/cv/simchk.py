import sim,random,sys,sev
from gen3 import G
from collections import Counter
cf=sys.argv[1]; lines=[l.strip() for l in open(cf) if l.strip() and not l.startswith(';')]
C=sev.Cands(lines)
a,b,n=int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
viol=Counter(); first={}
def consok(E): return sim.cons_ok(E)
tot=0
for seed in range(a,b):
    r=random.Random(seed); g=G(r); S=sim.init_state(r)
    for t in range(n):
        res=g.next_inputs(S)
        if res is None: break
        I,E,S2=res; tot+=1
        for k,v in enumerate(C.check(E,S)):
            if not v:
                viol[k]+=1
                if k not in first: first[k]=(seed,t)
        S=S2
print('steps',tot)
for k in sorted(viol): print('VIOL',k,viol[k],first[k],lines[k][:150])
open(cf+'.ok','w').write("\n".join(l for k,l in enumerate(lines) if k not in viol)+"\n")

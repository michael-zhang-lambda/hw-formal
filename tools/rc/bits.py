"""Mine 2-literal clauses over RTL flag bits by bit-packed random simulation. bits.py SEEDS STEPS OUT"""
import sys,random,sim,bt,rsim
W=bt.W
B=[]  # (id, bit)
for t in bt.L:
    if t[1]=='state' and len(t)>3 and t[3].startswith('RTL.') and '[' not in t[3]:
        w=W(t[0]); n=t[3]
        if w<=4 or (w<=8 and any(k in n for k in ('vec','valid','busy','tagreg','spec','mpft'))):
            B+=[(t[0],k) for k in range(w)]
print(len(B),'bits',flush=True)
M=[0]*len(B); N=0
for seed in range(int(sys.argv[1])):
    r=random.Random(1000+seed); MEM={}; rsim.MIX[0]=seed%3
    def word(a):
        if a not in MEM: MEM[a]=rsim.rinst(r)
        return MEM[a]
    S=sim.init_state(r); S['2808']=0
    for t in range(int(sys.argv[2])):
        I={j:r.getrandbits(W(j)) for j in rsim.INP}
        I['105']=int(t==0 or r.random()<0.003); I['104']=0
        b=S['1916']&~15&0xffffffff; I['44']=sum(word((b+4*i)&0xfff)<<(32*i) for i in range(4))
        I['37']=int(r.random()<0.3); I['39']=r.getrandbits(2)
        I['35']=(S['1916']+r.choice([8,16,-8,32,4,-16]))&0xfffffffc if r.random()<.8 else r.getrandbits(32)
        I['41']=int(r.random()<0.1)
        E,S2=sim.step(S,I)
        if t>0:
            for k,(j,bi) in enumerate(B):
                if (S[j]>>bi)&1: M[k]|=1<<N
            N+=1
        S=S2
ALL=(1<<N)-1
const=[k for k in range(len(B)) if M[k] in (0,ALL)]
print(N,'states',len(const),'constant bits',flush=True)
def lit(k,v):
    j,bi=B[k]; return f"(= ((_ extract {bi} {bi}) S({j})) #b{v})" if W(j)>1 else f"(= S({j}) #b{v})"
out=[lit(k,1 if M[k] else 0) for k in const]
live=[k for k in range(len(B)) if k not in set(const)]
for a in range(len(live)):
    i=live[a]; mi=M[i]
    for b_ in range(a+1,len(live)):
        j=live[b_]; mj=M[j]
        for vi,xi in ((1,mi),(0,ALL^mi)):
            for vj,xj in ((1,mj),(0,ALL^mj)):
                if xi|xj==ALL: out.append(f"(or {lit(i,vi)} {lit(j,vj)})")
open(sys.argv[3],'w').write('\n'.join(out)+'\n'); print(len(out),'clauses')

"""Mine decode-slot clauses guarded by slot validity: (not inv_k) => lit / (lit|lit). bits_id.py SEEDS STEPS OUT"""
import sys,random,re,sim,bt,rsim
W=bt.W
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
out=[]
for k in (1,2):
    B=[]
    for t in bt.L:
        if t[1]=='state' and len(t)>3 and re.fullmatch(rf'RTL\.\w*_{k}_id|RTL\.\w*{k}_id',t[3]) and W(t[0])<=4 and t[3]!=f'RTL.inv{k}_id':
            B+=[(t[0],j) for j in range(W(t[0]))]
            if W(t[0])>1: B+=[(t[0],('eq',v)) for v in range(1<<W(t[0]))]
    inv=NM[f'RTL.inv{k}_id']
    M=[0]*len(B); N=0
    for seed in range(int(sys.argv[1])):
        r=random.Random(2000+seed); MEM={}; rsim.MIX[0]=seed%3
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
            if t>0 and S[inv]==0:
                for i,(j,bi) in enumerate(B):
                    if (S[j]==bi[1]) if isinstance(bi,tuple) else ((S[j]>>bi)&1): M[i]|=1<<N
                N+=1
            S=S2
    ALL=(1<<N)-1
    def lit(i,v):
        j,bi=B[i]
        if isinstance(bi,tuple):
            e=f"(= S({j}) (_ bv{bi[1]} {W(j)}))"; return e if v else f"(not {e})"
        return f"(= ((_ extract {bi} {bi}) S({j})) #b{v})" if W(j)>1 else f"(= S({j}) #b{v})"
    g=f"(not (= S({inv}) #b1))"
    cst=[i for i in range(len(B)) if M[i] in (0,ALL)]
    out+=[f"(=> {g} {lit(i,1 if M[i] else 0)})" for i in cst]
    live=[i for i in range(len(B)) if i not in set(cst)]
    for a in range(len(live)):
        for c in range(a+1,len(live)):
            i,j=live[a],live[c]
            for vi,xi in ((1,M[i]),(0,ALL^M[i])):
                for vj,xj in ((1,M[j]),(0,ALL^M[j])):
                    if xi|xj==ALL: out.append(f"(=> {g} (or {lit(i,vi)} {lit(j,vj)}))")
    print('slot',k,len(B),'bits',N,'states',len(out),flush=True)
open(sys.argv[3],'w').write('\n'.join(out)+'\n')

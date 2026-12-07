import random,sim,bt,rsim,sys
from drv import enc_i,enc_b
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W; g=lambda S,n: S[NM[n]]
BEQ=enc_b(8,0,0,0)
tot=0; stall=0
for seed in range(int(sys.argv[1]),int(sys.argv[2])):
    r0=random.Random(seed); ps=r0.choice([.03,.05,.08]); pl=r0.choice([.01,.02,.05]); pb=r0.choice([.003,.005,.01])
    def dinst(r):
        k=r.random()
        if k<ps: return (5<<20)|(5<<15)|(2<<12)|0x23
        if k<ps+pl: return enc_i(0,5,2,5,0x03)
        if k<ps+pl+pb: return BEQ
        return enc_i(r.getrandbits(12),0,0,r.choice([6,7,8,9]),0x13)
    r=random.Random(seed); MEM={}
    def word(a):
        if a not in MEM: MEM[a]=dinst(r)
        return MEM[a]
    S=sim.init_state(r); S['2808']=0
    for t in range(1500):
        I={j:r.getrandbits(W(j)) for j in rsim.INP}
        I['105']=int(t==0); I['104']=0
        b=S['1916']&~15&0xffffffff; I['44']=sum(word((b+4*i)&0xfff)<<(32*i) for i in range(4))
        I['37']=0; I['39']=0; I['35']=0; I['41']=0; I['42']=r.choice([0,0,4,8])
        E,S2=sim.step(S,I)
        c=g(S,'RTL.rob.comptr')
        if g(S,'RTL.rrf_fl.freenum')==0 and not (g(S,'RTL.rob.finish')>>c)&1: stall+=1
        if g(S,'RTL.kirin.busy') and not E['1481'] and (g(S,'RTL.buf_rrftag_branch')+1)%64==c:
            tot+=1; print('HIT seed',seed,ps,pl,pb,'t',t,'free',g(S,'RTL.rrf_fl.freenum'),'->',g(S2,'RTL.rrf_fl.freenum'),flush=True); break
        S=S2
    if seed%20==0: print('seed',seed,'hits',tot,'full+stalled-head cycles',stall,flush=True)
print('done hits',tot)

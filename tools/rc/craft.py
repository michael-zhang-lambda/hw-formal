import random,sim,bt,rsim
from drv import enc_i,enc_b
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W; g=lambda S,n: S[NM[n]]
BEQ=enc_b(8,0,0,0)
def run(seed,ps,pb,OV,T=1500):
    def dinst(r):
        k=r.random()
        if k<ps: return (5<<20)|(5<<15)|(2<<12)|0x23
        if k<ps+pb: return BEQ
        return enc_i(r.getrandbits(12),0,0,r.choice([6,7,8,9]),0x13)
    r=random.Random(seed); MEM={}
    def word(a):
        if a not in MEM: MEM[a]=dinst(r)
        return OV.get(a,MEM[a])
    S=sim.init_state(r); S['2808']=0; firstfull=None; hits=[]; tr=[]
    for t in range(T):
        I={j:r.getrandbits(W(j)) for j in rsim.INP}
        I['105']=int(t==0); I['104']=0
        b=S['1916']&~15&0xffffffff; I["44"]=sum(word((b+4*i)&0xfffff)<<(32*i) for i in range(4))
        I['37']=0; I['39']=0; I['35']=0; I['41']=0
        E,S2=sim.step(S,I)
        if firstfull is None and S[NM['RTL.rrf_fl.freenum']]==0:
            y=(g(S,'RTL.rrf_fl.rrfptr')-1)%64; firstfull=(t,g(S,f'RTL.rob.inst_pc[{y}]')&0xfffff)
        if g(S,'RTL.kirin.busy') and not E['1481'] and (g(S,'RTL.buf_rrftag_branch')+1)%64==g(S,'RTL.rob.comptr'):
            hits.append((t,g(S,'RTL.rrf_fl.freenum'),g(S2,'RTL.rrf_fl.freenum')))
        S=S2
    return firstfull,hits
for seed in range(6):
    ff,_=run(seed,.05,.005,{})
    if not ff: continue
    OV={}
    for it in range(4):
        ff2,h=run(seed,.05,.005,OV)
        print('seed',seed,'iter',it,'firstfull',ff2,'hits',h[:2],flush=True)
        if h or not ff2: break
        OV[ff2[1]]=BEQ
    if h: break

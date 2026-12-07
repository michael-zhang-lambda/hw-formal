import random,sim,bt,rsim,sys
from drv import enc_i,enc_b
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W; g=lambda S,n: S[NM[n]]
def run(seed,ps,pb,T=1500,verbose=False):
    def dinst(r):
        k=r.random()
        if k<ps: return (5<<20)|(5<<15)|(2<<12)|0x23                    # sw x5,0(x5)
        if k<ps+pb: return enc_b(8,0,0,0)                                # beq x0,x0,+8 (taken)
        return enc_i(r.getrandbits(12),0,0,r.choice([6,7,8,9]),0x13)
    r=random.Random(seed); MEM={}
    def word(a):
        if a not in MEM: MEM[a]=dinst(r)
        return MEM[a]
    S=sim.init_state(r); S['2808']=0; full=0; hits=[]
    for t in range(T):
        I={j:r.getrandbits(W(j)) for j in rsim.INP}
        I['105']=int(t==0); I['104']=0
        b=S['1916']&~15&0xffffffff; I['44']=sum(word((b+4*i)&0xfff)<<(32*i) for i in range(4))
        I['37']=0; I['39']=0; I['35']=0; I['41']=0
        E,S2=sim.step(S,I)
        full+= S[NM['RTL.rrf_fl.freenum']]==0
        if g(S,'RTL.kirin.busy') and not E['1481'] and (g(S,'RTL.buf_rrftag_branch')+1)%64==g(S,'RTL.rob.comptr'):
            hits.append((t,g(S,'RTL.rrf_fl.freenum'),g(S2,'RTL.rrf_fl.freenum')))
        S=S2
    return full,hits
if __name__=='__main__':
    for ps,pb in ((.95,.01),(.9,.02),(.97,.005),(.85,.03)):
        tot=[run(s,ps,pb) for s in range(6)]
        print(ps,pb,'full cycles',sum(f for f,_ in tot),'hits',sum(len(h) for _,h in tot), [h[:1] for _,h in tot if h][:2])

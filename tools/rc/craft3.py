import random,sim,bt,rsim,sys
from drv import enc_i,enc_b
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W; g=lambda S,n: S[NM[n]]
SW=(5<<20)|(6<<15)|(2<<12)|0x23          # sw x5,0(x6)
LW=enc_i(0,6,2,7,0x03)                     # lw x7,0(x6)
ADDI=lambda k: enc_i(k&0x7ff,0,0,8+(k%4),0x13)
BEQ=enc_b(8,0,0,0)
def prog(nst,nadd,base=0x100):
    P={}; a=base
    for i in range(nst): P[a]=SW; a+=4
    P[a]=LW; a+=4
    for i in range(nadd): P[a]=ADDI(i); a+=4
    P[a]=BEQ; brpc=a; a+=4
    for i in range(40): P[a]=ADDI(i+100); a+=4
    return P,brpc
def run(nst,nadd,T=300,verbose=False):
    P,brpc=prog(nst,nadd)
    r=random.Random(0)
    S=sim.init_state(r); S['2808']=0
    S[NM['RTL.pc']]=0x100 if 'RTL.pc' in NM else S['1916']
    out=None; maxw=0
    for t in range(T):
        I={j:0 for j in rsim.INP}
        I['105']=int(t==0)
        pc=S['1916'] if t>0 else 0
        b=pc&~15; I['44']=sum(P.get(b+4*i,ADDI(7))<<(32*i) for i in range(4))
        E,S2=sim.step(S,I)
        maxw=max(maxw,64-g(S,'RTL.rrf_fl.freenum'))
        if g(S,'RTL.kirin.busy') and not E['1481']:
            c=g(S,'RTL.rob.comptr')
            out=(t,'brtag',g(S,'RTL.buf_rrftag_branch'),'comptr',c,'free',g(S,'RTL.rrf_fl.freenum'),'->',g(S2,'RTL.rrf_fl.freenum'),'headfin',(g(S,'RTL.rob.finish')>>c)&1)
            break
        S=S2
    return maxw,out
if __name__=='__main__':
    for nst in (0,8,16,32,40):
        print(nst,run(nst,62),flush=True)

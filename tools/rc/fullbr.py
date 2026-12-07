import random,sim,bt,rsim,sys
from drv import enc_i,enc_b
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W; g=lambda S,n: S[NM[n]]
def dinst(r):
    k=r.random()
    if k<0.5: return (0<<25)|(5<<20)|(5<<15)|(2<<12)|(0<<7)|0x23        # sw x5,0(x5)
    if k<0.6: return enc_b(r.choice([8,16]),0,0,0)                       # beq x0,x0 (always taken)
    return enc_i(r.getrandbits(12),0,0,r.choice([6,7,8,9]),0x13)
hits=0
if __name__!="__main__": sys.argv=[0,"0"]
for seed in range(int(sys.argv[1])):
    r=random.Random(seed); MEM={}
    def word(a):
        if a not in MEM: MEM[a]=dinst(r)
        return MEM[a]
    S=sim.init_state(r); S['2808']=0
    for t in range(1500):
        I={j:r.getrandbits(W(j)) for j in rsim.INP}
        I['105']=int(t==0); I['104']=0
        b=S['1916']&~15&0xffffffff; I['44']=sum(word((b+4*i)&0xfff)<<(32*i) for i in range(4))
        I['37']=0; I['39']=0; I['35']=0; I['41']=0     # predict not-taken: every beq mispredicts
        E,S2=sim.step(S,I)
        if g(S,'RTL.kirin.busy') and not E['1481'] and g(S,'RTL.rrf_fl.freenum')==0 and (g(S,'RTL.buf_rrftag_branch')+1)%64==g(S,'RTL.rob.comptr'):
            hits+=1
            if hits<=3: print('seed',seed,'t',t,'comptr',hex(g(S,'RTL.rob.comptr')),'brtag',hex(g(S,'RTL.buf_rrftag_branch')),'-> freenum',g(S2,'RTL.rrf_fl.freenum'),'rrfptr',hex(g(S2,'RTL.rrf_fl.rrfptr')),'comptr',hex(g(S2,'RTL.rob.comptr')))
        S=S2
print('hits',hits)

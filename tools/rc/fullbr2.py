import random,sim,bt,rsim,sys
from drv import enc_i,enc_b
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W; g=lambda S,n: S[NM[n]]
def mk(ps,pl,pb):
    def dinst(r):
        k=r.random()
        if k<ps: return (5<<20)|(6<<15)|(2<<12)|0x23                  # sw x5,0(x6)
        if k<ps+pl: return enc_i(0,5,2,5,0x03)                         # lw x5,0(x5)  (slow chain)
        if k<ps+pl+pb: return enc_b(8,0,5,1)                           # bne x5,x0,+8 (depends on chain)
        return enc_i(r.getrandbits(12),0,0,r.choice([6,7,8,9]),0x13)
    return dinst
hits=0; best=99
for seed in range(int(sys.argv[1])):
    r=random.Random(seed); ps,pl,pb=r.choice([.3,.5,.6]),r.choice([.05,.1,.2]),r.choice([.02,.05,.1]); dinst=mk(ps,pl,pb); MEM={}
    def word(a):
        if a not in MEM: MEM[a]=dinst(r)
        return MEM[a]
    S=sim.init_state(r); S['2808']=0
    for t in range(1200):
        I={j:r.getrandbits(W(j)) for j in rsim.INP}
        I['105']=int(t==0); I['104']=0
        b=S['1916']&~15&0xffffffff; I['44']=sum(word((b+4*i)&0xfff)<<(32*i) for i in range(4))
        I['37']=int(r.random()<0.5); I['39']=r.getrandbits(2); I['35']=(S['1916']+8)&0xfffffffc; I['41']=0
        I['42']=r.choice([0,4,8,0x100])
        E,S2=sim.step(S,I)
        if g(S,'RTL.kirin.busy') and not E['1481']:
            d=(g(S,'RTL.rrf_fl.rrfptr')-g(S,'RTL.buf_rrftag_branch'))%64 + g(S,'RTL.rrf_fl.freenum')
            best=min(best,d)
            if (g(S,'RTL.buf_rrftag_branch')+1)%64==g(S,'RTL.rob.comptr'):
                hits+=1
                if hits<=2: print('HIT seed',seed,'t',t,'freenum',g(S,'RTL.rrf_fl.freenum'),'->',g(S2,'RTL.rrf_fl.freenum'))
        S=S2
print('hits',hits,'closest (younger entries + free) =',best)

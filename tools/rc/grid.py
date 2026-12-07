import random,sim,bt,rsim,itertools
from drv import enc_i
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W; g=lambda S,n: S[NM[n]]
CH=(1<<20)|(5<<15)|(0<<12)|(5<<7)|0x33     # add x5,x5,x1
LD=enc_i(0,5,2,5,0x03)                      # lw x5,0(x5)
ST=(0<<20)|(0<<15)|(2<<12)|0x23             # sw x0,0(x0)
def run(fc,fl,fs,seed=0,T=700):
    r=random.Random(seed); MEM={}
    def word(a):
        if a not in MEM:
            k=r.random()
            MEM[a]=CH if k<fc else LD if k<fc+fl else ST if k<fc+fl+fs else enc_i(r.getrandbits(11),0,0,r.choice([6,7,8,9]),0x13)
        return MEM[a]
    S=sim.init_state(r); S['2808']=0; maxw=0; fullun=0
    for t in range(T):
        I={j:0 for j in rsim.INP}; I['105']=int(t==0)
        b=S['1916']&~15; I['44']=sum(word((b+4*i)&0xfffff)<<(32*i) for i in range(4))
        E,S=sim.step(S,I)
        w=64-g(S,'RTL.rrf_fl.freenum'); maxw=max(maxw,w)
        c=g(S,'RTL.rob.comptr')
        if w==64 and not (g(S,'RTL.rob.finish')>>c)&1: fullun+=1
    return maxw,fullun
if __name__=='__main__':
    for fc,fl,fs in itertools.product((0.1,0.2),(0.02,0.05),(0,0.05,0.1)):
        print(fc,fl,fs,run(fc,fl,fs),flush=True)

"""Random Ridecore runs (unconstrained except reset): random legal programs, random predictor/dmem.
rsim.py SEEDS STEPS CANDS -> CANDS.sim (candidates true in every visited state)."""
import sys,random,time,sim,bt,sev
from drv import enc_i,enc_b,enc_j
INP=[t[0] for t in bt.L if t[1]=='input']
MIX=[0]
def rinst(r):
    rd,rs1,rs2=(r.choice([0,1,2,3,5,31,r.getrandbits(5)]) for _ in range(3)); k=r.random()
    if MIX[0]==1: k=r.choice([0.1,0.3,0.3,0.45,0.45,0.55,0.9])
    if MIX[0]==2: k=r.choice([0.3,0.35,0.39,0.45,0.6,0.8])
    if k<.25: return enc_i(r.getrandbits(12),rs1,r.choice([0,2,3,4,6,7,1,5]),rd,0x13)
    if k<.40: f3=r.choice([0,1,2,3,4,5,6,7]); f7=0x20 if f3 in(0,5) and r.random()<.3 else (1 if r.random()<.15 else 0); return (f7<<25)|(rs2<<20)|(rs1<<15)|(f3<<12)|(rd<<7)|0x33
    if k<.50: return enc_i(r.getrandbits(12),rs1,2,rd,0x03)
    if k<.58: im=r.getrandbits(12); return ((im>>5)<<25)|(rs2<<20)|(rs1<<15)|(2<<12)|((im&31)<<7)|0x23
    if k<.78: return enc_b(r.choice([8,12,16,-8,-16,32,4]),rs2,rs1,r.choice([0,1,4,5,6,7]))
    if k<.85: return enc_j(r.choice([8,16,-8,32,4,-16]),rd)
    if k<.88: return enc_i(r.choice([0,4,8]),rs1,0,rd,0x67)
    return (r.getrandbits(20)<<12)|(rd<<7)|r.choice([0x37,0x17])
def run(seeds,steps,cands):
    W=bt.W
    fs=[sev.compile_(c,W) for c in cands]; alive=list(range(len(cands))); n=0; t0=time.time()
    for seed in range(seeds):
        r=random.Random(seed); MEM={}; MIX[0]=seed%3
        def word(a):
            if a not in MEM: MEM[a]=rinst(r)
            return MEM[a]
        S=sim.init_state(r); S['2808']=0
        for t in range(steps):
            I={j:r.getrandbits(W(j)) for j in INP}
            I['105']=int(t==0 or r.random()<0.003); I['104']=0
            b=S['1916']&~15&0xffffffff; I['44']=sum(word((b+4*i)&0xfff)<<(32*i) for i in range(4))
            I['37']=int(r.random()<0.3); I['39']=r.getrandbits(2)
            I['35']=(S['1916']+r.choice([8,16,-8,32,4,-16]))&0xfffffffc if r.random()<.8 else r.getrandbits(32)
            I['41']=int(r.random()<0.1)
            E,S2=sim.step(S,I); n+=1
            V=E
            alive=[k for k in alive if fs[k](V)]
            S=S2
        print('seed',seed,'states',n,'alive',len(alive),f'{time.time()-t0:.0f}s',flush=True)
    return [cands[k] for k in alive]
if __name__=='__main__':
    cs=[l.strip() for l in open(sys.argv[3]) if l.strip()]
    out=run(int(sys.argv[1]),int(sys.argv[2]),cs)
    open(sys.argv[3]+'.sim','w').write('\n'.join(out)+'\n')

"""Harness: run a fixed program from reset, predictor not-taken, dmem_data from a function."""
import random,sim,bt,rsim
from drv import enc_i,enc_b,enc_j
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
W=bt.W
def g(S,n): return S[NM[n]]
def R(f7,rs2,rs1,f3,rd,op=0x33): return (f7<<25)|(rs2<<20)|(rs1<<15)|(f3<<12)|(rd<<7)|op
ADDI=lambda rd,rs1,k: enc_i(k,rs1,0,rd,0x13)
ADD=lambda rd,a,b: R(0,b,a,0,rd)
MUL=lambda rd,a,b: R(1,b,a,0,rd)
LW=lambda rd,rs1,k=0: enc_i(k,rs1,2,rd,0x03)
SW=lambda rs2,rs1,k=0: R((k>>5)&127,rs2,rs1,2,k&31,0x23)
BEQ=lambda a,b,off: enc_b(off,b,a,0)
BNE=lambda a,b,off: enc_b(off,b,a,1)
NOP=ADDI(0,0,0)
def run(P,T,dmem=lambda S,t:0,pred=None,trace=False,stop=None,fill=None):
    r=random.Random(0); S=sim.init_state(r); S['2808']=0
    hist=[]
    for t in range(T):
        I={j:0 for j in rsim.INP}
        I['105']=int(t==0)
        pc=S['1916'] if t>0 else 0
        b=pc&~15&0xffffffff
        I['44']=sum(P.get(b+4*i,fill if fill is not None else NOP)<<(32*i) for i in range(4))
        if t<=1: I['44']=0
        I['42']=dmem(S,t)
        if pred: pred(S,I,t)
        E,S2=sim.step(S,I)
        c=g(S,'RTL.rob.comptr')
        row=dict(t=t,pc=pc,com=c,rp=g(S,'RTL.rrf_fl.rrfptr'),free=g(S,'RTL.rrf_fl.freenum'),hf=(g(S,'RTL.rob.finish')>>c)&1,
                 kb=g(S,'RTL.kirin.busy'),mis=int(g(S,'RTL.kirin.busy') and not E['1481']),bt=g(S,'RTL.buf_rrftag_branch'))
        hist.append(row)
        if trace: print(row)
        if stop and stop(S,E,S2,row): return hist,S,E
        S=S2
    return hist,S,None

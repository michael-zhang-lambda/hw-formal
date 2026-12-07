import sys,random,sim,bt
INP=[t[0] for t in bt.L if t[1]=='input']
def enc_i(imm,rs1,f3,rd,op): return ((imm&0xfff)<<20)|(rs1<<15)|(f3<<12)|(rd<<7)|op
def enc_b(im,rs2,rs1,f3):
    im&=0x1fff; return (((im>>12)&1)<<31)|(((im>>5)&63)<<25)|(rs2<<20)|(rs1<<15)|(f3<<12)|(((im>>1)&15)<<8)|(((im>>11)&1)<<7)|0x63
def enc_j(im,rd):
    im&=0x1fffff; return (((im>>20)&1)<<31)|(((im>>1)&0x3ff)<<21)|(((im>>11)&1)<<20)|(((im>>12)&0xff)<<12)|(rd<<7)|0x6f
NOP=enc_i(0,0,0,0,0x13)
PROG={}
def word(a): return PROG.get(a&0xffffffff, NOP)
def line(pc): b=pc&~15; return sum(word(b+4*i)<<(32*i) for i in range(4))
def base_inputs(S,t,r):
    I={j:0 for j in INP}
    I['105']=int(t==0); I['104']=0
    I['44']=line(S['1916'])
    return I
if __name__=='__main__':
    PROG.update({0:enc_i(7,0,0,5,0x13), 4:enc_i(9,0,0,6,0x13)})
    r=random.Random(0); S=sim.init_state(r)
    for t in range(25):
        I=base_inputs(S,t,r)
        E,S2=sim.step(S,I)
        print(t,'pc',hex(S['1916']),'comptr',S['1168'],'rrfptr',S['1486'],'free',S['1490'],'x5',S['115'] if False else '', 'cons',sim.cons_ok(E))
        S=S2

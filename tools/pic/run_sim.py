"""random unconstrained simulation; dump literal truth bitmasks. usage: run_sim.py SEEDS STEPS"""
import sys,random,pickle,time,sim,bt
INP=[t[0] for t in bt.L if t[1]=='input']
lits=[l.strip() for l in open('lits.txt')]
import re
def parse(l):
    m=re.fullmatch(r'\(= S\((\d+)\) (?:#b([01])|\(_ bv(\d+) \d+\))\)',l)
    if m: return (m.group(1), int(m.group(2) if m.group(2) is not None else m.group(3)), True)
    m=re.fullmatch(r'\(not \(= S\((\d+)\) \(_ bv(\d+) \d+\)\)\)',l)
    return (m.group(1), int(m.group(2)), False)
P=[parse(l) for l in lits]
masks=[0]*len(P); n=0
def ins(r):
    rd,rs1,rs2=(r.choice([0,1,2,3,5,31,r.getrandbits(5)]) for _ in range(3))
    k=r.random()
    if k<.12: im=r.choice([8,12,16,-8,4])&0x1fff; return (((im>>12)&1)<<31)|(((im>>5)&63)<<25)|(rs2<<20)|(rs1<<15)|(7<<12)|(((im>>1)&15)<<8)|(((im>>11)&1)<<7)|0x63
    k=r.random()
    if k<.25: return (r.getrandbits(12)<<20)|(rs1<<15)|(r.choice([0,4,6,7,1,5])<<12)|(rd<<7)|0x13   # OP-IMM
    if k<.45: f3=r.choice([0,4,6,7]); return ((0x20 if r.random()<.2 and f3==0 else 0)<<25)|(rs2<<20)|(rs1<<15)|(f3<<12)|(rd<<7)|0x33
    if k<.55: return (r.getrandbits(12)<<20)|(rs1<<15)|(r.choice([2,2,0,1,4,5])<<12)|(rd<<7)|0x03   # loads
    if k<.65: im=r.getrandbits(12); return ((im>>5)<<25)|(rs2<<20)|(rs1<<15)|(r.choice([2,2,0,1])<<12)|((im&31)<<7)|0x23
    if k<.85: im=r.choice([8,12,16,-8,0x7fe,4]) & 0x1fff; return (((im>>12)&1)<<31)|(((im>>5)&63)<<25)|(rs2<<20)|(rs1<<15)|(r.choice([7,7,0,1,4,5,6])<<12)|(((im>>1)&15)<<8)|(((im>>11)&1)<<7)|0x63
    if k<.9: return (r.getrandbits(20)<<12)|(rd<<7)|r.choice([0x37,0x17])
    if k<.95: return (r.choice([0x004,0x008,0x010,0xff8])<<20)|(rd<<7)|0x6f
    return r.getrandbits(32)
nseeds,steps=int(sys.argv[1]),int(sys.argv[2])
t0=time.time(); nbad=0
for seed in range(nseeds):
    r=random.Random(seed)
    S=sim.init_state(r)
    for t in range(steps):
        for k,(j,v,pos) in enumerate(P):
            if (S[j]==v)==pos: masks[k]|=1<<n
        n+=1
        I={j:r.getrandbits(bt.W(j)) for j in INP}
        I['130']=1 if t==0 or (S['8572'] and S['8576'] and r.random()<0.05) or r.random()<0.002 else 0
        I['82']=ins(r)|(ins(r)<<32)
        I['57']=((1<<22)|(S['1296']>>12)) if r.random()<0.85 else r.getrandbits(23)
        I['56']=I['57']; I['55']=ins(r)|(ins(r)<<32); I['54']=I['55']
        I['51']=((1<<22)|(S['1192']>>12)) if r.random()<0.85 else r.getrandbits(23); I['52']=I['51']; I['70']=r.getrandbits(64) if r.random()<.5 else r.choice([0,1,0xffffffff,0x80000000])
        for x in ('85','73','80','68'): I[x]=0 if r.random()<0.97 else r.getrandbits(2)
        for x in ('83','71','79','66'): I[x]=0 if r.random()<0.9 else r.getrandbits(4)
        I['60']=int(t<3 or r.random()<0.005); I['61']=int(r.random()<0.7); I['62']=0; I['76']=int(r.random()<0.9)
        I['129']=0
        E0=dict(S); E0.update(I); sim.EV(E0); X=E0['8102']
        bg=(X&0x7f)==0x63 and ((X>>12)&7)==7
        I['58']=X; I['59']=int(bg and r.random()<0.5)
        E,S=sim.step(S,I)
    print('seed',seed,'states',n,f'{time.time()-t0:.0f}s',flush=True)
pickle.dump((n,masks),open('masks.pkl','wb'))

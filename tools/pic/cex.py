"""Directed simulation: program with ADDI x1,x0,5 ; BGEU x0,x1,+16 ; hart reset request after START.
usage: cex.py RESET_DELAY [ORACLE.pkl]  -- prints events; with ORACLE, sets reset-time inputs from it."""
import sys,random,pickle,sim,bt
INP=[t[0] for t in bt.L if t[1]=='input']
NAME={t[0]:t[3] for t in bt.L if t[1]=='input' and len(t)>3}
def enc_i(imm,rs1,f3,rd,op): return ((imm&0xfff)<<20)|(rs1<<15)|(f3<<12)|(rd<<7)|op
def enc_b(im,rs2,rs1,f3):
    im&=0x1fff; return (((im>>12)&1)<<31)|(((im>>5)&63)<<25)|(rs2<<20)|(rs1<<15)|(f3<<12)|(((im>>1)&15)<<8)|(((im>>11)&1)<<7)|0x63
NOP=enc_i(0,0,0,0,0x13)
BG=enc_b(16,1,0,7)            # bgeu x0,x1,+16 : 0 >=u 5 false -> not taken
PROG={0x1000:enc_i(5,0,0,1,0x13), 0x1004:NOP, 0x1008:NOP, 0x100c:BG}
def word(a): return PROG.get(a, NOP)
def mem64(a): a&=~7; return word(a)|(word(a+4)<<32)
delay=int(sys.argv[1]); QUIET=len(sys.argv)>2
def run(oracle):
    r=random.Random(0)
    S=sim.init_state(r)
    for j in list(S):
        if j in oracle.get('init',{}): S[j]=oracle['init'][j]
    def conj(i,out):
        tt=bt.N[i.lstrip('-')]
        if not i.startswith('-') and tt[1]=='and' and bt.W(i)==1: conj(tt[3],out); conj(tt[4],out)
        else: out.append(i)
    CJ=[]; conj('9556',CJ)
    S['1296']&=~3; S['8593']&=~3
    first=None; rec={}; tstart=None; T=400; badt=None; consfail=[]
    for t in range(T):
        I={j:r.getrandbits(bt.W(j)) for j in INP}
        I['59']=0; I['129']=0; I['62']=0; I['40']&=~3; I['33']=0
        for x in ('85','73','80','68','83','71','79','66'): I[x]=0
        I['130']=int(t==0)
        if t==0: I.update(oracle.get('rst',{}))
        I['60']=int(t<3 or (tstart is not None and t==tstart+delay)); I['76']=1; I['61']=1
        for x in ('77','86','84','63','74','72','64','75','69','78','87'): I[x]=1   # always ready/valid/last
        I['82']=mem64(S['1296']); I['57']=(1<<22)|(S['1296']>>12); I['56']=I['57']; I['55']=mem64(S['1296']); I['54']=I['55']
        I['51']=(1<<22)|(S['1192']>>12); I['52']=I['51']
        E0=dict(S); E0.update(I); sim.EV(E0); X=E0['8102']
        I['58']=X
        if tstart is None and not S['8669'] and not S['8572'] and t>3:
            I2=dict(I); I2['59']=1
            _,S2t=sim.step(S,I2)
            J=dict(I); J['60']=0; J['82']=mem64(S2t['1296']); J['57']=(1<<22)|(S2t['1296']>>12); J['56']=J['57']; J['55']=J['82']; J['54']=J['55']
            E2=dict(S2t); E2.update(J); sim.EV(E2)
            if E2['8102']==BG and E2['1256']: I['59']=1
        E,S2=sim.step(S,I)
        if not sim.cons_ok(E):
            consfail.append(t)
            if first is None: first=(t,[c for c in CJ if not sim.val(E,c)],E)
        if S['8669'] and tstart is None: tstart=t
        ev=[n for n,j in (('START','8669'),('m1','9113'),('m2','8962'),('m3','8860'),('d0','8566'),('END','8576')) if S[j]]
        if tstart is not None and t<=tstart+delay+150 and (t%5==0 or ev and ev!=['m1']):
            if not QUIET: print(t,'st',S['1158'],'f',S['1256'],S['1251'],S['1163'],'pc',hex(S['1296']),'x1',hex(S['132']),'ev',ev,'ILApc',hex(S['8593']),'a1',hex(S['8828']),'bad',sim.bad(E))
        if sim.bad(E) and badt is None: badt=t; break
        S=S2
    
    return first,badt,tstart,consfail

def comb(c):
    out=[]; st=[c.lstrip('-')]; seen=set()
    while st:
        j=st.pop()
        if j in seen: continue
        seen.add(j); t_=bt.N[j]
        if t_[1] in bt.LEAF: continue
        out.append(j)
        args=t_[3:4] if t_[1] in('slice','uext','sext') else t_[3:]
        st+= [a.lstrip('-') for a in args if a.lstrip('-') in bt.N]
    return out
FROZ={}
for j,nx in bt.NXT.items():
    t_=bt.N[nx]
    if t_[1]=='ite' and t_[3]=='130' and bt.N[t_[4].lstrip('-')][1]=='input': FROZ[j]=t_[4]
INITIN={j:i for j,i in bt.INIT.items() if bt.N[i.lstrip('-')][1]=='input'}
oracle={'rst':{},'init':{}}
for it in range(400):
    first,badt,tstart,cf=run(oracle)
    if first is None: print('ALL CONSTRAINTS OK; bad at',badt,'tstart',tstart); break
    t,cs,E=first
    fixed=False
    for c in cs:
        for n in sorted(comb(c),key=int):
            tn=bt.N[n]
            if tn[1]!='eq' or sim.val(E,n): continue
            for a,b in ((tn[3],tn[4]),(tn[4],tn[3])):
                a0=a.lstrip('-')
                if bt.N[a0][1]=='state' and not a.startswith('-') and (a0 in FROZ or a0 in INITIN) :
                    v=sim.val(E,b)
                    if a0 in FROZ: oracle['rst'][FROZ[a0]]=v
                    if a0 in INITIN: oracle['init'][a0]=v
                    oracle['init'][a0]=v
                    print('it',it,'t',t,'fix',a0,bt.N[a0][3:] ,'=',hex(v)); fixed=True; break
            if fixed: break
        if fixed: break
    if not fixed: print('cannot fix',t,cs,[bt.pp(c,3)[:300] for c in cs]); break
pickle.dump(oracle,open('oracle.pkl','wb'))
QUIET=False
run(oracle)

"""Directed run for ILA_Ridecore_JAL_problem: wrong-path JAL squashed by a mispredicted BEQ; its ROB/rrf tag
is reused by a correct-path ADDI. Reset-time inputs (recorders, ILA randinit) solved by replay."""
import sys,random,pickle,sim,bt
from drv import *
JALPC=0x10
PROG.update({0x8:enc_b(0x40,0,0,0), 0xc:NOP, JALPC:enc_j(0x100,1),
             0x48:enc_i(7,0,0,5,0x13), 0x4c:enc_i(9,0,0,6,0x13), 0x50:enc_i(11,0,0,7,0x13), 0x54:enc_i(13,0,0,8,0x13)})
WATCH=[('START','2808'),('STD','2727'),('IF','3606'),('ID','3617'),('DISP','3639'),('tag','3641'),('COM','2724'),('END','2731'),('slot2','3532')]
def run(oracle,T=80,quiet=True):
    r=random.Random(0); S=sim.init_state(r)
    S['2808']=0
    for j,v in oracle['init'].items(): S[j]=v
    CJ=[]
    def conj(i):
        tt=bt.N[i.lstrip('-')]
        if not i.startswith('-') and tt[1]=='and' and bt.W(i)==1: conj(tt[3]); conj(tt[4])
        elif not i.startswith('-') and tt[1]=='or' and bt.W(i)==1 and bt.pp(tt[4],2)=="!1'1": conj(tt[3])
        else: CJ.append(i)
    conj(bt.N['5373'][2])
    first=None; badt=None; issued=False
    for t in range(T):
        I=base_inputs(S,t,r)
        if t==0: I.update(oracle['rst'])
        if t==1: I['44']=0
        # ISSUE one cycle before the JAL is fetched (START is the next cycle)
        if not issued and not S['2808'] and not S['2727'] and t>=1:
            _,S2t=sim.step(S,dict(I,**{'41':1}))
            if S2t['1916']&~7==JALPC&~7: I['41']=1; issued=True
        E0=dict(S); E0.update(I); sim.EV(E0)
        pc=S['1916']; ln=I['44']
        if S['2808']:   # START: ILA instruction = selected slot
            sl=S['3532']; k=((pc>>2)&3)+sl
            I['40']=(ln>>(32*(k&3)))&0xffffffff
        E,S2=sim.step(S,I)
        ok=sim.cons_ok(E)
        if not ok and first is None: first=(t,[c for c in CJ if not sim.val(E,c)],E)
        if not quiet:
            ev=[f"{n}={S[j]}" for n,j in WATCH if S[j]]
            print(t,'pc',hex(pc),'comptr',S['1168'],'rrfptr',S['1486'],'kirin',S['1374'],' '.join(ev),'ok' if ok else 'CONSFAIL','BAD' if sim.bad(E) else '')
        if sim.bad(E) and badt is None: badt=t; break
        S=S2
    return first,badt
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
    if t_[1]=='ite' and t_[3]=='105' and bt.N[t_[4].lstrip('-')][1]=='input': FROZ[j]=t_[4]
if __name__=='__main__':
    oracle={'rst':{},'init':{}}
    for it in range(300):
        first,badt=run(oracle)
        if first is None: print('ALL CONSTRAINTS OK; bad at',badt); break
        t,cs,E=first; fixed=False
        for c in cs:
            for n in sorted(comb(c),key=int):
                tn=bt.N[n]
                if tn[1]!='eq' or sim.val(E,n): continue
                for a,b in ((tn[3],tn[4]),(tn[4],tn[3])):
                    a0=a.lstrip('-')
                    if bt.N[a0][1]=='state' and not a.startswith('-') and (a0 in FROZ or t==0):
                        v=sim.val(E,b)
                        if t==0: oracle['init'][a0]=v
                        else: oracle['rst'][FROZ[a0]]=v
                        print('it',it,'t',t,'fix',a0,'=',hex(v)); fixed=True; break
                if fixed: break
            if fixed: break
        if not fixed: print('cannot fix at',t,[bt.pp(c,4)[:400] for c in cs]); break
    pickle.dump(oracle,open('oracle.pkl','wb'))
    run(oracle,quiet=False)

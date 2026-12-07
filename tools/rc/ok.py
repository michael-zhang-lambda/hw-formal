"""Directed run: correctly-predicted JAL (BTB hit with the right target); shows how it moves."""
import sys,random,sim,bt,cex
from drv import *
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
def st(n): return NM[n]
JALPC=0x10; TGT=JALPC+0x100
PROG.clear(); PROG.update({0x8:enc_i(3,0,0,5,0x13), 0xc:NOP, JALPC:enc_j(0x100,1), 0x14:NOP, TGT:enc_i(7,0,0,6,0x13)})
cex.PROG=PROG
def run(oracle,T=30,quiet=False,mis_ok=False):
    r=random.Random(0); S=sim.init_state(r); S['2808']=0
    for j,v in oracle['init'].items(): S[j]=v
    issued=False; out=None; first=None; badt=None
    CJ=[]
    def conj(i):
        tt=bt.N[i.lstrip('-')]
        if not i.startswith('-') and tt[1]=='and' and bt.W(i)==1: conj(tt[3]); conj(tt[4])
        elif not i.startswith('-') and tt[1]=='or' and bt.W(i)==1 and bt.pp(tt[4],2)=="!1'1": conj(tt[3])
        else: CJ.append(i)
    conj(bt.N['5373'][2])
    for t in range(T):
        I=base_inputs(S,t,r)
        if t==0: I.update(oracle['rst'])
        if t==1: I['44']=0
        if S['1916']&~7==JALPC&~7: I['37']=1; I['35']=TGT; I['39']=3
        if not issued and not S['2808'] and not S['2727'] and t>=1:
            _,S2t=sim.step(S,dict(I,**{'41':1}))
            if S2t['1916']&~7==JALPC&~7: I['41']=1; issued=True
        if S['2808']:
            sl=S['3532']; k=((S['1916']>>2)&3)+sl; I['40']=(I['44']>>(32*(k&3)))&0xffffffff
        E,S2=sim.step(S,I)
        T_=S['3641']
        if not quiet:
            fl=' '.join(f"{n}" for n,j in cex.WATCH if S[j] and n not in('tag',))
            print(t,'pc',hex(S['1916']),'kirin',S['1374'],'mis',int(S['1374'] and not E['1481']),'bv',bin(S['2617']),'bufTag',S['6358'],'T',T_,
                  'fin',(S['1575']>>T_)&1,'val',(S['6271']>>T_)&1,'rrf',hex(S[st(f'RTL.rregfile.datarr[{T_}]')]),'ipc',hex(S[st(f'RTL.rob.inst_pc[{T_}]')]),
                  'jmp',hex(S[st(f'RTL.rob.jmpaddr[{T_}]')]),'dst',S[st(f'RTL.rob.dst[{T_}]')],'dv',(S['1582']>>T_)&1,'cm',S['1168'],fl,'CONS' if sim.cons_ok(E) else 'CONSFAIL','BAD' if sim.bad(E) else '')
        if not sim.cons_ok(E) and first is None: first=(t,[c for c in CJ if not sim.val(E,c)],E)
        if sim.bad(E) and badt is None: badt=t
        S=S2
    return first,badt
if __name__=='__main__':
    oracle={'rst':{},'init':{}}
    for it in range(300):
        first,badt=run(oracle,quiet=True)
        if first is None: print('ALL CONSTRAINTS OK; bad at',badt); break
        t,cs,E=first; fixed=False
        for c in cs:
            for n in sorted(cex.comb(c),key=int):
                tn=bt.N[n]
                if tn[1]!='eq' or sim.val(E,n): continue
                for a,b in ((tn[3],tn[4]),(tn[4],tn[3])):
                    a0=a.lstrip('-')
                    if bt.N[a0][1]=='state' and not a.startswith('-') and (a0 in cex.FROZ or t==0):
                        v=sim.val(E,b)
                        if t==0: oracle['init'][a0]=v
                        else: oracle['rst'][cex.FROZ[a0]]=v
                        print('it',it,'t',t,'fix',a0,'=',hex(v)); fixed=True; break
                if fixed: break
            if fixed: break
        if not fixed: print('cannot fix at',t,[bt.pp(c,4)[:300] for c in cs]); break
    run(oracle,T=16)

"""Counterexample attempt: lost-tag waiter W corrupts the tracked JAL after the freenum recovery bug."""
import sys,random,pickle,sim,bt,cex
from p2 import *
from drv import enc_j
def findk(p,wpos):
    for k in range(0,64):
        P,b2=build(p=p,wpos=wpos,k=k)
        import h as H; hh,S,E=H.run(P,160,stop=hit)
        if E is not None: return k,b2
def mkprog(nnew=8,newop=None,tgtoff=0x100,p=11,wpos=1):
    k,b2=findk(p,wpos)
    off2=0x200 + ((-(b2+0x200))%8)
    P,b2=build(p=p,wpos=wpos,k=k,off2=off2)
    base=b2+off2
    print('k',k,'beq2',hex(b2),'base',hex(base))
    a=base
    for i in range(nnew): P[a]=(newop(i) if newop else ADDI(7,0,i+1)); a+=4
    jal=a; P[a]=enc_j(tgtoff,1); a+=4
    for i in range(8): P[a]=ADDI(8,0,i); a+=4
    for i in range(16): P[jal+tgtoff+4*i]=ADDI(12,0,i)
    return P,jal,jal+tgtoff
CJ=[]
def conj(i):
    tt=bt.N[i.lstrip('-')]
    if not i.startswith('-') and tt[1]=='and' and bt.W(i)==1: conj(tt[3]); conj(tt[4])
    elif not i.startswith('-') and tt[1]=='or' and bt.W(i)==1 and bt.pp(tt[4],2)=="!1'1": conj(tt[3])
    else: CJ.append(i)
conj(bt.N['5373'][2])
def run(P,JALPC,TGT,oracle,T=120,quiet=True):
    r=random.Random(0); S=sim.init_state(r); S['2808']=0
    for j,v in oracle['init'].items(): S[j]=v
    issued=False; first=None; badt=None
    for t in range(T):
        I={j:0 for j in rsim.INP}
        I['105']=int(t==0)
        if t==0: I.update(oracle['rst'])
        pc=S['1916'] if t>0 else 0
        b=pc&~15&0xffffffff
        I['44']=sum(P.get(b+4*i,NOP)<<(32*i) for i in range(4))
        if t<=1: I['44']=0
        if pc&~7==JALPC&~7 and issued: I['37']=1; I['35']=TGT; I['39']=3
        if not issued and not S['2808'] and not S['2727'] and t>=1:
            _,S2t=sim.step(S,dict(I,**{'41':1}))
            if S2t['1916']&~7==JALPC&~7: I['41']=1; issued=True
        if S['2808']:
            sl=S['3532']; kk=((S['1916']>>2)&3)+sl; I['40']=(I['44']>>(32*(kk&3)))&0xffffffff
            if pc&~7==JALPC&~7: I['37']=1; I['35']=TGT; I['39']=3
        E,S2=sim.step(S,I)
        ok=sim.cons_ok(E)
        if not quiet and t>=40:
            T_=S['3641']
            print(t,'pc',hex(pc),'com',S['1168'],'rp',S['1486'],'free',S['1490'],'T',T_,'fin',(S['1575']>>T_)&1,
                  'rrf',hex(S[NM[f'RTL.rregfile.datarr[{T_}]']]),'ipc',hex(S[NM[f'RTL.rob.inst_pc[{T_}]']]),
                  ' '.join(n for n,j in cex.WATCH if S[j] and n!='tag'),'a1',hex(S[NM['RTL.aregfile.regfile.mem[1]']]),'live',live(S),'ok' if ok else 'CONSFAIL','BAD' if sim.bad(E) else '')
        if not ok and first is None: first=(t,[c for c in CJ if not sim.val(E,c)],E)
        if sim.bad(E) and badt is None: badt=t
        S=S2
    return first,badt
def solve(P,JALPC,TGT,T=120):
    oracle={'rst':{},'init':{}}
    for it in range(400):
        first,badt=run(P,JALPC,TGT,oracle,T)
        if first is None: return oracle,badt
        t,cs,E=first; fixed=False
        for c in cs:
            for n in sorted(cex.comb(c),key=int):
                tn=bt.N[n]
                if tn[1]!='eq' or sim.val(E,n): continue
                for a,b in ((tn[3],tn[4]),(tn[4],tn[3])):
                    a0=a.lstrip('-')
                    if bt.N[a0][1]=='state' and not a.startswith('-') and (a0 in cex.FROZ or (t==0 and a0 not in bt.INIT)):
                        v=sim.val(E,b)
                        if t==0: oracle['init'][a0]=v
                        else: oracle['rst'][cex.FROZ[a0]]=v
                        fixed=True; break
                if fixed: break
            if fixed: break
        if not fixed:
            print('cannot fix at',t,[bt.pp(c,3)[:300] for c in cs]); return oracle,None
    return oracle,None
if __name__=='__main__':
    P,JALPC,TGT=mkprog()
    print('jal at',hex(JALPC))
    oracle,badt=solve(P,JALPC,TGT)
    print('bad at',badt)
    pickle.dump((oracle,),open('oracle_w.pkl','wb'))
    run(P,JALPC,TGT,oracle,T=75,quiet=False)

"""BLTU counterexample: lost-tag waiter W (after the full-window recovery bug) broadcasts on the tag of
P, the slow producer of the BLTU's rs1, so the BLTU resolves on W's value."""
import sys,random,pickle,sim,bt,cex
from p2 import *
from drv import enc_b
BLTU=lambda a,b,off: enc_b(off,b,a,6)
SLOT='2980'   # __auxvar18__recorder: tracked instruction in slot 2
def findk(p,wpos):
    import h as H
    for k in range(0,64):
        P,b2=build(p=p,wpos=wpos,k=k)
        hh,S,E=H.run(P,160,stop=hit)
        if E is not None: return k,b2
def default_new(i):
    return [ADDI(12,0,100)]+[ADD(13,13,13)]*5+[ADDI(9,0,5),MUL(10,9,9),MUL(11,10,10)]
def mkprog(new=None,tgtoff=0x100,p=11,wpos=1,align=4,verbose=True):
    new=new or default_new(0)
    k,b2=findk(p,wpos)
    off2=0x200+((align-(b2+0x200))%8)
    P,b2=build(p=p,wpos=wpos,k=k,off2=off2)
    base=b2+off2; a=base
    for w in new: P[a]=w; a+=4
    br=a; P[a]=BLTU(11,12,tgtoff); a+=4
    for i in range(16): P[a]=ADDI(8,0,i+1); a+=4
    for i in range(16): P[br+tgtoff+4*i]=ADDI(14,0,i+1)
    if verbose: print('k',k,'beq2',hex(b2),'base',hex(base),'bltu',hex(br),file=sys.stderr)
    return P,br,br+tgtoff
CJ=[]
def conj(i):
    tt=bt.N[i.lstrip('-')]
    if not i.startswith('-') and tt[1]=='and' and bt.W(i)==1: conj(tt[3]); conj(tt[4])
    elif not i.startswith('-') and tt[1]=='or' and bt.W(i)==1 and bt.pp(tt[4],2)=="!1'1": conj(tt[3])
    else: CJ.append(i)
conj(bt.N[[t for t in bt.L if t[1]=='constraint'][0][2]][0] if False else [t for t in bt.L if t[1]=='constraint'][0][2])
def inputs(P,BR,TGT,S,t,oracle,st):
    I={j:0 for j in rsim.INP}
    I['105']=int(t==0)
    if t==0: I.update(oracle['rst'])
    pc=S['1916'] if t>0 else 0
    b=pc&~15&0xffffffff
    I['44']=sum(P.get(b+4*i,NOP)<<(32*i) for i in range(4))
    if t<=1: I['44']=0
    if pc&~7==BR&~7 and st['issued']: I['37']=1; I['35']=TGT; I['39']=3
    if not st['issued'] and not S['2808'] and not S['2727'] and t>=1:
        _,S2t=sim.step(S,dict(I,**{'41':1}))
        if S2t['1916']&~7==BR&~7: I['41']=1; st['issued']=True
    if S['2808']:
        sl=S[SLOT]; kk=((S['1916']>>2)&3)+sl; I['40']=(I['44']>>(32*(kk&3)))&0xffffffff
    return I
def run(P,BR,TGT,oracle,T=120,quiet=True,frames=None):
    r=random.Random(0); S=sim.init_state(r); S['2808']=0
    for j,v in oracle['init'].items(): S[j]=v
    st={'issued':False}; first=None; badt=None
    for t in range(T):
        I=inputs(P,BR,TGT,S,t,oracle,st)
        if frames is not None: frames.append(I)
        E,S2=sim.step(S,I)
        ok=sim.cons_ok(E)
        if not quiet and t>=45:
            T_=S['3092']
            print(t,'pc',hex(S['1916']),'com',S['1168'],'rp',S['1486'],'free',S['1490'],'robptr',T_,'fin',(S['1575']>>T_)&1,
                  'IF',S['3057'],'ID',S['3068'],'ROB',S['3090'],'EXIT',S['2724'],'ST',S['2808'],S['2727'],'END',S['2731'],
                  'x11',hex(S[NM['RTL.aregfile.regfile.mem[11]']]),'r21',hex(S[NM['RTL.rregfile.datarr[21]']]),
                  'kb',S['1374'],'live',live(S),'ok' if ok else 'CONSFAIL','BAD' if sim.bad(E) else '')
        if not ok and first is None: first=(t,[c for c in CJ if not sim.val(E,c)],E)
        if sim.bad(E) and badt is None: badt=t
        if badt is not None and first is None and frames is not None: return first,badt
        S=S2
    return first,badt
def solve(P,BR,TGT,T=120):
    oracle={'rst':{},'init':{}}
    for j in ('2980','2982','2985','2989'):
        oracle['init'][j]=0
        if j in cex.FROZ: oracle['rst'][cex.FROZ[j]]=0
    for it in range(400):
        first,badt=run(P,BR,TGT,oracle,T)
        if first is None or (badt is not None and badt<first[0]): return oracle,badt,first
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
            print('cannot fix at',t,[bt.pp(c,3)[:300] for c in cs]); return oracle,None,first
    return oracle,None,first
if __name__=='__main__':
    P,BR,TGT=mkprog()
    oracle,badt,first=solve(P,BR,TGT)
    print('bad at',badt,'first cons fail',first and first[0])
    pickle.dump((oracle,),open('oracle_b.pkl','wb'))
    run(P,BR,TGT,oracle,T=(badt or 80)+1,quiet=False)

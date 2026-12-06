import sim,random,sys,gen_in
from bt import NXT,W
from gen3 import G
def V(E,q): return sim.val(E,NXT[q])
def regs(rl): return 0 if rl<=4 else (12 if rl==15 else rl-4)
def decode(i16):
    if i16&3!=2 or (i16>>13)!=5: return None
    f=(i16>>10)&7; rl=(i16>>4)&15; legal=rl>3
    if f==6 and ((i16>>8)&3)==0 and legal: return 'PUSH'
    if f==6 and ((i16>>8)&3)==2 and legal: return 'POP'
    if f==7 and ((i16>>8)&3)==0 and legal: return 'POPRETZ'
    if f==7 and ((i16>>8)&3)==2 and legal: return 'POPRET'
    if f==3 and ((i16>>5)&3) in(1,3): return 'MV'
    if f==0: return 'TBL'
    return None
def facts(E):
    SQ=V(E,'108866'); C=V(E,'401536'); VQ=V(E,'107504'); R=V(E,'107492'); RQ=V(E,'107480'); AQ=V(E,'15957')
    ptr=V(E,'107535')|V(E,'107541')|V(E,'107548')
    out={}
    out['idle_cnt0']= SQ!=0 or C==0
    out['state_range']= SQ<=7
    if SQ!=0 and SQ<=7:
        out['stored']= R<3 and (VQ>>R)&1==1
        w=(RQ>>(35*R))&((1<<35)-1) if R<3 else 0
        rd=w>>3; i16=(rd>>16) if AQ&2 else rd&0xffff
        d=decode(i16) if not ptr else None; rg=regs((i16>>4)&15)
        out['noptr']= not ptr
        exp={1:('PUSH',),2:('POP','POPRET','POPRETZ'),3:('MV',),4:('PUSH','POP','POPRET','POPRETZ'),5:('PUSH','POP','POPRET','POPRETZ'),6:('POPRETZ',),7:('POPRET','POPRETZ')}[SQ]
        out['decode']= d in exp
        if d in exp:
            if SQ in(1,2): ok= 1<=C<=rg-1
            elif SQ==3: ok= C==1
            elif SQ==4: ok= C==rg
            elif SQ==5: ok= C==rg+1
            elif SQ==6: ok= C==rg+2
            else: ok= C==rg+(2 if d=='POPRET' else 3)
            out['cnt']=ok
    return out
if __name__=='__main__':
    from collections import Counter
    fails=Counter(); tot=0
    for seed in range(int(sys.argv[1]),int(sys.argv[2])):
        r=random.Random(seed); g=G(r)
        for k in range(32):
            g.bias[str(16724+2*k)]=(lambda k: lambda rr,p: (g.word>>k)&1 if rr.random()<0.95 else None)(k)
        S=sim.init_state(r)
        for t in range(int(sys.argv[3])):
            res=g.next_inputs(S)
            if res is None: break
            I,E,S2=res
            if I['21']==1 and S['18']==0:
                tot+=1
                for k,v in facts(E).items():
                    if not v:
                        if fails[k]<3: print('seed',seed,'t',t,'FAIL',k,'SQ',V(E,'108866'),'C',V(E,'401536'))
                        fails[k]+=1
            S=S2
    print(tot,dict(fails))

from h import *
import sim
FB={'B':BNE(0,0,8),'M':MUL(7,6,6),'S':SW(6,0,0x100)}
def build(nA=16,fill='BMMS',nW=1,wpos=0,p=30,k=31,org=8,off2=0x200):
    P={}; a=org
    P[a]=ADDI(5,0,1); a+=4; P[a]=ADDI(6,0,3); a+=4
    for i in range(nA): P[a]=ADD(5,5,6); a+=4
    i=0; seq=[]
    for j in range(120):
        if j==wpos:
            for w in range(nW): seq.append(ADD(9+w,5,6))
        if j==p: seq.append(BEQ(0,0,0x400))
        seq.append(FB[fill[j%len(fill)]])
    for w in seq: P[a]=w; a+=4
    br=[x for x,w in P.items() if w==BEQ(0,0,0x400)][0]; tgt=br+0x400
    P[tgt+4*k]=BEQ(0,0,off2)
    return P,tgt+4*k
def hit(S,E,S2,row): return row['mis'] and (row['bt']+1)%64==row['com']
def live(S):
    out=[]
    for rs,n in (('alu1',8),('alu2',8),('ldst',4),('mul',2),('branch',4)):
        bv=g(S,f'RTL.reserv_{rs}.busyvec')
        for e in range(n):
            if bv>>e&1: out.append((rs,e,g(S,f'RTL.reserv_{rs}.ent{e}.rrftag')))
    for u,tg in (('byakko','RTL.buf_rrftag_alu1'),('suzaku','RTL.buf_rrftag_alu2'),('genbu','RTL.buf_rrftag_mul'),('seiryu','RTL.buf_rrftag_ldst'),('kirin','RTL.buf_rrftag_branch')):
        if g(S,f'RTL.{u}.busy'): out.append((u,g(S,tg)))
    return out
if __name__=='__main__':
    for wpos in range(0,12):
      for k in range(20,48):
        P,b2=build(wpos=wpos,k=k)
        h,S,E=run(P,140,stop=hit)
        if E is not None:
            Z={t[0]:0 for t in bt.L if t[1]=='input'}
            _,S2=sim.step(S,Z)
            print('wpos',wpos,'k',k,'t',h[-1]['t'],'com',h[-1]['com'],'live after',live(S2)); break

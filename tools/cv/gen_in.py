import sim,random
from bt import W,cone,NXT
OTHER=[j for j in sim.INS if j not in('7','21')]
CIN={}
for c in sim.CONS:
    regs=[j for j in cone([c]) if j in NXT]
    ins=set()
    for g in regs: ins|={j for j in cone([NXT[g]]) if j in OTHER}
    CIN[c]=sorted(ins,key=int)
FREE=[j for j in OTHER if not any(j in v for v in CIN.values())]
def clkrst(S):
    E=dict(S)
    for j in sim.INS: E[j]=0
    E['7']=S['13280']; sim.EV(E); return S['13280'], sim.val(E,'13301')
ZERO={'13796','13797','13879','13880','13943','13944','14113'}
def samp(r,j,prev):
    x=r.random()
    if x<0.4 and prev is not None: return prev
    if x<0.6: return 0
    return r.getrandbits(W(j))
class Gen:
    def __init__(s,r,bias=None): s.r=r; s.prev={}; s.bias=bias or {}; s.hold_phase=0
    def pick(s,j):
        if j in ZERO: return 0
        if j in s.bias:
            v=s.bias[j](s.r,s.prev.get(j))
            if v is not None: return v
        return samp(s.r,j,s.prev.get(j))
    def next_inputs(s,S,tries=200):
        c,rs=clkrst(S)
        I={j:s.pick(j) for j in OTHER}; I['7']=c; I['21']=rs
        if c==s.hold_phase and s.prev:
            I={j:s.prev[j] for j in OTHER}; I['7']=c; I['21']=rs
        for k in range(tries):
            E,S2=sim.step(S,I)
            c2,rs2=clkrst(S2)
            E2=dict(S2); E2.update({j:0 for j in OTHER}); E2['7']=c2; E2['21']=rs2; sim.EV(E2)
            bad=[cc for cc in sim.CONS if not sim.val(E2,cc)]
            if not bad and c!=s.hold_phase:
                I3=dict(I); I3['7']=c2; I3['21']=rs2
                E3,S3=sim.step(S2,I3); c3,rs3=clkrst(S3)
                E4=dict(S3); E4.update({j:0 for j in OTHER}); E4['7']=c3; E4['21']=rs3; sim.EV(E4)
                bad=[cc for cc in sim.CONS if not sim.val(E4,cc)]
            if not bad:
                s.prev={j:I[j] for j in OTHER}; return I,E,S2
            for cc in bad:
                x=s.r.random()
                for j in CIN[cc]:
                    if x<0.4: I[j]=s.prev.get(j,0)
                    elif x<0.6: I[j]=0
                    elif x<0.8: I[j]=s.pick(j)
                    elif s.r.random()<0.3: I[j]=s.pick(j)
        return None

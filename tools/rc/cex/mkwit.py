"""Replay the counterexample run and write a BTOR2 witness (cex.wit)."""
import pickle,random,sim,bt,rsim
from cexw import *
from cexw2 import variants
oracle,name=pickle.load(open('oracle_bad.pkl','rb'))
P,JALPC,TGT=mkprog(newop=variants[name])
STATES=[t[0] for t in bt.L if t[1]=='state']; INPS=[t[0] for t in bt.L if t[1]=='input']
r=random.Random(0); S=sim.init_state(r); S['2808']=0
for j,v in oracle['init'].items(): S[j]=v
S0=dict(S); frames=[]; issued=False; badt=None
for t in range(200):
    I={j:0 for j in rsim.INP}; I['105']=int(t==0)
    if t==0: I.update(oracle['rst'])
    pc=S['1916'] if t>0 else 0; b=pc&~15&0xffffffff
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
    assert sim.cons_ok(E),t
    frames.append(I)
    if sim.bad(E): badt=t; break
    S=S2
print('bad at',badt,'frames',len(frames))
# full-input record for the Lean side, too
pickle.dump({'S0':S0,'frames':frames,'badt':badt},open('cex_run.pkl','wb'))
INIT=bt.INIT
with open('cex.wit','w') as f:
    f.write('sat\nb0\n#0\n')
    for k,j in enumerate(STATES):
        if j not in INIT: f.write(f"{k} {S0[j]:0{bt.W(j)}b}\n")
    for t,I in enumerate(frames):
        f.write(f"@{t}\n")
        for k,j in enumerate(INPS): f.write(f"{k} {I.get(j,0):0{bt.W(j)}b}\n")
    f.write('.\n')

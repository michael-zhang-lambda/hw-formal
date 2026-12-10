import pickle,random,sim,bt
from bltu import *
oracle,=pickle.load(open('oracle_b.pkl','rb'))
P,BR,TGT=mkprog(verbose=False)
STATES=[t[0] for t in bt.L if t[1]=='state']; INPS=[t[0] for t in bt.L if t[1]=='input']
r=random.Random(0); S=sim.init_state(r); S['2808']=0
for j,v in oracle['init'].items(): S[j]=v
S0=dict(S); frames=[]; st={'issued':False}; badt=None
for t in range(200):
    I=inputs(P,BR,TGT,S,t,oracle,st)
    E,S2=sim.step(S,I); assert sim.cons_ok(E),t
    frames.append(I)
    if sim.bad(E): badt=t; break
    S=S2
print('bad at',badt,'frames',len(frames))
pickle.dump({'S0':S0,'frames':frames,'badt':badt},open('cex_run_bv.pkl','wb'))
with open('bv.wit','w') as f:
    f.write('sat\nb0\n#0\n')
    for k,j in enumerate(STATES):
        if j not in bt.INIT: f.write(f"{k} {S0[j]:0{bt.W(j)}b}\n")
    for t,I in enumerate(frames):
        f.write(f"@{t}\n")
        for k,j in enumerate(INPS): f.write(f"{k} {I.get(j,0):0{bt.W(j)}b}\n")
    f.write('.\n')

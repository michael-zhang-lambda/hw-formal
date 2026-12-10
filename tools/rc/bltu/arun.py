"""Replay the bv counterexample on the array model, comparing every state by name each step."""
import pickle,re,asim
from match import *
M,un,SA,SB,AA,AB,NA,NB=match(); M['885']='2298'
A=asim.Model('arr.btor2'); B=asim.Model('bv.btor2')
d=pickle.load(open('cex_run_bv.pkl','rb'))
nameB={}
for j in SB:
    for n in AB[j]: nameB[n]=j
def arrmap(j):
    n=list(AA[j])[0]; size=1<<A.IW(j)
    return [nameB[f"{n}[{k}]"] for k in range(size)]
AM={j:arrmap(j) for j in SA if A.isarr(j)}
def toA(SBv):
    S={}
    for j in SA:
        if j in AM: S[j]=tuple(SBv[x] for x in AM[j])
        else: S[j]=SBv[M[j]]
    return S
# initial state: bv S0 (already has init applied for initialized states)
bn={B.N[j][3]:j for j in B.INPS if len(B.N[j])>3}
inpmap={j:bn.get(A.N[j][3]) if len(A.N[j])>3 else None for j in A.INPS}
assert all(v is None or A.W(k)==B.W(v) for k,v in inpmap.items())
assert all(I.get(j,0)==0 for I in d['frames'] for j in B.INPS if len(B.N[j])<=3)
SBv=dict(d['S0']); SAv=toA(SBv)
# array-model init check: states with init must equal init value (evaluated on SAv)
E=dict(SAv); E.update({j:0 for j in A.INPS}); A.EV(E)
badinit=[j for j,i in A.INIT.items() if A.val(E,i)!=SAv[j]]
print('init mismatches',len(badinit),badinit[:5])
for t,I in enumerate(d['frames']):
    IA={j:(I.get(inpmap[j],0) if inpmap[j] else 0) for j in A.INPS}
    EA,SA2=A.step(SAv,IA); EB,SB2=B.step(SBv,{j:I.get(j,0) for j in B.INPS})
    ok=A.cons_ok(EA); bd=A.bad(EA)
    diff=[j for j,v in toA(SB2).items() if SA2[j]!=v]
    if not ok or diff or bd: print(t,'cons',ok,'bad',bd,'diff',diff[:5])
    SAv,SBv=SA2,SB2
pickle.dump({'S0':toA(dict(d['S0'])),'frames':[{j:(I.get(inpmap[j],0) if inpmap[j] else 0) for j in A.INPS} for I in d['frames']],'badt':d['badt']},open('cex_run_arr.pkl','wb'))

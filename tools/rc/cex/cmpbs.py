import pickle,sim,bt,re
d=pickle.load(open('cex_run.pkl','rb'))
STATES=[t[0] for t in bt.L if t[1]=='state']
# parse btorsim states per frame
fr={}; cur=None
for l in open('bs.out'):
    l=l.strip()
    if l.startswith('#'): cur={}; fr[int(l[1:])]=cur; continue
    if l.startswith('@') or l=='.' or not l or cur is None: 
        if l.startswith('@'): cur=None
        continue
    p=l.split()
    if len(p)>=2 and p[0].isdigit(): cur[int(p[0])]=int(p[1],2)
S=dict(d['S0'])
for t,I in enumerate(d['frames']):
    B=fr.get(t)
    if B is None: print('no btorsim frame',t); break
    diff=[(k,STATES[k],bt.N[STATES[k]][3] if len(bt.N[STATES[k]])>3 else '',S[STATES[k]],B[k]) for k in B if S[STATES[k]]!=B[k]]
    if diff:
        print('first diff at frame',t,len(diff)); 
        for x in diff[:12]: print(x)
        break
    E,S=sim.step(S,I)
else: print('all frames agree')
print('btorsim frames',len(fr))

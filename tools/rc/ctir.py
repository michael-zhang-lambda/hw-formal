"""ctir.py CANDS LOG ROUND 'TARGET' names... : CTI for TARGET against candidates alive before step round ROUND
(replayed from a phou_rc log). Names are RTL/wrapper state names or ids; prints pre -> post."""
import sys,re,pm,bt
cands=[l.strip() for l in open(sys.argv[1]) if l.strip()]
rnd=int(sys.argv[3]); tgt=sys.argv[4]; names=sys.argv[5:]
dropped=set()
for l in open(sys.argv[2]):
    lab,rest=l.rstrip('\n').split(' ',1); r_,c=rest.split('\t',1)
    if lab=='init' or int(r_)<rnd: dropped.add(c)
alive=[c for c in cands if c not in dropped]
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
ids=[NM.get(n,n) for n in names]
asr=["cons_pre","cons_post"]+[pm.inst(c,'pre') for c in alive]+[f"(not {pm.inst(tgt,'post')})"]
vals=[f"s_{pm.sidx(j)}" for j in ids]+[f"n_{pm.sidx(j)}" for j in ids]
res,mdl=pm.solve(asr,vals)
print(res,len(alive),'alive')
if res=='sat':
    d=dict(re.findall(r"\((\S+) (#[bx][0-9a-f]+)\)",mdl))
    def h(v): return hex(int(v[2:],2)) if v.startswith('#b') else '0x'+v[2:]
    for n,j in zip(names,ids): print(f"{n:40s} {h(d[f's_{pm.sidx(j)}']):>22s} -> {h(d[f'n_{pm.sidx(j)}'])}")

"""cti.py INV_FILE 'TARGET' [ids...] : find s with INV(s) & cons(s,i) & !TARGET(next); print ids pre/post.
TARGET='bad' checks bad_pre instead."""
import sys,re,pm
inv=[l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith(';')]
tgt=sys.argv[2]
NM={'8669':'START','8572':'STD','8576':'END','9347':'m1','9210':'m2','9118':'m3','9206':'cm1','1256':'f1','1251':'f2','1163':'f3','1158':'rg_state','1296':'rg_addr','8828':'a1','8593':'ILA.pc','8566':'d0','8568':'d1','1246':'st2','4575':'st3','9035':'rec31','190':'arr31','9271':'cm31','8653':'ILA.x31','8521':'nm_state','8589':'lden','8599':'sten','8816':'a34','8817':'a36','8603':'ILA.x0'}
ids=sys.argv[3:] or list(NM)
pre=["cons_pre"]+[pm.inst(c,'pre') for c in inv]
if tgt=='bad': asr=pre+["bad_pre"]
else: asr=pre+[f"(not {pm.inst(tgt,'post')})"]
vals=[f"s_{pm.sidx(j)}" for j in ids]+[f"n_{pm.sidx(j)}" for j in ids]
res,mdl=pm.solve(asr,vals)
print(res)
if res=='sat':
    d=dict(re.findall(r"\((\S+) (#[bx][0-9a-f]+)\)",mdl))
    for j in ids:
        a,b=d[f"s_{pm.sidx(j)}"],d[f"n_{pm.sidx(j)}"]
        def h(v): return hex(int(v[2:],2)) if v.startswith('#b') else '0x'+v[2:]
        print(f"{NM.get(j,j):10s} {h(a):>30s} -> {h(b)}")

"""cti.py ALIVE IDX_TEXT_SUBSTR  -> CTI for the candidate (in ALIVE) matching substring or index"""
import sys,re,cvm
from hou import load
alive=load(sys.argv[1]); key=sys.argv[2]
if key.isdigit(): tgt=alive[int(key)]
else: tgt=[c for c in alive if key in c][0]
REGS={'SQ':'108866','C':'401536','VQ':'107504','R':'107492','WP':'493956','AQ':'15957','NF':'108097','OC':'16415','IC':'16433','POPQ':'16440','AL':'493787','CO':'493906','MPU':'16514','REG':'16532','TB':'859869','CTRL':'13732','FE':'16094','PFA':'16423','PTBL':'107548'}
RAW={'clk':'13280','s11':'11','s18':'18','en8':'8','s1658':'1658','rc0':'13290','rc1':'13293','rc2':'13295'}
extra=sys.argv[3].split(',') if len(sys.argv)>3 else []
vals=[]
for nm,j in REGS.items(): vals+= [cvm.inst(f"V({j})",'pre'), cvm.inst(f"V({j})",'post')]
for nm,j in RAW.items(): vals+= [cvm.inst(f"S({j})",'pre'), cvm.inst(f"S({j})",'post')]
ins=['i_0','i_1','j_0','j_1']+[f"i_{cvm.lname(x)[1]}" for x in ['16721','16540','4546']]
for e in extra: vals+=[cvm.inst(e,'pre'),cvm.inst(e,'post')]
q=["cons_pre"]+[cvm.inst(c,"pre") for c in alive]+["cons_post", "(not "+cvm.inst(tgt,"post")+")"]
res,mdl=cvm.solve(q, vals+ins)
print(res)
if res=='sat':
    d=dict(re.findall(r'\((\S+) (#b[01]+|true|false)\)',mdl))
    def g(t):
        v=d.get(t)
        if v is None or v in('true','false'): return v
        return int(v[2:],2)
    print('target:',tgt[:200])
    for nm,j in list(REGS.items()):
        print(f"{nm:5} pre={g(cvm.inst(f'V({j})','pre'))}  post={g(cvm.inst(f'V({j})','post'))}")
    for nm,j in RAW.items():
        print(f"{nm:5} pre={g(cvm.inst(f'S({j})','pre'))}  post={g(cvm.inst(f'S({j})','post'))}")
    for e in extra: print(e[:60],'pre',g(cvm.inst(e,'pre')),'post',g(cvm.inst(e,'post')))
    print('inputs clk',g('i_0'),'rst',g('i_1'),'| post clk',g('j_0'),'rst',g('j_1'),'| rvalid',g(ins[4]),'gnt',g(ins[5]),'fe',g(ins[6]))

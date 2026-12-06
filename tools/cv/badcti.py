import sys,re,cvm
from hou import load
alive=load(sys.argv[1])
REGS={'SQ':'108866','C':'401536','VQ':'107504','R':'107492','AQ':'15957','NF':'108097','OC':'16415','IC':'16433','POPQ':'16440','CTRL':'13732','PFA':'16423','PTBL':'107548','RQ':'107480'}
RAW={'clk':'13280','s11':'11','s18':'18','en8':'8','A3222':'3222','A3224':'3224','A3229':'3229','A3231':'3231'}
vals=[cvm.inst(f"V({j})",'pre') for j in REGS.values()]+[cvm.inst(f"S({j})",'pre') for j in RAW.values()]+['i_0','i_1']
res,mdl=cvm.solve(["cons_pre","bad_pre"]+[cvm.inst(c,"pre") for c in alive],vals)
print(res)
d=dict(re.findall(r'\((\S+) (#b[01]+|true|false)\)',mdl))
g=lambda t:int(d[t][2:],2)
for nm,j in REGS.items(): print(nm,hex(g(cvm.inst(f"V({j})",'pre'))))
for nm,j in RAW.items(): print(nm,g(cvm.inst(f"S({j})",'pre')))
print('clk in',g('i_0'),'rst',g('i_1'))

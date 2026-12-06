import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ev import *
import random, json
random.seed(1)
regs=[n for n in byname if n.startswith('instance_A.') and n!='instance_A.ap_CS_fsm']
others=[n for n in byname if not n.startswith('instance_')]
res={}
for r in regs:
    st=[]
    for s in range(FW):
        ch=False
        for trial in range(12):
            env={n:random.getrandbits(W(byname[n])) for n in byname}
            env['instance_A.ap_CS_fsm']=1<<s
            env['ap_start_internal']=1
            if ev(nxt[byname[r]],env,{})!=env[r]: ch=True;break
        if ch: st.append(s)
    res[r]=st
json.dump(res,open('stages.json','w'))
from collections import Counter
print(Counter(len(v) for v in res.values()))
for r,v in res.items():
    if len(v)!=1: print(r,v)

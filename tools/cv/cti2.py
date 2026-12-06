"""Like cti.py but also prints buffer words (rdata of entries from rptr) and the sequencer view."""
import sys,re,cvm
from hou import load
exec(open('cti.py').read().split("q=[\"cons_pre\"]")[0].split("alive=load")[0])
alive=load(sys.argv[1]); key=sys.argv[2]
tgt=alive[int(key)] if key.isdigit() else [c for c in alive if key in c][0]
import gen
REGS={'SQ':'108866','C':'401536','VQ':'107504','R':'107492','WP':'493956','AQ':'15957','NF':'108097','OC':'16415','IC':'16433','POPQ':'16440','AL':'493787','CO':'493906','REG':'16532','TB':'859869','CTRL':'13732','PFA':'16423','PTBL':'107548','PFST':'16119','RQ':'107480','BUSY':'107359'}
vals=[]
for nm,j in REGS.items(): vals+=[cvm.inst(f"V({j})",'pre'),cvm.inst(f"V({j})",'post')]
ins=['i_0','i_1']+[f"i_{cvm.lname(x)[1]}" for x in ['16721','16540']]+[f"i_{cvm.lname(str(16724+2*k))[1]}" for k in range(32)]
q=["cons_pre"]+[cvm.inst(c,"pre") for c in alive]+["cons_post","(not "+cvm.inst(tgt,"post")+")"]
res,mdl=cvm.solve(q,vals+ins); print(res)
d=dict(re.findall(r'\((\S+) (#b[01]+|true|false)\)',mdl))
g=lambda t:int(d[t][2:],2) if d.get(t,'x').startswith('#b') else d.get(t)
print('target',tgt[:300])
for ph in('pre','post'):
    v={nm:g(cvm.inst(f"V({j})",ph)) for nm,j in REGS.items()}
    rq=v.pop('RQ'); R=v['R']
    words=[(rq>>(35*((R+k)%3)+3))&0xffffffff for k in range(3)]
    print(ph,' '.join(f"{k}={x}" for k,x in v.items()))
    print('    words from rptr:',' '.join(f"{w:08x}" for w in words),' AQ[1]=',(v['AQ']>>1)&1)
rd=sum(g(ins[4+k])<<k for k in range(32))
print('inputs rvalid',g(ins[2]),'gnt',g(ins[3]),'rdata %08x'%rd)

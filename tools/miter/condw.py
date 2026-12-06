"""For each single-write register, fold its update at the write state; report
updates of the form ite(c, f, r) (conditional write) and print c."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ev import *
import json
def peel(i,fix):
    """follow ite with constant condition; return node id"""
    while True:
        neg=i.startswith('-'); j=i.lstrip('-'); t=nodes[j]
        if t[1]=='ite' and not neg:
            try: c=ev(t[3],fix,{}); i=t[4] if c else t[5]; continue
            except KeyError: pass
        return i
st=json.load(open('stages.json'))
out={}
for r,ss in st.items():
    if len(ss)!=1: continue
    s=ss[0]; fix={'instance_A.ap_CS_fsm':1<<s}
    i=peel(nxt[byname[r]],fix); t=nodes[i.lstrip('-')]
    if t[1]=='ite':
        e=peel(t[5],fix); e2=peel(t[4],fix)
        if e.lstrip('-')==byname[r]: out[r]=(s,t[3],'then')
        elif e2.lstrip('-')==byname[r]: out[r]=(s,t[3],'else')
json.dump(out,open('condw.json','w'))
for r,(s,c,pol) in out.items():
    tc=nodes[c.lstrip('-')]
    print(r.replace('instance_A.',''),s,pol,c,tc[1],[name.get(x.lstrip('-'),x) for x in tc[3:]])

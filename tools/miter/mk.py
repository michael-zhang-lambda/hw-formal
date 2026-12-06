import json,re
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ev import *
F=[re.match(r'«(.*)» : BitVec (\d+)',l).groups() for l in open('fields.txt')]
S=[t for t in L if t[1]=='state']
assert len(F)==len(S)
for (fn,w),t in zip(F,S): assert int(w)==W(t[0]),(fn,name[t[0]])
b2l={name[t[0]]:fn for (fn,w),t in zip(F,S)}
json.dump(b2l,open('b2l.json','w'))
first=json.load(open('first.json'))
cands=[]
fa=b2l['instance_A.ap_CS_fsm']; fb=b2l['instance_B.ap_CS_fsm']
cands.append(('fsm_eq',fa,fb,FW))
for r,k in sorted(first.items(),key=lambda x:x[1]):
    cands.append(('reg',b2l[r],b2l[r.replace('instance_A.','instance_B.')],k))
json.dump(cands,open('cands.json','w'))
print(len(cands))

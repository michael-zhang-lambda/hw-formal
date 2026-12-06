"""Tabulate both FSMs' successors from every one-hot state (start = 0/1, 'bx input = 0/ones).
Exits non-zero unless both are the linear schedule 0 -(start)-> 1 -> ... -> FW-1 -> 0."""
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ev import *
ok=True
for inst in 'AB':
    for s in range(FW):
        res=set()
        for st in (0,1):
            for u in (0,(1<<FW)-1):
                env={f'instance_{inst}.ap_CS_fsm':1<<s,'ap_start_internal':st}
                for n in UNDEF[inst]: env[n]=u if W(byname[n])==FW else 0
                res.add((st,ev(nxt[byname[f'instance_{inst}.ap_CS_fsm']],env,{})))
        want={(0,1<<(0 if s==0 else (s+1)%FW)),(1,1<<((s+1)%FW))}
        if res!=want:
            ok=False; print(inst,s,[(st,hex(v)) for st,v in sorted(res)])
print('linear schedule' if ok else 'NOT linear'); sys.exit(0 if ok else 1)

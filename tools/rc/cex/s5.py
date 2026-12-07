from p2 import *
import sys
for fill in ('BMMS','BMS','BM'):
 for p in range(10,44):
  for wpos in range(0,24):
    P,b2=build(fill=fill,wpos=wpos,p=p,k=500)
    h,S,E=run(P,100)
    stuck=all(r['hf']==0 for r in h[-15:]) and h[-1]['free']<=2
    if stuck:
        L=[x for x in live(S) if x[0].startswith('alu')]
        if L: print('FOUND',fill,'p',p,'wpos',wpos,'com',h[-1]['com'],'free',h[-1]['free'],'live',live(S),flush=True)

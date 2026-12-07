import sys,pickle
from cexw import *
variants={
 'dmul': lambda i: ADDI(9,0,5) if i==6 else (MUL(10,9,9) if i==7 else ADDI(7,0,i+1)),
 'dlw': lambda i: ADDI(9,0,0x80) if i==6 else (LW(10,9,0) if i==7 else ADDI(7,0,i+1)),
 'mul7': lambda i: MUL(7,0,0) if i==7 else ADDI(7,0,i+1),
 'lw7':  lambda i: LW(7,0,0x80) if i==7 else ADDI(7,0,i+1),
 'mul6': lambda i: MUL(7,0,0) if i==6 else ADDI(7,0,i+1),
 'mul67': lambda i: MUL(7+i-6,0,0) if i in(6,7) else ADDI(7,0,i+1),
}
for name in sys.argv[1:]:
    P,JALPC,TGT=mkprog(newop=variants[name])
    oracle,badt=solve(P,JALPC,TGT)
    print(name,'bad at',badt,flush=True)
    if badt is not None:
        pickle.dump((oracle,name),open('oracle_bad.pkl','wb'))
        run(P,JALPC,TGT,oracle,T=badt+1,quiet=False)
        break

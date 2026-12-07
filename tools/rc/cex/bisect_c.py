import bt,subprocess,sim,pickle,os
BS=os.path.expanduser('~/cornell/research/patronus-benchmarking/model_checkers/pono/deps/install/bin/btorsim')
CJ=[]
def conj(i):
    tt=bt.N[i.lstrip('-')]
    if not i.startswith('-') and tt[1]=='and' and bt.W(i)==1: conj(tt[3]); conj(tt[4])
    elif not i.startswith('-') and tt[1]=='or' and bt.W(i)==1 and bt.pp(tt[4],2)=="!1'1": conj(tt[3])
    else: CJ.append(i)
conj(bt.N['5373'][2])
print('conjuncts',len(CJ))
lines=open('m.btor2').read().split('\n')
base=[l for l in lines if not (len(l.split())>1 and l.split()[1] in('constraint','bad'))]
wit=open('cex.wit').read().split('\n')
# witness with only frame 0
w0=[];
for l in wit:
    if l.startswith('@1'): break
    w0.append(l)
w0=w0+['.']
open('w0.wit','w').write('\n'.join(w0)+'\n')
mx=max(int(l.split()[0]) for l in base if l and l.split()[0].isdigit())
def test(cs):
    # bad = not(and cs)
    L=list(base); n=mx+1; cur=None
    for c in cs:
        neg=c.startswith('-'); j=c.lstrip('-')
        L.append(f"{n} not 36 {j}" if neg else f"{n} and 36 {j} {j}"); x=n; n+=1
        if cur is None: cur=x
        else: L.append(f"{n} and 36 {cur} {x}"); cur=n; n+=1
    L.append(f"{n} not 36 {cur}"); n+=1
    L.append(f"{n} bad {n-1}")
    open('mb.btor2','w').write('\n'.join(L)+'\n')
    r=subprocess.run([BS,'-c','mb.btor2','w0.wit'],capture_output=True,text=True)
    return 'not reached' not in (r.stdout+r.stderr)
cs=CJ
print('all',test(cs))
while len(cs)>1:
    h=cs[:len(cs)//2]
    cs=h if test(h) else cs[len(cs)//2:]
print('culprit',cs, bt.pp(cs[0],6)[:2000])

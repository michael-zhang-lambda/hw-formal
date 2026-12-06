import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from lean2smt import Model
m=Model(sys.argv[1])
names=[n for n,_ in m.states]
def idx(sub):
    r=[k for k,n in enumerate(names) if sub in n]; assert len(r)==1,(sub,r); return r[0]
R=lambda n: f"S({idx(n)})"
ss=R('subSample_RnnU')
def al(c):
    return "(and " + " ".join(f"(=> (= {ss} (_ bv{k} 2)) (= ((_ extract {6+k} 0) {c}) (_ bv0 {7+k})))" for k in range(4)) + ")"
hi=lambda r: f"((_ extract 47 24) {r})"
lo=lambda r: f"((_ extract 23 0) {r})"
v20=R('11984')
stages={
 'R11':(f"(= ((_ extract 1 1) {v20}) #b1)", {'x':(hi(R('11740')),hi(R('11756'))),'y':(hi(R('11732')),hi(R('11748')))}),
 'R12':(f"(= ((_ extract 0 0) {v20}) #b1)", {'x':(lo(R('11740')),lo(R('11756'))),'y':(lo(R('11732')),lo(R('11748')))}),
 'R13':(f"(= {R('11980')} #b1)", {'x':(R('11736'),R('11752')),'y':(R('11728'),R('11744'))}),
 'R14':(f"(= {R('11992')} #b1)", {'x':(R('11716'),R('11724')),'y':(R('11712'),R('11720'))}),
}
Z="(_ bv0 24)"; M="(_ bv524288 24)"
out=[]
for st,(v,dims) in stages.items():
    for d,(ll,ur) in dims.items():
        for c in (ll,ur):
            out.append(al(c))
            out.append(f"(=> {v} (bvsle {Z} {c}))"); out.append(f"(=> {v} (bvsle {c} {M}))")
            out.append(f"(bvsle {Z} {c})"); out.append(f"(bvsle {c} {M})")
        out.append(f"(=> {v} (bvsle {ll} {ur}))")
samp={'x':R('11860'),'y':R('11856')}
v=stages['R14'][0]
for d in 'xy':
    ll,ur=stages['R14'][1][d]; c=samp[d]
    out.append(al(c))
    out.append(f"(=> {v} (bvsle {ll} {c}))"); out.append(f"(=> {v} (bvsle {c} {ur}))")
    out.append(f"(bvsle {Z} {c})"); out.append(f"(bvsle {c} {M})")
out.append(f"(= ((_ extract 1 1) {R('11988')}) {R('11992')})")
print("\n".join(out))

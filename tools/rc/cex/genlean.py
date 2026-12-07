"""Lean data for the Ridecore counterexample: cex_o, inp_k, st_k (k=0..N) from cex_run.pkl.
usage: genlean.py MODEL.lean > data.lean"""
import re,sys,pickle,sim,bt
src=open(sys.argv[1]).read()
def layout(struct):
    body=src.split(f"structure {struct} where\n",1)[1].split("\n\n",1)[0]
    out=[]
    for m in re.finditer(r"«([^»]*)» : (BitVec (\d+)|(\S+))",body):
        out.append((m.group(1),int(m.group(3))) if m.group(3) else layout(m.group(4)))
    return out
def flat(l): return [x for y in l for x in (flat(y) if isinstance(y,list) else [y])]
SL,IL=layout("State"),layout("Input")
STATES=[t[0] for t in bt.L if t[1]=='state']; INPS=[t[0] for t in bt.L if t[1]=='input']
FS,FI=flat(SL),flat(IL)
assert len(FS)==len(STATES) and len(FI)==len(INPS)
for (n,w),j in zip(FS,STATES): assert w==bt.W(j),(n,j)
for (n,w),j in zip(FI,INPS): assert w==bt.W(j),(n,j)
# names agree where BTOR2 has them
mis=[(n,j) for (n,w),j in zip(FS,STATES) if len(bt.N[j])>3 and bt.N[j][3]!=n]
print(f"-- {len(mis)} state-name mismatches", file=sys.stderr)
def lit(lay,vals,it):
    parts=[]
    for x in lay:
        if isinstance(x,list): parts.append(lit(x,vals,it))
        else: j=next(it); parts.append(f"{vals[j]}#{x[1]}")
    return "⟨"+", ".join(parts)+"⟩"
d=pickle.load(open('cex_run.pkl','rb'))
S=dict(d['S0']); frames=d['frames']; N=d['badt']
sts=[]
# st0 = init applied: sim's S0 already has init values for initialized states
for t,I in enumerate(frames):
    sts.append(dict(S)); E,S=sim.step(S,I)
out=[]
out.append(f"def cex_o : State := {lit(SL,d['S0'],iter(STATES))}\n")
for k,I in enumerate(frames):
    out.append(f"def inp{k} : Input := {lit(IL,{j:I.get(j,0) for j in INPS},iter(INPS))}\n")
out.append("def cex_inp : Nat → Input\n"+"".join(f"  | {k} => inp{k}\n" for k in range(N))+f"  | _ => inp{N}\n")
for k,s in enumerate(sts):
    out.append(f"def st{k} : State := {lit(SL,s,iter(STATES))}\n")
print("\n".join(out))

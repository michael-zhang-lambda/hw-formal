"""Lean data for the BLTU (array) counterexample from cex_run_arr.pkl. usage: genlean_a.py MODEL.lean > data.lean"""
import re,sys,pickle,asim
A=asim.Model('arr.btor2')
src=open(sys.argv[1]).read()
def layout(struct):
    body=src.split(f"structure {struct} where\n",1)[1].split("\n\n",1)[0]
    out=[]
    for m in re.finditer(r"«([^»]*)» : (BitVec (\d+)|BVArray (\d+) (\d+)|(\S+))",body):
        if m.group(3): out.append((m.group(1),('bv',int(m.group(3)))))
        elif m.group(4): out.append((m.group(1),('arr',int(m.group(4)),int(m.group(5)))))
        else: out.append(layout(m.group(6)))
    return out
def flat(l): return [x for y in l for x in (flat(y) if isinstance(y,list) else [y])]
SL,IL=layout("State"),layout("Input")
FS,FI=flat(SL),flat(IL)
assert len(FS)==len(A.STATES) and len(FI)==len(A.INPS),(len(FS),len(A.STATES),len(FI),len(A.INPS))
for (n,ty),j in zip(FS,A.STATES):
    exp=('arr',A.IW(j),A.W(j)) if A.isarr(j) else ('bv',A.W(j))
    assert ty==exp,(n,j,ty,exp)
for (n,ty),j in zip(FI,A.INPS): assert ty==('bv',A.W(j)),(n,j)
mis=[(n,j) for (n,ty),j in zip(FS,A.STATES) if len(A.N[j])>3 and A.N[j][3]!=n]
print(f"-- {len(mis)} state-name mismatches {mis[:5]}", file=sys.stderr)
def val(ty,v):
    if ty[0]=='bv': return f"{v}#{ty[1]}"
    if len(set(v))==1: return f"BVArray.const {v[0]}#{ty[2]}"
    return "BVArray.ofList ["+", ".join(f"{x}#{ty[2]}" for x in v)+"]"
def lit(lay,vals,it):
    parts=[]
    for x in lay:
        if isinstance(x,list): parts.append(lit(x,vals,it))
        else: j=next(it); parts.append(val(x[1],vals[j]))
    return "⟨"+", ".join(parts)+"⟩"
d=pickle.load(open('cex_run_arr.pkl','rb')); N=d['badt']; frames=d['frames']
out=[f"def cex_o : State := {lit(SL,d['S0'],iter(A.STATES))}\n"]
for k,I in enumerate(frames): out.append(f"def inp{k} : Input := {lit(IL,I,iter(A.INPS))}\n")
out.append("def cex_inp : Nat → Input\n"+"".join(f"  | {k} => inp{k}\n" for k in range(N))+f"  | _ => inp{N}\n")
print("\n".join(out))

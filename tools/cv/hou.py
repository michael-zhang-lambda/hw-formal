"""Houdini, Inv(s) := cons(s,i) -> AND cands (V = visible values).
usage: hou.py CANDS  -> CANDS.surv"""
import sys,re,time,cvm
def load(f): return [l.strip() for l in open(f) if l.strip() and not l.startswith(';')]
def rounds(cands, pre, phase, label, tag):
    r=0
    while True:
        r+=1; t0=time.time()
        defs="\n".join(f"(define-fun c_{j} () Bool {cvm.inst(c,phase)})" for j,c in enumerate(cands))
        res,mdl=cvm.solve(pre(cands)+["(not (and "+" ".join(f"c_{j}" for j in range(len(cands)))+" true))"],[f"c_{j}" for j in range(len(cands))] or ["true"],defs)
        if res=="unsat": print(f"[{label}] fixpoint after {r} rounds ({time.time()-t0:.1f}s)",flush=True); return cands
        f=set(int(x) for x in re.findall(r"\(c_(\d+) false\)",mdl))
        print(f"[{label} r{r} {time.time()-t0:.1f}s] drop "+" ".join(tag[cands[j]] for j in sorted(f)),flush=True)
        cands=[c for j,c in enumerate(cands) if j not in f]
if __name__=='__main__':
    cf=sys.argv[1]; cands=load(cf); allc=load(sys.argv[2]) if len(sys.argv)>2 else cands
    tag={c:f"#{allc.index(c) if c in allc else '?'}" for c in cands}
    init=[f"(= s_{k} z_{k})" for k in range(len(cvm.W))]
    cands=rounds(cands, lambda cs: init+["cons_pre"], "pre", "init", tag)
    cands=rounds(cands, lambda cs: ["cons_pre"]+[cvm.inst(c,"pre") for c in cs]+["cons_post"], "post", "step", tag)
    res,_=cvm.solve(["cons_pre","bad_pre"]+[cvm.inst(c,"pre") for c in cands])
    print("SAFE" if res=="unsat" else "NOT SUFFICIENT", len(cands))
    open(cf+".surv","w").write("\n".join(cands)+"\n")

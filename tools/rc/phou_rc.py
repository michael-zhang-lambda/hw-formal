"""Houdini with Inv(s) := (exists i. Constraint s i) -> AND cands(s): the step also assumes the post-state constraint.
init: s=z & cons(s,i) -> c(s);  step: cands(s) & cons(s,i) -> c(n).
usage: phou.py CANDS -> CANDS.surv ; prints SAFE / NOT SUFFICIENT"""
import sys,re,time,pm
def load(f): return [l.strip() for l in open(f) if l.strip() and not l.startswith(';')]
def rounds(cands, pre, phase, label):
    r=0
    while True:
        r+=1; t0=time.time()
        defs="\n".join(f"(define-fun c_{j} () Bool {pm.inst(c,phase)})" for j,c in enumerate(cands))
        res,mdl=pm.solve(pre(cands)+["(not (and "+" ".join(f"c_{j}" for j in range(len(cands)))+" true))"],[f"c_{j}" for j in range(len(cands))] or ["true"],defs)
        if res=="unsat": print(f"[{label}] fixpoint after {r} rounds ({time.time()-t0:.1f}s), {len(cands)} left",flush=True); return cands
        f=set(int(x) for x in re.findall(r"\(c_(\d+) false\)",mdl))
        print(f"[{label} r{r} {time.time()-t0:.1f}s] drop {len(f)}: "+" ; ".join(cands[j][:90] for j in sorted(f))[:600],flush=True)
        DL.write(''.join(f'{label} {r}\t{cands[j]}\n' for j in sorted(f))); DL.flush()
        cands=[c for j,c in enumerate(cands) if j not in f]
def houdini(cands):
    init=[f"(= s_{k} z_{k})" for k in range(len(pm.W))]
    cands=rounds(cands, lambda cs: init+["cons_pre"], "pre", "init")
    cands=rounds(cands, lambda cs: ["cons_pre","cons_post"]+[pm.inst(c,"pre") for c in cs], "post", "step")
    return cands
if __name__=='__main__':
    cf=sys.argv[1]; DL=open(cf+'.drops','w'); cands=houdini(load(cf))
    res,_=pm.solve(["cons_pre","bad_pre"]+[pm.inst(c,"pre") for c in cands])
    print("SAFE" if res=="unsat" else "NOT SUFFICIENT", len(cands))
    open(cf+".surv","w").write("\n".join(cands)+"\n")

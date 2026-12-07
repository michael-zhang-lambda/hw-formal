"""ptolean.py INV > proof.lean : Piccolo BGEU invariant (S(id)) -> Lean proof block for insert_proof.py"""
import re,sys,pm
N='ILA_Piccolo_BGEU_problem'
SN=[n for n,_ in pm.m.states]; SW=[w for _,w in pm.m.states]
def fname(j): k=pm.sidx(j); return SN[k],SW[k]
def parse(s):
    toks=re.findall(r"S\(\d+\)|\(|\)|[^\s()]+",s); pos=[0]
    def go():
        t=toks[pos[0]]; pos[0]+=1
        if t!="(": return t
        out=[]
        while toks[pos[0]]!=")": out.append(go())
        pos[0]+=1; return out
    return go()
def term(t):
    if isinstance(t,str):
        if t.startswith("#b"): return f"({int(t[2:],2)}#{len(t)-2} : BitVec {len(t)-2})", len(t)-2
        if t.startswith("#x"): w=4*(len(t)-2); return f"({int(t[2:],16)}#{w} : BitVec {w})", w
        g=re.fullmatch(r"S\((\d+)\)",t)
        if g: n,w=fname(g.group(1)); return f"s.{n}", w
        raise ValueError(t)
    h=t[0]
    if h=="_": return f"({t[1][2:]}#{t[2]} : BitVec {t[2]})", int(t[2])
    if isinstance(h,list):
        if h[1]=="extract":
            a,_=term(t[1]); hi,lo=int(h[2]),int(h[3]); return f"(BitVec.extractLsb {hi} {lo} {a} : BitVec {hi-lo+1})", hi-lo+1
        raise ValueError(h)
    if h=="bvand": a,w=term(t[1]); b,_=term(t[2]); return f"({a} &&& {b})", w
    if h=="bvnot": a,w=term(t[1]); return f"(~~~{a})", w
    if h=="ite": a,w=term(t[2]); b,_=term(t[3]); return f"(if {prop(t[1])} then {a} else {b})", w
    raise ValueError(t)
def prop(t):
    if t=="true": return "True"
    if t=="false": return "False"
    h=t[0]
    if h=="and": return "("+" ∧ ".join(prop(a) for a in t[1:])+")"
    if h=="or": return "("+" ∨ ".join(prop(a) for a in t[1:])+")"
    if h=="=>": return f"({prop(t[1])} → {prop(t[2])})"
    if h=="not": return f"¬{prop(t[1])}"
    if h=="=": return f"({term(t[1])[0]} = {term(t[2])[0]})"
    raise ValueError(t)
cands=[l.strip() for l in open(sys.argv[1]) if l.strip()]
out=["--header: set_option maxRecDepth 100000","--header: set_option maxHeartbeats 0"]
out.append("""/-! Invariant for the Piccolo BGEU refinement check (see METHODS.md §3.10).
The wrapper records the RTL fetch address one cycle after the BGEU issues (`__auxvar1`), the
register file when the BGEU reaches stage 3 (`__auxvar2..33`, prophecy values for `ILA.x1..x31`),
and checks `ILA.pc = __auxvar1` at retirement. The core conjuncts say: if the prophecy values of
rs1/rs2 equal the values the pipeline will write back (stage-3 bypass, else register file), the
spec pc equals the recorded target; the rest are pipeline/control facts that make this inductive. -/""")
out.append("def Core (s : State) : Prop :=")
out.append(" ∧\n".join("  "+prop(parse(c)) for c in cands)+"\n")
out.append("def Inv (s : State) : Prop := Core s\n")
S=f"simp only [TransSys.Constraint, {N}_sys, Inv, Core] at *"
out.append(f"theorem inv_init : ∀ s i, {N}_sys.Init s i → {N}_sys.Constraint s i → Inv s := by\n  intro s i hi hc\n  obtain ⟨o, rfl⟩ := hi\n  {S}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem inv_step : ∀ s s' i, Inv s → {N}_sys.Constraint s i → {N}_sys.Trans s s' i → Inv s' := by\n  intro s s' i hinv hc ht\n  simp only [TransSys.Trans] at ht\n  subst ht\n  {S}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem inv_safe : ∀ s i, Inv s → {N}_sys.Constraint s i → ¬ {N}_sys.Bad s i := by\n  intro s i hinv hc\n  {S.replace('TransSys.Constraint,','TransSys.Constraint, TransSys.Bad,')}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem {N}_safe : {N}_sys.safe :=\n  {N}_sys.safe_of_inv Inv inv_init inv_step inv_safe\n")
out.append(f"theorem {N}_trace_safe : trace_safe {N}_sys :=\n  Trace.safe_of_inv {N}_sys Inv inv_init inv_step inv_safe\n")
print("\n".join(out))

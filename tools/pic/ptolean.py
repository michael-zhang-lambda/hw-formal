"""ptolean.py INV NAME > proof.lean : Piccolo invariant (S(id)) -> Lean proof block for insert_proof.py.
NAME is the benchmark (ILA_Piccolo_BGEU_problem, ILA_Piccolo_ADD_problem, ILA_Piccolo_SUB_problem)."""
import re,sys,pm
N=sys.argv[2]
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
SELS={}
def SEL(leaves):
    if leaves not in SELS: SELS[leaves]=f"sel{len(SELS)}"
    return SELS[leaves]
def selchain(t):
    """31-deep chain (ite (= X (_ bvk 5)) S(..) ...) ending in #x00000000 -> (X, leaves k=1..31)."""
    leaves={}; x=None; cur=t
    while isinstance(cur,list) and cur[0]=="ite":
        c=cur[1]
        if not (isinstance(c,list) and c[0]=="=" and isinstance(c[2],list) and c[2][0]=="_" and c[2][2]=="5"): return None
        if x is None: x=c[1]
        elif c[1]!=x: return None
        if not (isinstance(cur[2],str) and cur[2].startswith("S(")): return None
        leaves[int(c[2][1][2:])]=cur[2]; cur=cur[3]
    if cur!="#x00000000" or sorted(leaves)!=list(range(1,32)): return None
    return x, tuple(leaves[k] for k in range(1,32))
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
    if h=="bvadd": a,w=term(t[1]); b,_=term(t[2]); return f"({a} + {b})", w
    if h=="bvsub": a,w=term(t[1]); b,_=term(t[2]); return f"({a} - {b})", w
    if h=="bvnot": a,w=term(t[1]); return f"(~~~{a})", w
    if h=="ite":
        ch=selchain(t)
        if ch: x,_=term(ch[0]); return f"({SEL(ch[1])} s {x})", 32
        a,w=term(t[2]); b,_=term(t[3]); return f"(if {prop(t[1])} then {a} else {b})", w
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
DOC={'BGEU':"""/-! Invariant for the Piccolo BGEU refinement check (see METHODS.md §3.10).
The wrapper records the RTL fetch address one cycle after the BGEU issues (`__auxvar1`), the
register file when the BGEU reaches stage 3 (`__auxvar2..33`, prophecy values for `ILA.x1..x31`),
and checks `ILA.pc = __auxvar1` at retirement. The core conjuncts say: if the prophecy values of
rs1/rs2 equal the values the pipeline will write back (stage-3 bypass, else register file), the
spec pc equals the recorded target; the rest are pipeline/control facts that make this inductive. -/""",
'ALU':"""/-! Invariant for the Piccolo ADD/SUB refinement check (see METHODS.md §3.10).
The wrapper records the register file when the instruction reaches stage 3 (prophecy values for
`ILA.x1..x31` at issue) and checks `ILA.xk = arr[k]` for every k one cycle after retirement. The
core conjuncts say: while the instruction is in stage 2 or 3, `ILA.xk` is the recorded value except
`ILA.x[rd] = rec[rs1] op rec[rs2]`; the stage-2 result is the operation on the stage-3-bypassed
register file and the stage-3 result is the operation on the register file; in stage 3 the recorders
equal the register file once pinned; after retirement `ILA.xk = arr[k]`. The rest are
pipeline/control facts that make this inductive. -/"""}
out.append(DOC['BGEU' if 'BGEU' in N else 'ALU'])
body=" ∧\n".join("  "+prop(parse(c)) for c in cands)+"\n"
for leaves,nm in SELS.items():
    e="0#32"
    for k in range(31,0,-1): pass
    e="0#32"
    for k in range(1,32): e=f"(if r = {k}#5 then {term(leaves[k-1])[0]} else {e})"
    out.append(f"def {nm} (s : State) (r : BitVec 5) : BitVec 32 :=\n  {e}\n")
out.append("def Core (s : State) : Prop :=")
out.append(body)
out.append("def Inv (s : State) : Prop := Core s\n")
S=f"simp only [TransSys.Constraint, {N}_sys, Inv, Core{''.join(', '+n for n in SELS.values())}] at *"
out.append(f"theorem inv_init : ∀ s i, {N}_sys.Init s i → {N}_sys.Constraint s i → Inv s := by\n  intro s i hi hc\n  obtain ⟨o, rfl⟩ := hi\n  {S}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem inv_step : ∀ s s' i, Inv s → {N}_sys.Constraint s i → {N}_sys.Trans s s' i → Inv s' := by\n  intro s s' i hinv hc ht\n  simp only [TransSys.Trans] at ht\n  subst ht\n  {S}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem inv_safe : ∀ s i, Inv s → {N}_sys.Constraint s i → ¬ {N}_sys.Bad s i := by\n  intro s i hinv hc\n  {S.replace('TransSys.Constraint,','TransSys.Constraint, TransSys.Bad,')}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem {N}_safe : {N}_sys.safe :=\n  {N}_sys.safe_of_inv Inv inv_init inv_step inv_safe\n")
out.append(f"theorem {N}_trace_safe : trace_safe {N}_sys :=\n  Trace.safe_of_inv {N}_sys Inv inv_init inv_step inv_safe\n")
print("\n".join(out))

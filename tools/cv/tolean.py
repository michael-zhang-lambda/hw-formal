"""tolean.py CANDS > proof.lean : p530 invariant (V(id), S(id)) -> Lean proof block for insert_proof.py"""
import re,sys,cvm
m=cvm.m
SN=[n for n,_ in m.states]; SW=[w for _,w in m.states]
def fname(j):
    kind,k=cvm.lname(j); assert kind=='s'; return SN[k],SW[k]
def parse(s):
    toks=re.findall(r"[VS]\(\d+\)|\(|\)|[^\s()]+",s); pos=[0]
    def go():
        t=toks[pos[0]]; pos[0]+=1
        if t!="(": return t
        out=[]
        while toks[pos[0]]!=")": out.append(go())
        pos[0]+=1; return out
    return go()
def term(t):
    if isinstance(t,str):
        if t.startswith("#b"): return f"{int(t[2:],2)}#{len(t)-2}", len(t)-2
        g=re.fullmatch(r"([VS])\((\d+)\)",t)
        if g:
            n,w=fname(g.group(2))
            return (f"(Vs s).{n}" if g.group(1)=='V' else f"s.{n}"), w
        raise ValueError(t)
    h=t[0]
    if h=="_": return f"{t[1][2:]}#{t[2]}", int(t[2])
    if isinstance(h,list):
        if h[1]=="extract":
            a,_=term(t[1]); hi,lo=int(h[2]),int(h[3]); return f"(BitVec.extractLsb {hi} {lo} {a} : BitVec {hi-lo+1})", hi-lo+1
        if h[1]=="zero_extend":
            a,w=term(t[1]); n=int(h[2]); return f"(BitVec.zeroExtend {w+n} {a})", w+n
        raise ValueError(h)
    if h in("bvadd","bvsub"):
        op={"bvadd":"+","bvsub":"-"}[h]
        xs=[term(a) for a in t[1:]]; return "("+f" {op} ".join(x for x,_ in xs)+")", xs[0][1]
    if h=="ite":
        a,w=term(t[2]); b,_=term(t[3]); return f"(if {prop(t[1])} then {a} else {b})", w
    raise ValueError(t)
def prop(t):
    if t=="true": return "True"
    if t=="false": return "False"
    h=t[0]
    if h=="and":
        xs=[prop(a) for a in t[1:] if a!="true"]; return "("+" ∧ ".join(xs or ["True"])+")"
    if h=="or":
        xs=[prop(a) for a in t[1:] if a!="false"]; return "("+" ∨ ".join(xs or ["False"])+")"
    if h=="=>": return f"({prop(t[1])} → {prop(t[2])})"
    if h=="not": return f"¬{prop(t[1])}"
    if h=="=": return f"({term(t[1])[0]} = {term(t[2])[0]})"
    ops={"bvule":"≤","bvult":"<"}
    if h in ops: return f"({term(t[1])[0]} {ops[h]} {term(t[2])[0]})"
    raise ValueError(t)
cands=[l.strip() for l in open(sys.argv[1]) if l.strip()]
# Input literal: clk/rst from the state, everything else 0
src=open('m.lean').read()
def chunk_fields(struct):
    blk=re.search(r"structure "+re.escape(struct)+r" where\n(.*?)\n\n",src,re.S).group(1)
    return re.findall(r"^\s+(«[^»]+»)\s*:",blk,re.M)
c0=chunk_fields("Input.«$Chunk0»"); c1=chunk_fields("Input.«$Chunk1»")
clkn=m.inputs[cvm.CLK[1]][0]; rstn=m.inputs[cvm.RST[1]][0]
def val(f):
    if f==clkn: return "s.«formal_setup_inst.clk»"
    if f==rstn: return "rstOf s"
    return "0"
N='yosyshq_appnote_123_cv32e40x_p530'
out=[]
out.append("--header: set_option maxRecDepth 100000")
out.append("--header: set_option maxHeartbeats 0")
out.append("/-! Invariant for `a_max_seq_len_pop` (cv32e40x sequencer: valid POP ⇒ instr_cnt_q < 14).")
out.append("`Vs s` is the register values the design sees in state `s` (clk and rst_n are fixed by the")
out.append("constraint: clk = formal_setup_inst.clk, rst_n = (reset counter = 0)); see METHODS.md. -/")
rst=re.search(r"let t2 : BitVec 1 := \(~~~\(i\.«_state_3» \^\^\^ (.*)\)\)\n",src).group(1)
out.append(f"def rstOf (s : State) : BitVec 1 := {rst}\n")
out.append("def qi (s : State) : Input := { «$c0» := { "+", ".join(f"{f} := {val(f)}" for f in c0)+" }, «$c1» := { "+", ".join(f"{f} := {val(f)}" for f in c1)+" } }\n")
out.append(f"def Vs (s : State) : State := {N}_sys.next s (qi s)\n")
out.append("def Core (s : State) : Prop :=")
out.append(" ∧\n".join("  "+prop(parse(c)) for c in cands)+"\n")
out.append(f"def Inv (s : State) : Prop := {N}_sys.constraint s (qi s) = true → Core s\n")
S="simp only [TransSys.Constraint, {N}_sys, Inv, Core, Vs, qi, rstOf] at *"
out.append(f"theorem inv_init : ∀ s i, {N}_sys.Init s i → {N}_sys.Constraint s i → Inv s := by\n  intro s i hi hc\n  obtain ⟨o, rfl⟩ := hi\n  {S.format(N=N)}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem inv_step : ∀ s s' i, Inv s → {N}_sys.Constraint s i → {N}_sys.Trans s s' i → Inv s' := by\n  intro s s' i hinv hc ht\n  simp only [TransSys.Trans] at ht\n  subst ht\n  {S.format(N=N)}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem inv_safe : ∀ s i, Inv s → {N}_sys.Constraint s i → ¬ {N}_sys.Bad s i := by\n  intro s i hinv hc\n  {S.replace('TransSys.Constraint,','TransSys.Constraint, TransSys.Bad,').format(N=N)}\n  bv_decide (config := {{ timeout := 3000 }})\n")
out.append(f"theorem {N}_safe : {N}_sys.safe :=\n  {N}_sys.safe_of_inv Inv inv_init inv_step inv_safe\n")
out.append(f"theorem {N}_trace_safe : trace_safe {N}_sys :=\n  Trace.safe_of_inv {N}_sys Inv inv_init inv_step inv_safe\n")
print("\n".join(out))

"""Emit the Lean proof block for dspfilters_fastfir_second_p10 (mirrors cands_min.txt)."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
N = "dspfilters_fastfir_second_p10"
f = lambda n: f"s.«{n}»"
IMP, CSI, CTC = f("_state_0"), f("f_counts_since_impulse"), f("f_counts_to_clear")
tap = lambda j: f(f"FILTER[{j}].tapk.tap"); acc = lambda j: f(f"FILTER[{j}].tapk.o_acc"); prod = lambda j: f(f"FILTER[{j}].tapk.product")
L = []
L.append("--header:set_option maxRecDepth 100000")
L.append("""/-- `V imp t` is the exact 18-bit product `t * imp` for every impulse value the design allows
(`imp = ±2^z`); the abstract multiplier is exact on such operands. -/
def V (imp t : BitVec 9) : BitVec 18 :=""")
cases = []
for m in range(9):
    if m < 8: cases.append((1 << m, f"BitVec.signExtend 18 t <<< {m}"))
    cases.append(((512 - (1 << m)) % 512, f"-(BitVec.signExtend 18 t <<< {m})"))
body = "0#18"
for v, e in cases: body = f"if imp = {v}#9 then {e} else\n  {body}" if False else body
# build as a flat if-chain
chain = "".join(f"  if imp = {v}#9 then {e} else\n" for v, e in cases) + "  0#18"
L.append(chain)
L.append("""
/-- Inductive invariant, following ZipCPU's own PHASE_TWO assertion in `fastfir.v`.
`c = f_counts_since_impulse` counts the clock-enabled cycles since the impulse `f_impulse`
(`_state_0`). When `c = 1`, each tap's `product` holds `tap_k * imp` and the accumulators are zero.
When `c ≥ 2`, the products are zero and accumulator `k` holds `tap_(k-c+2) * imp` (zero if
`k < c-2`). Outside an impulse window (`f_counts_to_clear ≠ 16`), the last sample was zero, so every
product is zero. While `c ≥ 2`, every tap is non-negative. This holds because the abstract
multiplier's sign assumption cannot be met by a negative tap with a zero sample. -/
def Inv (s : State) : Prop :=""")
cj = [f"{CSI}.ule 17#10 = true"]
for k in range(16):
    cj.append(f"({CSI} = 1#10 → {prod(k)} = V {IMP} {tap(k)})")
    cj.append(f"({CSI}.ule 1#10 = false → {prod(k)} = 0#18)")
    cj.append(f"({CSI} = 1#10 → {acc(k)} = 0#23)")
    for c in range(2, 18):
        j = k - (c - 2)
        rhs = f"BitVec.signExtend 23 (V {IMP} {tap(j)})" if j >= 0 else "0#23"
        cj.append(f"({CSI} = {c}#10 → {acc(k)} = {rhs})")
    cj.append(f"({CTC} ≠ 16#10 → {prod(k)} = 0#18)")
for j in range(16):
    cj.append(f"({CSI}.ule 1#10 = false → BitVec.extractLsb 8 8 {tap(j)} = 0#1)")
L.append("  " + " ∧\n  ".join(cj))
L.append(f"""
theorem inv_init : ∀ s i, {N}_sys.Init s i → {N}_sys.Constraint s i → Inv s := by
  rintro s i ⟨o, rfl⟩ _
  simp only [TransSys.Constraint, {N}_sys, Inv, V]; bv_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem inv_step : ∀ s s' i, Inv s → {N}_sys.Constraint s i → {N}_sys.Trans s s' i → Inv s' := by
  rintro s s' i ih hc rfl
  simp only [TransSys.Constraint, {N}_sys, Inv, V] at *
  bv_decide (config := {{ timeout := 3000 }})

set_option maxHeartbeats 0 in
theorem inv_safe : ∀ s i, Inv s → {N}_sys.Constraint s i → ¬ {N}_sys.Bad s i := by
  rintro s i ih hc
  simp only [TransSys.Bad, TransSys.Constraint, {N}_sys, Inv, V] at *
  bv_decide (config := {{ timeout := 3000 }})
""")
open(f"{N}.proof", "w").write("\n".join(L) + "\n")
print(len(cj), "conjuncts")

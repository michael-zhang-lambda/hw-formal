import json
c=json.load(open('cands.json')); FW=c[0][3]
fa=c[0][1]; fb=c[0][2]
F=lambda n: f"s.«{n}»"
lines=[f"  ({F(fa)} = {F(fb)})",
       "  (" + " ∨ ".join(f"{F(fa)} = {1<<k}#{FW}" for k in range(FW)) + ")"]
for _,a,b,k in c[1:]:
    lines.append(f"  ({1<<k}#{FW} ≤ {F(fa)} → {F(a)} = {F(b)})")
inv=" ∧\n".join(lines)
P=f"""--header:set_option maxRecDepth 100000
--header:set_option maxHeartbeats 0

/-! Invariant for the miter of two copies of the same HLS design.

The two instances have identical datapath logic, and both FSMs run the same
{FW}-state schedule: state 0 waits for the latched `ap_start`, then 1 → 2 → … → {FW-1} → 0.
The FSMs therefore stay equal and one-hot. A register is equal in A and B once
it has been written in the current run: register `r` gets guard
`2^k ≤ fsm`, where `k` is the first FSM state at which its inputs are all
equal. Each `k` comes from a forward data-flow pass over the schedule. -/
def Inv (s : State) : Prop :=
{inv}

theorem inv_init : ∀ s i, {{N}}_sys.Init s i → {{N}}_sys.Constraint s i → Inv s := by
  rintro s i ⟨o, rfl⟩ hc
  simp only [TransSys.Constraint, {{N}}_sys, Inv] at *; bv_decide (config := {{ timeout := 3000 }})

theorem inv_step : ∀ s s' i, Inv s → {{N}}_sys.Constraint s i → {{N}}_sys.Trans s s' i → Inv s' := by
  rintro s s' i ih hc rfl
  simp only [TransSys.Constraint, {{N}}_sys, Inv] at *
  bv_decide (config := {{ timeout := 3000 }})

theorem inv_safe : ∀ s i, Inv s → {{N}}_sys.Constraint s i → ¬ {{N}}_sys.Bad s i := by
  rintro s i ih hc
  simp only [TransSys.Bad, TransSys.Constraint, {{N}}_sys, Inv] at *
  bv_decide (config := {{ timeout := 3000 }})

theorem {{N}}_safe : {{N}}_sys.safe :=
  {{N}}_sys.safe_of_inv Inv inv_init inv_step inv_safe

theorem {{N}}_trace_safe : trace_safe {{N}}_sys :=
  Trace.safe_of_inv {{N}}_sys Inv inv_init inv_step inv_safe
"""
open('proof.lean','w').write(P.replace('{{N}}','{N}'))

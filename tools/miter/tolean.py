"""inv.json -> proof.lean (Inv, inv_init/step/safe, both theorems), for insert_proof.py."""
import json
inv=json.load(open('inv.json')); FW=inv['FW']; fa=inv['fa']; fb=inv['fb']
F=lambda n: f"s.«{n}»"
lines=[f"  ({F(fa)} = {F(fb)})",
       "  (" + " ∨ ".join(f"{F(fa)} = {1<<k}#{FW}" for k in range(FW)) + ")"]
for a,b,k,g in inv['conj']:
    e=f"{F(a)} = {F(b)}"
    if g: e=f"{F(g)} = 1#1 → {e}"
    lines.append(f"  ({1<<k}#{FW} ≤ {F(fa)} → {e})")
body=" ∧\n".join(lines)
P=f"""--header:set_option maxRecDepth 100000
--header:set_option maxHeartbeats 0

/-! Invariant for the miter of two copies of the same HLS design.

The two instances have identical datapath logic, and both FSMs run the same
{FW}-state schedule: state 0 waits for the latched `ap_start`, then 1 → 2 → … → {FW-1} → 0.
The FSMs therefore stay equal and one-hot. A register is equal in A and B once
it has been written in the current run: conjunct `2^k ≤ fsm → A.r = B.r` says `r` agrees from
FSM state `k` on (`k` is one past its write state). A register written only when a flag `g` is
set (`if (g) r <= …`) is claimed equal only under `g`, because otherwise it keeps its
uninitialized value. Registers on which the copies may differ without affecting the output
get no conjunct. -/
def Inv (s : State) : Prop :=
{body}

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
print('wrote proof.lean', len(lines), 'conjuncts')

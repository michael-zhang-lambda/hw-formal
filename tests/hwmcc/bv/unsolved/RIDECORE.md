# `ILA_Ridecore_JAL_problem`: findings (unsolved, 2026-12-07)

Status: **not proved, no counterexample.** The invariant search reached a candidate set that
survives several hundred Houdini rounds. The remaining counterexamples to induction (CTIs)
mostly trace back to one RTL corner case, and it is unknown whether that case is reachable
(§4). Tools are in `tools/rc/` (see `tools/AGENTS.md`). Nothing below has been checked in Lean.

## 1. The benchmark

- **Model:** 1,241 states, 381 inputs. BTOR2 is 1.27 MB and the Lean model is 0.99 MB, the same
  order as the proved Piccolo ADD (0.73 MB).
- **Ridecore:** a 2-wide out-of-order RV32IM core with:
  - a 64-entry ROB/rename window: `rob.comptr` (1168), `rrfptr` (1486), `rrf_fl.freenum` (1490);
  - reservation stations for ALU, branch, mul and ldst;
  - 5 speculation tags.
- **The property:** after `START` (2808), a JAL is tracked through IF (3606), ID (3617) and
  dispatch (3639) with its rename tag (3641). When it commits (2724) the ILA register file and
  PC must match the spec. The checks use recorders `post_value_holder__p*__` of
  `aregfile.regfile.mem[k]`, and the ILA state is `ILA.x0..31` / `ILA.pc`.
- **The constraint:** a misprediction after `START` zeroes `inst_if`, which violates the
  legal-IF assumption on the next step. So no misprediction can occur while the JAL is tracked.
  - `tools/rc/cex.py` (a wrong-path JAL squashed by a mispredicted BEQ, with its tag reused)
    reaches `bad` only through steps marked `CONSFAIL`. It is not a counterexample.
- **No constraints before `START`:** the core can run arbitrary code with arbitrary
  mispredictions first. The invariant must therefore cover every reachable
  speculation/rename state.

## 2. Method

- **Invariant shape:** `Inv s := (∃ i, Constraint s i) → Core s`. The Houdini step
  (`phou_rc.py`) assumes `cons_pre`, `cons_post` and all candidates on the pre-state.
- **Candidates:**
  - written from the RTL by generators (`gen_*.py`);
  - mined as 2-literal clauses from simulation (`bits*.py`);
  - always filtered by random simulation before Houdini (`rsim.py`: random legal programs,
    random predictor and data memory, reset only at t=0).
- **The last full set (`k14`, about 23k candidates):** ring1 + ord1 + oh1 + ctlS + spec2–4 +
  mpft1 + bid2s + the JAL stage facts + mined bits. Each query took 8–12 s at about 8 GB.
- **Where k14 got to:** 435 rounds and 1,693 drops before I stopped it. It never reported SAFE.
- **Not yet tried together:** `cands/mpft2.txt` and the fixed JAL stage facts (`gen_rc.py`).
  They target two of the remaining drop families (§3.3).

## 3. Design facts found (all simulation-checked; most survive Houdini)

### 3.1 Rename window
- The correct window form is `bvult (T-comptr) (rrfptr-comptr) ∨ freenum = 0`.
  - The strict form without `∨ freenum = 0` is false, because a full window with
    `freenum = 0` is reachable.
- Free list: `zext(rrfptr-comptr) = 64-freenum ∨ (rrfptr = comptr ∧ freenum = 0)`.
- Decode: `inv1 ⇒ inv2`, and `rrfptr` advances by `!inv1_id + !inv2_id`.
  - When the slot is valid, `isbranch ⇔ rs_ent = 2`. The `rs_ent` codes are 1 ALU, 2 branch,
    3 mul, 4 ldst.
  - JAL, JALR and Bcc all set `isbranch`.
- Commit: slot 1 needs a non-empty window and `finish[comptr]`. Slot 2 is blocked when the head
  is a branch or a store.
- The ALU RS issues oldest-first with key `{!ready, sortbit, rrftag}`.

### 3.2 Speculation tags (`ctlS`, `spec2`–`spec4`, `oh1`, `ord1`, `ring1`, `mpft1`/`mpft2`)
- `taggen.tagreg` (5703):
  - strictly one-hot, reset to 1;
  - rotates left on each new branch;
  - on a misprediction, set to `rotr(buf_spectag_branch)`.
- The tag comes from `tagreg` at decode. The mpft bits are set while the branch is in
  **decode**, not at dispatch.
- `mpft_valid` (7849) and `value0..4` (2217, 2240, 2245, 2250, 2255) are cleared on a
  misprediction.
- The valid tags form a cyclic interval ending at `tagreg`. For valid i and j, with `t` the
  index of `tagreg`:
  `value_i[j] = ((i-j) mod 5 ≤ (t-j) mod 5)`.
  For an invalid j, column j is zero. For an invalid i, row i is zero.
- Kill vector: `KV(S)[i] = (value_i & S) ≠ 0`. A holder is killed iff
  `spectag_h & KV(spectag_g) ≠ 0`.
  - The kill does **not** look at `specbit`.
- Branches resolve in program order. `kirin` holds the oldest branch.
- The branch RS is an in-order ring:
  - its busy entries are contiguous and end at `ai_branch.allocptr - 1` (2619);
  - their tags increase in ring order.
- **A false-looking fact that is really false:**
  - A correct resolution clears `specbit` but keeps a stale `spectag`. A later branch that
    reuses the tag can therefore appear to own older instructions. So "an older holder is never
    killed" is false.
  - This is harmless for the property: a wrongly killed instruction never finishes, so commit
    stalls before the JAL is checked.

### 3.3 Remaining drop families in k14
1. **ID-stage JAL fact:** "the tracked slot is invalid in IF". Fixed in `gen_rc.py` by adding
   IF ⇒ `inv_if = 0` and ID ⇒ `inv_id = 0`, `rs_ent = 2`, `isbranch`. Not yet rerun.
2. **mpft value facts:** CTIs with stale columns. `cands/mpft2.txt` (zero columns and rows for
   invalid tags) is written but has not been added to a run.
3. **A seiryu younger-kill fact.**
4. **ldst window facts:** their CTI is the full-window misprediction of §4.

## 4. Suspected RTL corner case (open)

- **The recovery code.** On a misprediction, the free count is recomputed as

  ```
  freenum = 64 - ((comptr > brtag+1 ? 64 : 0) + brtag + 1 - comptr)
  ```

- **The suspected bug.** If the mispredicting branch is the **youngest entry of a full window**
  (`brtag + 1 == comptr`, `freenum = 0`), this gives `freenum = 64` (everything free) while 63
  instructions are still in flight. New instructions would then reuse live tags.
- **Why it matters.**
  - If this is reachable before `START`, the window invariants above are false.
  - The benchmark might even be unsafe, for example if the JAL's tag aliases a stale in-flight
    entry.
  - Houdini's latest CTI is exactly this state.
- **What reaching it needs.** The window has to stay full with an unfinished head for at least
  2 cycles while the youngest entry is a branch that mispredicts.
- **Evidence so far: none of about 900 runs reached it.** No run even had a full window with an
  unfinished head.
  - `search_full.py`: 300 random seeds.
  - `search_full2.py`: 300 seeds with store, load and BEQ mixes.
  - `craft*.py`, `fullbr*.py`, `grid.py`: crafted programs and instruction-mix grids. These
    fill the window, but always with the head finished.
- **Why it seems hard to reach (not a proof):**
  - commit drains 2 entries per cycle whenever the head is finished;
  - issue is oldest-first, so the head cannot be starved;
  - every slow dependency chain tried filled a reservation station and stalled dispatch before
    the window filled.

## 5. Next steps
1. **Bounded symbolic search for §4:** start from concrete near-full window states taken from
   simulation, and let the solver choose instructions and inputs for a few cycles.
   - A hit means building a concrete counterexample to the property in Lean
     (`¬ X_sys.safe`).
   - No hit is evidence only.
2. **If §4 is unreachable:** find an invariant that excludes "full window and unfinished head
   and youngest is a branch". This would probably relate head readiness to the reservation
   stations and execution latches. It is the hardest part.
3. **Rerun Houdini (`k15`)** with `cands/mpft2.txt` and the current `gen_rc.py` output. Then use
   `sdrops.py` and `ctir.py` on the first structural drops.
4. **Once SAFE:** minimize with `pmin.py` and translate to Lean. A Lean writer is needed; adapt
   `tools/pic/ptolean.py`.

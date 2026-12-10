# `ILA_Ridecore_JAL_problem`: findings (2026-12-07)

Status: **unsafe, proved in Lean.** `ILA_Ridecore_JAL_problem_unsafe : ¬ …_sys.safe` and
`…_trace_unsafe : ¬ trace_safe …_sys`: `check.sh` gives `errors=0 sorry=0 thms_checked=2`, and both
theorems depend only on `propext` and `Quot.sound` (kernel evaluation; no `native_decide`,
`bv_decide` or `ofReduceBool`). `bad` is reached at step 62, and every constraint holds at every step. The
counterexample combines two RTL bugs: a misprediction kill that ignores `specbit` (§4.1), and the
free-list recovery formula failing on a full window (§4.2, the corner case that was open
before). Earlier invariant-search notes are kept in §5–§6. The search could never succeed, because
no inductive invariant exists.

**The two bugs are not new.** Both were already reported as B1 and B3 in QiMeng-TheoremV
(arXiv:2611.36857, v1 2026-11-27); see §7. What is new here:
- the composition of the two into a wrong committed value;
- the counterexample to this benchmark;
- the Lean proof.

Tools are in `tools/rc/` (invariant search) and `tools/rc/cex/` (counterexample); see
`tools/AGENTS.md`.

## 1. The benchmark

- **Model:** 1,241 states, 381 inputs. BTOR2 is 1.27 MB and the Lean model is 0.99 MB.
- **Ridecore:** a 2-wide out-of-order RV32IM core with:
  - a 64-entry ROB/rename window: `rob.comptr` (1168), `rrfptr` (1486), `rrf_fl.freenum` (1490);
  - reservation stations: ALU (2 × 8), branch (4, in order), mul (2) and ldst (4);
  - 5 speculation tags.
- **The property:** after `START` (2808), a JAL is tracked through IF (3606), ID (3617) and
  dispatch (3639) with its rename tag (3641).
  - The recorders `post_value_holder__p*__` sample `aregfile.regfile.mem[k]` in the cycle the
    JAL commits. The ILA state (`ILA.x0..31`, `ILA.pc`) is that state with the JAL applied.
  - `bad` compares it with the architectural registers after the commit. So `bad` needs the JAL
    itself to commit a wrong `rd` value or pc.
- **The constraint:**
  - A misprediction after `START` zeroes `inst_if`, which violates the legal-IF assumption.
  - The instruction line must not change while the fetch pc stays the same
    (`pc == prev_pc ⇒ idata == prev_idata`, states 3545/3550). Both are reset to 0, so the line
    fetched at t = 0 and t = 1 must be all zeros.
  - Nothing else constrains the run before `START`. Instruction words, the branch predictor
    (`brtbl.hit`, `brtbl.jmpaddr`, `gsh.rif`) and `dmem_data` are free inputs.

## 2. The counterexample

The witness is `tools/rc/cex/cex.wit`: BTOR2 witness format, 63 frames, `b0` at step 62. To
check it:
`btorsim -c ILA_Ridecore_JAL_problem.btor2 cex.wit` reports
`reached bad state properties { b0@62 }` and `constraints always satisfied`.

`btorsim` is at `$PATRONUS/model_checkers/pono/deps/install/bin/btorsim`. All 63 state frames
also agree with `tools/rc/sim.py`.

**The program.** The branch predictor always says "not taken", except for the tracked JAL. The
fetched line is always the program's.

| Address | Code | Role |
|---|---|---|
| `0x8` | `addi x5,x0,1`; `addi x6,x0,3` | set-up |
| `0x10` | 16 × `add x5,x5,x6` | a dependency chain (2 cycles per link) that holds the ROB head |
| then | `bne x0,x0` / `mul x7,x6,x6` ×2 / `sw x6,0x100(x0)`, repeated | filler that avoids the ALU stations, so the window fills behind the chain |
| filler slot 1 | `add x9,x5,x6` (W) | waits on the end of the chain |
| filler slot 11 | `beq x0,x0,+0x400` (BEQ1) | always taken, predicted not taken: mispredicts |
| BEQ1 target + 4·43 = `0x52c` | `beq x0,x0,+0x204` (BEQ2) | mispredicts as the youngest entry of a full window |
| `0x730` | 6 × `addi`, `addi x9,x0,5` (tag 19), `mul x10,x9,x9` (tag 20) | new code after the buggy recovery |
| `0x750` | `jal x1,+0x100` (tag 21) | the tracked JAL; predicted taken to `0x850` |

**What happens:**

1. **BEQ1 mispredicts (t = 36) and kills an older instruction.** The chain's ADDs were decoded
   before any branch, so they carry the reset spectag; their `specbit` is 0.
   - BEQ1 reuses that tag value: tags rotate mod 5, and the branches resolved correctly.
   - The kill test `spectag_h & KV(spectag_g) ≠ 0` ignores `specbit`, so the still-waiting chain
     link at tag 13 (and the links after it) are killed although they are older than BEQ1.
   - W (tag 21) was decoded after a few branches. It has a different spectag, survives, and
     waits in `alu2` for tag 19.
   - Tag 13 never finishes, so commit stops for good and the window fills completely
     (`freenum = 0`).
2. **BEQ2 mispredicts (t = 50) as the youngest entry of the full window** (`brtag = 12`,
   `comptr = 13`). The recovery formula gives `freenum = 64`, `rrfptr = comptr = 13`: the window
   now looks empty. But W is still in `alu2`, waiting on tag 19, which no live instruction owns.
3. **The tracked run (`START` at t = 55, 8-aligned JAL in slot 1).** The new instructions take
   tags 13–20 and the JAL takes tag 21, which is W's tag.
   - The new `addi x9` at tag 19 finishes and wakes W.
   - W executes in `suzaku` at t = 60 and writes its result `0x8` into `rregfile.datarr[21]`.
     Kirin wrote `0x754` (pc + 4) there one cycle earlier.
   - The `mul` at tag 20 holds the JAL's commit back one cycle. So the JAL commits `x1 = 0x8`
     at t = 61, and `bad` fires at t = 62.
4. **Reset-time recorder inputs.** 78 of them are solved by replay (`cexw.py`, as in `cex.py`):
   - run the trace;
   - find the first failing `frozen == expr` assumption;
   - set that recorder's reset-time input to the observed value;
   - repeat.

   States with an `init` are never overridden.

**How it was found:**

- **The precondition.** A full window whose youngest entry is a mispredicting branch needs the
  head to be unfinished in the cycle after the branch dispatch. Branch resolution takes 2 cycles
  after dispatch. Any dependency chain at the head gives that.
- **Filling the window.** That needs filler that doesn't use the reservation station the chain
  sits in (earlier attempts used single-station chains, which stalled dispatch first).
- **The lost tag.** While searching layouts, one misprediction killed an older instruction and
  deadlocked the window. That is the stronger precondition used above.

## 3. Lean proof (done)

- The generated `safe`/`trace_safe` theorems are false. As for `Mono6_1`, they are replaced by
  `¬ ILA_Ridecore_JAL_problem_sys.safe` and `¬ trace_safe ILA_Ridecore_JAL_problem_sys`.
- **The data.** `tools/rc/cex/genlean.py` writes `cex_o` (the initial state), `inp0..inp62` and
  `cex_inp`.
- **The proof shape.**
  - One theorem `cex_check`: the constraint holds for all k ≤ 62 and `bad` at step 62, as one
    Bool, proved by `decide +kernel` (kernel reduction only).
  - `cex_valid` and `cex_bad` follow from `cex_check`, and the two unsafety theorems follow as
    in `Mono6_1`.
  - **No `native_decide`** (user requirement).
  - **Cost.** `cex_check` takes about 28 s against a precompiled model. The whole file takes
    64 s in `check.sh`, under a 12 GB cap.
- **Elaboration cost.** With an ordinary `def`, the model alone took over 14 minutes, all in
  code generation. As `noncomputable def ILA_Ridecore_JAL_problem_sys` it takes 38 s. The
  kernel proof needs no compiled code.

## 4. The two RTL bugs (known: TheoremV B3 and B1, see §7)

### 4.1 The kill ignores `specbit` (TheoremV B3)
- A holder is killed iff `spectag_h & KV(spectag_g) ≠ 0`, where `KV(S)[i] = (value_i & S) ≠ 0`.
- A correct resolution clears `specbit` but keeps a stale `spectag`. A later branch that reuses
  the tag value can therefore kill **older, non-speculative** instructions.
- A killed instruction never finishes, so on its own this bug only deadlocks commit. The earlier
  write-up called this "harmless for the property". That holds only without bug 4.2.

### 4.2 Free-list recovery on a full window (TheoremV B1)
- On a misprediction:
  `freenum = 64 - ((comptr > brtag+1 ? 64 : 0) + brtag + 1 - comptr)`, `rrfptr = brtag + 1`,
  and `comptr` is unchanged.
- When the mispredicting branch is the youngest entry of a full window (`brtag + 1 == comptr`),
  this gives `freenum = 64`: an empty window, while 63 entries are still in flight. Entries
  still waiting in a reservation station later fire on reused tags.
- Precondition: a full window, plus the head unfinished in the cycle after the branch dispatch
  (no commit between dispatch and resolution).

## 5. Invariant-search notes (superseded)

These facts are simulation-checked and true on the runs sampled, but §2 shows the core leaves
these regions. The window facts fail after bug 4.2, and the "stale kill is harmless" argument
fails with it.

- **Rename window:** `bvult (T-comptr) (rrfptr-comptr) ∨ freenum = 0`;
  `zext(rrfptr-comptr) = 64-freenum ∨ (rrfptr = comptr ∧ freenum = 0)`.
- **Decode:** `inv1 ⇒ inv2`, and `rrfptr` advances by `!inv1_id + !inv2_id`. For a valid slot,
  `isbranch ⇔ rs_ent = 2` (`rs_ent`: 1 ALU, 2 branch, 3 mul, 4 ldst).
- **Commit:** slot 1 needs a non-empty window and `finish[comptr]`. Slot 2 is blocked when the
  head is a branch or a store.
- **Speculation tags:**
  - `tagreg` is one-hot and rotates left per branch.
  - The valid tags form a cyclic interval ending at `tagreg`: `value_i[j] = ((i-j) mod 5 ≤ (t-j) mod 5)`.
  - The branch RS is an in-order ring.
- **Houdini:** the last set (`k14`, about 23k candidates) ran 435 rounds without reaching SAFE.
  Its latest CTI was the §4.2 state.

## 6. Measured latencies (from `tools/rc/cex/h.py`)
- A dependent `add` or `mul` link takes 2 cycles; a dependent load takes 3.
- A branch resolves 2 cycles after dispatch.
- Store retirement to memory is blocked while a load occupies `seiryu`.

## 7. Prior work (checked 2026-12-07)

- **The two bugs individually.** QiMeng-TheoremV (Cao et al., arXiv:2611.36857, v1
  2026-11-27, v2 2026-12-04) proves RIDECORE against the RISC-V Sail model and lists ten bugs in
  the original RTL (its Table IV). Two of them are the bugs of §4:
  - **B1** (free list / ROB): "Full-ROB recovery counts matching pointers as 64 free slots
    instead of 0", impact "lost insts/stores". This is §4.2.
  - **B3** (reservation station): "Recovery flushes by branch tag without checking speculation
    bits", impact "deadlock". This is §4.1.

  The wording is from a summary of the paper's HTML; check it against the PDF before quoting.
  The paper confirms each bug with its own short simulation test. It doesn't combine B1 and B3,
  and doesn't mention the HWMCC benchmark or ILA refinement checking.
- **This benchmark.** It is unsolved in HWMCC (listed in `hwmcc25-unsolved-btor2-cert.csv`, as is
  its array-track sibling `ILA_Ridecore_BLTU_problem`, which is now also proved unsafe with the same two bugs; see
  `tests/hwmcc/array/unsolved/RIDECORE_BLTU.md`). No published counterexample was found.
  The earlier RIDECORE bugs found with symbolic QED (Stanford Upscale) are in the multiplier, not
  these.
- **The bugs are not new.** §4 was worked out here without knowledge of TheoremV, but TheoremV
  has priority on both: B1 and B3 were already reported. Cite TheoremV for them.
- **What is new here.** B3 and B1 compose: the stale kill loses a tag and deadlocks commit, and
  the full-window recovery then frees the window while a waiter is still in a reservation
  station. That turns a deadlock into a wrong committed value. Neither bug alone breaks this
  property. Also new:
  - a 63-step, assumption-respecting trace for `ILA_Ridecore_JAL_problem`, confirmed by
    `btorsim`;
  - a kernel-checked Lean proof of `¬ safe` and `¬ trace_safe`.

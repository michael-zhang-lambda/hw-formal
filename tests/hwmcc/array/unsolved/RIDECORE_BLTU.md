# `ILA_Ridecore_BLTU_problem` (HWMCC'25 `wordlevel-array`): findings (2026-12-09)

Status: **unsafe, proved in Lean.** `ILA_Ridecore_BLTU_problem_unsafe : ¬ …_sys.safe` and
`…_trace_unsafe : ¬ trace_safe …_sys`. Both depend only on `propext` and `Quot.sound` (kernel
evaluation by `decide +kernel`; no `native_decide`). The file checks in about 43 s under a 12 GB
cap. `bad` is reached at step 68, and every constraint holds at steps 0–68.

## 1. The benchmark

- **The design.** It's the same RIDECORE RTL as `ILA_Ridecore_JAL_problem`
  (`tests/hwmcc/bv/unsolved/RIDECORE.md`). Nodes 1–2978 of the `bv` BTOR2 of BLTU and of JAL are
  identical apart from symbol comments. Only the ILA wrapper differs.
- **The array model.** It has 739 states, 381 inputs and 10 arrays: `aregfile.regfile.mem`,
  `rregfile.datarr`, `rob.{dst,inst_pc,jmpaddr,instructions_buf,bhr}` and
  `sb.{addr,data,spectag}`. The `bv` sibling (in `$PATRONUS/benchmarks/bv/hwmcc24/...`) has
  1,241 states, because each array element is a separate state there.
- **The property.** A BLTU is tracked from START to commit (`stage_ROB`, at `robptr`).
  - When the next instruction commits (`stage_ROB_exited`), its pc must equal the ILA's next pc.
  - The candidate pc is chosen by recorders: `inst_pc[comptr]` at that later commit, or
    `inst_pc[comptr+1]` if both commit in one cycle.
  - The ILA's next pc is computed from `ILA.x*`, which the constraint ties to the architectural
    registers at the BLTU's commit.
- **The constraint** is the same as for JAL:
  - legal instructions in IF after START, so no misprediction after START;
  - an unchanged line while the fetch pc doesn't change;
  - the recorder `frozen == expr` assumptions.

## 2. The counterexample

**Steps 0–55 are the JAL run's prefix.** It uses the same program up to BEQ2 and the same two
known RTL bugs (TheoremV B3 and B1; RIDECORE.md §4):
- BEQ1's stale-spectag kill loses the chain link at tag 13;
- BEQ2 then mispredicts as the youngest entry of the full window (t = 50), and the recovery
  frees all 64 entries.
- Afterwards, the waiter W (`add x9,x5,x6`, tag 21) is still in `alu2`, waiting on tag 19.

**New code** at `0x72c`, from `tools/rc/bltu/bltu.py`:

| Tag | Instruction | Role |
|---|---|---|
| 13 | `addi x12,x0,100` | the BLTU's rs2 |
| 14–18 | 5 × `add x13,x13,x13` | an independent chain that holds commit back |
| 19 | `addi x9,x0,5` | wakes W |
| 20 | `mul x10,x9,x9` | |
| 21 | `mul x11,x10,x10` (P) | the real producer of x11 = 625; same tag as W |
| 22 | `bltu x11,x12,+0x100` at `0x750` | the tracked instruction, predicted taken to `0x850` |

**What happens:**

1. **W fires on P's tag.** At t = 61, W executes in `suzaku` and broadcasts tag 21 with value 8.
   The BLTU, waiting in the branch station on tag 21, takes 8 as x11.
2. **The BLTU resolves on the stale value.** At t = 63, Kirin computes 8 < 100, "taken". That
   agrees with the prediction, so nothing is killed and the constraint is never violated.
3. **P writes the real value.** P (`genbu`) then writes 625 to `datarr[21]` (t = 64). The add
   chain holds commit back, so x11 commits as 625 (t = 67), before the BLTU.
4. **`bad` fires.** At t = 68, the next instruction commits (pc `0x850`). The ILA, with
   x11 = 625 ≥ 100, says "not taken", that is `0x754`.

**Reset-time inputs.** The recorders' reset-time inputs are solved by replay, as for JAL. The
slot recorders (`__auxvar18/12/13/14`) are seeded to 0, because the BLTU is in slot 1.

**The difference from JAL.** For JAL, W overwrote the tracked instruction's own result. Here W
supplies a stale *source operand* to the tracked instruction, while the correct value still
reaches the architectural register file. So no misprediction is needed after START.

## 3. Checks

| Check | Result |
|---|---|
| `bltu.py` on the `bv` BTOR2 | `bad` at step 68, constraints hold every step |
| `btorsim -c` on the `bv` BTOR2 | `b0@68`, "constraints always satisfied" |
| `arun.py`: replay on the array BTOR2 (`asim.py`, arrays as tuples) | state matches the `bv` run by name at all 69 steps; constraints hold; `bad` at 68 |
| `btorsim -c` on the array BTOR2 with `tools/rc/bltu/arr.wit` | `b0@68`, "constraints always satisfied" |
| Lean (`decide +kernel` on `cex_check`) | `errors=0`, no `sorry`, axioms `[propext, Quot.sound]` |

**State and input mapping between the two models.**
- States match by symbol or output alias. The one unnamed 5-bit state is paired by elimination
  (arr 885 ↔ bv 2298).
- Array `X` index k maps to `X[k]`.
- Named inputs match by name. The unnamed inputs (82 of them) are held at 0 in both runs.
- The Lean field names differ from the BTOR2 symbols for 452 states. They are Yosys wire
  synonyms, for example `aregfile.wrrfent1` = `rob.comptr`. `genlean_a.py` therefore matches by
  position and width. The kernel check confirms the mapping.

## 4. Lean proof shape

It is the same as `ILA_Ridecore_JAL_problem`:
- data: `cex_o` (arrays as `BVArray.ofList`/`BVArray.const`), `inp0..inp68` and `cex_inp`;
- one `cex_check` Bool, proved by `decide +kernel`;
- `cex_valid` and `cex_bad`, then the two unsafety theorems.

The generated `_safe`/`_trace_safe` theorems are false; they are replaced by
`_unsafe`/`_trace_unsafe`.

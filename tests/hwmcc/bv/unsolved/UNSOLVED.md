# Unsolved `wordlevel-bv` benchmarks

These are the `wordlevel-bv` rows of `hwmcc25-unsolved-btor2-cert.csv`: 39 HWMCC'25
benchmarks that no certifying tool solved in the competition. Each file was translated with
`btor2lean`, from `patronus-benchmarks/benchmarks/hwmcc25/bv/<path>`. This page lists the
files whose top-level theorems are still `sorry`. For each one it says what makes it hard,
what has been tried, and what might work.

Every proof must avoid `trace_safe_iff_safe`. Safe designs are proved with
`TransSys.safe_of_inv` plus `Trace.safe_of_inv`. Unsafe designs have their two generated
theorems replaced by `¬ X_sys.safe` and `¬ trace_safe X_sys`, proved from a concrete
counterexample run, following the pattern in `patronus-solved/microban_44.lean`.

## Status

| Status | Count | Files |
|---|---|---|
| Proved | 5 | `Mono6_1` (unsafe), `geo2_ll2_unwindbound1`, `prodbin_ll_unwindbound50`, `fermat1_ll`, `fifo_p0` |
| Unsolved | 34 | the rest of this page |

## Methods that worked (reuse these)

- **Nonlinear invariants (SV-COMP `nla-digbench`):** `bv_decide` cannot prove facts about
  64-bit products. The fix:
  1. Write the invariant as a definition `P` over the field values.
  2. Prove "this edge preserves `P`" lemmas with `grind`, which can do ring reasoning on
     `BitVec`.
  3. In `inv_step`, add those lemmas as hypotheses.
  4. `generalize` each next-state field `(sys.next s i).f = f'`.
  5. Unfold `sys`, then `generalize` every product (`s.x * s.y = M`, `x' * y' = M'`, ...)
     into a fresh variable.
  6. `bv_decide` now only sees linear control logic.

  Step 5 must come after unfolding: products that only appear once `sys` is unfolded
  aren't replaced otherwise. Every edge also needs a lemma, including trivial ones
  (initialization, edges that change nothing).
- **Very long counterexamples (`Mono6_1`, 10,000,003 steps):** describe the loop state as a
  function of the loop counter `x : BitVec 32`. Prove one step with `bv_decide`. Lift it to
  `run (k+2) = loopSt (ofNat k)` by induction on `k`. Check the prefix and the final step
  with `rfl` or `decide`.
- **Large SAT queries (`fifo_p0`):** the invariant is "every occupied FIFO slot holds a
  good packet". The `inv_step` check needed
  `bv_decide (config := { timeout := 3000 })`, `set_option maxHeartbeats 0` and
  `set_option maxRecDepth 100000`. It takes about 8 minutes to check.
- **The `valid`/`reset0` encoding:** SV-COMP models translated by CPAchecker use this
  encoding. The invariant shape is
  `(reset0 = 0 ∧ valid = 0) ∨ (reset0 = 1 ∧ (valid = 1 → disjunction over pc))`.

---

## Unsafe benchmarks (counterexample needed)

### xsokoban: `level_10`, `level_16`, `level_20`, `level_27`, `level_48`, `level_66`, `level_73`, `level_90` (2025/ntu/sat)

| Level | Floor cells | Boxes |
|---|---|---|
| 10 | 172 | 32 |
| 16 | 81 | 15 |
| 20 | 151 | 18 |
| 27 | 122 | 20 |
| 48 | 88 | 28 |
| 66 | 144 | 18 |
| 73 | 139 | 14 |
| 90 | 181 | 25 |

- **Encoding:**
  - State bits: `P_r_c` (player on cell r,c) and `B_r_c` (box on cell r,c).
  - Inputs are the next-state values (`next_P_*`, `next_B_*`), and `constraint` enforces a
    legal move.
  - `bad` holds when every goal has a box and the player is on a given cell. Reaching
    `bad` means solving the puzzle, so the files are in `sat/`: the theorems are false.
- **Why it's hard:**
  - These are classic XSokoban levels, among the hardest in the standard set. Solutions run
    to hundreds of moves.
  - BMC can't reach that depth. A simple search won't solve them either; it needs a strong
    solver with deadlock detection.
  - No published LURD solution file was found online. The Sokoban Solver Statistics pages
    give only move counts, and the sokoban.dk file has only the level maps.
- **Possible approach:**
  1. Read the map, boxes, goals and player position from the BTOR2 file. The `init` lines
     with value `one` give the starting boxes and player.
  2. Solve with an existing solver (Festival solves all 90 XSokoban levels; YASS and
     Sokolution are alternatives). This needs a third-party download, so get approval first.
  3. Replay the solution through the BTOR2 semantics to get a state sequence, then walk the
     player to the cell `bad` requires.
  4. Emit `cex_inp k = <state k+1>` and prove `validUpTo`/`Bad` with `decide`.

  For several-hundred-step traces, prove the run in chunks (`run (k+1) = st_{k+1}` by `rfl`)
  to keep kernel reduction manageable. Evaluating 300 one-bit fields per step should be
  fine; `native_decide` would avoid the cost but trusts the compiler.

---

## SV-COMP-derived benchmarks (sosylab)

### `sqrt_Newton_pseudoconstant` (2024/sosylab/float-benchs): 13 states, 167 inputs, 883 lets

- **Expected:** probably safe (SV-COMP float tasks of this kind are usually `true`).
- **Program:** a double-precision Newton square-root loop. The result is asserted to lie in
  a range for inputs `d = 1..20`.
- **Why it's hard:**
  - Every floating-point operation (`fpasbv__11_52_64`) is encoded as IEEE-754 bit-level
    logic, including multiplication, division and rounding.
  - The invariant needs bounds on `xn` across iterations. Bit-blasting 64-bit FP division
    inside `bv_decide` is extremely expensive.
  - `grind` can't reason about FP.
- **Possible approach:**
  - Interval invariants (`lo ≤ xn ≤ hi` as bit patterns, since positive doubles order like
    integers).
  - Case split per outer-loop value of `d` (only 20 values).
  - Prove each FP step bound as a separate `bv_decide` lemma, abstracting the other FP
    operations.
  - Or compute the exact iteration sequence per `d` concretely (the loop is deterministic
    given `d`) and prove the run by evaluation, since the reachable state set is finite and
    small.

### `Problem13_label56`, `Problem13_label59` (2024/sosylab/eca-rers2012): 13 states, ~90k BTOR2 lines

### `Problem15_label46`, `Problem17_label22` (2025/sosylab/safety-rel/eca-rers2012): 11–12 states, 29k / 42k BTOR2 lines

- **Program:** RERS 2012 event-condition-action systems. In a loop, the program reads an
  input from a small alphabet and runs a huge if-chain (`calculate_output`) that updates
  32-bit integers (`a1`, `a12`, `a23`, `a29`, ...) with arithmetic (`*`, `/`, `%`, `+`).
  Each benchmark asks whether one error label is reachable.
- **Expected:** unknown. The label may be reachable (needs a counterexample) or not (needs
  an invariant).
- **Why it's hard:**
  - The reachable values of the integer variables can be large, so neither BMC nor
    PDR-style tools converge.
  - The transition function is very large: about 1 MB of Lean per file.
  - The CPAchecker-style encoding (`valid`, the `.next` inputs) hides the original C
    structure.
- **Possible approach:**
  1. Recover the C program (RERS 2012 sources are public) or rebuild it from the
     `calculate_output` if-chain.
  2. Explore the reachable states explicitly (simulate the C over all input sequences with
     a visited set). RERS 2012 Problems 13–19 often have finite reachable sets of up to
     millions of states.
  3. If the label is reachable, the shortest input sequence gives a counterexample. Expect
     tens of loop iterations; each becomes a few `pc` steps in the Lean model.
  4. If it's unreachable, try invariants that bound each `a_k` to an interval or a finite
     set of values. Relational facts may be needed if those aren't inductive alone.
- **Related:** `patronus-solved/Problem02_label43.lean` is a reachable RERS label solved by
  a 5-step counterexample.

---

## Hardware benchmarks

### `rast_p17`, `rast_p20` (2020/mann): 21 states (24/48-bit), 24 inputs

- **Design:** a triangle rasterizer. It computes a bounding box from three vertices
  (`tri_R10S[k][0/1]`, a sign bit plus 23-bit magnitude) and steps an iterator through it.
  p17 and p20 differ only in which coordinate half the property compares.
- **Property:** an SVA assertion (verific `import$6421/6422`). After reset, while iterating
  (`t10`), the iterator's coordinate stays ≤ the bounding-box limit, using a custom
  sign-magnitude `ule`.
- **Tried:**
  - pono BMC to depth 60: `unknown` (300 s).
  - pono k-induction to depth 25: `unknown` (900 s).
- **Why it's hard:** the invariant is relational and data-dependent. The iterator's
  position has to be tied to the stored bounding box, the sub-sample step size (`t21`, from
  a 16-bit lookup table) and the FSM state `r11988`. None of that is a simple template.
- **Possible approach:**
  - Read the RTL semantics: which registers hold min/max x and y, the current position and
    the step.
  - Write the invariant "while active, min ≤ pos ≤ max + step, and the stored bounds match
    the latched vertices" by hand.
  - Use Houdini with templates `bvule S(a) S(b)` over same-width register pairs, guarded by
    FSM literals, to discover the relational facts.

### `pgm_protocol_8_prop6_func_interl` (2019/beem): 178 states (119 × 8-bit), 120 inputs

- **Model:** the BEEM PGM reliable-multicast protocol, with timer arrays `SN/NS/NR/RN_time_*`
  and channel sizes. The property: when automaton `r` is in state `r4`, `RN_size < 7`.
- **Tried:**
  - pono BMC to depth 60 and k-induction to depth 25: both `unknown`.
  - Houdini with 2,440 constant and upper-bound candidates (`S(k) ≤ c`): 293 inductive
    facts, not enough.
- **Why it's hard:** the channel size only stays bounded because of the protocol logic. It
  relates the channel contents, the sliding window (`TXW_SIZE`, `RXW_SIZE`, `sqn_global`)
  and the process control states, and BEEM state spaces for `.8` instances run to millions
  of states.
- **Possible approach:**
  - Add relational templates: `size_X ≤ size_Y + c`, implications from process control
    state (`a_*` bits) to size bounds, and ordering of the timer slots
    (`X_time_k ≤ X_time_{k+1}` when `k < size`).
  - Or compute the reachable set explicitly from the original DVE model (BEEM ships them);
    the invariant could then be a summary of projected facts.

### `dspfilters_fastfir_second_p10` (2019/wolf): 498 states, 5 inputs

- **Not attempted** beyond pono BMC (timed out at 300 s).
- **Why it's hard:** a ZipCPU-style fast FIR filter with long coefficient and sample delay
  lines. The property probably relates a pipelined output to a reference computation, which
  needs pipeline-correspondence invariants across hundreds of registers.
- **Possible approach:**
  - Houdini with `PAIRS=1`, restricted to same-width registers in neighbouring pipeline
    stages, plus `GUARD` on the valid bits.
  - Or derive the stage-k invariant ("tap register k equals input delayed k steps") from
    the RTL structure.

### `a16_p75`, `xepic_a12` (2024/hkust/x-epic): 486 / 904 states

- **Related:** the same family as the solved `a16_p89`, where constant facts were enough.
- **Tried:** Houdini with constant candidates only (`PAIRS=0`). The result was inductive
  (8 / 32 facts) but did not imply safety.
- **Possible approach:**
  - Read `bad` to find the few registers involved, then add pair equalities and guarded
    equalities limited to that region (cone of influence) to avoid the quadratic blowup.
  - Many registers start uninitialized (oracle `o`), so the invariant may need
    `reset-done → ...` guards, as with the `cal*` designs.

### Miters: `benchmarks_initial_output_btor2_example_{10,82,95}_miter_miter` (2025/hkust): 541 / 440 / 576 states

- **Design:** an equivalence check between two HLS-generated versions (`instance_A`,
  `instance_B`) of the same C function. `bad` compares the outputs when both FSMs
  (`ap_CS_fsm`, 43 bits) are in the final state.
- **Tried:** `example_82` only, with Houdini using default templates (constant and
  same-width pair equalities). Every candidate was eliminated (Houdini then crashes on an
  empty `(and true)` query).
- **Why it's hard:**
  - The two instances are scheduled and register-allocated differently, so their registers
    don't line up one-to-one, and the FSMs are probably at different steps at the same
    time.
  - The equivalence holds at the transaction level, not cycle by cycle.
- **Possible approach:**
  - Align the two FSMs: find which state of A corresponds to which state of B, then
    template `fsmA = a ∧ fsmB = b → regA_i = f(regB_j)`.
  - Or prove each instance computes the reference C function (a functional spec in Lean)
    and compose. Decomposing per HLS operation (`op_*` registers) might make the
    `bv_decide` queries small.

### Processor refinement checks (2024/hkust/refinement_checking)

| File | States | Inputs |
|---|---|---|
| `ILA_Flute_BGEU_problem`, `ILA_Flute_BLT_problem`, `ILA_Flute_SRAI_problem`, `ILA_Flute_XORI_sanity` | 2,568 | 221 |
| `ILA_Piccolo_ADD_problem`, `ILA_Piccolo_BGEU_problem`, `ILA_Piccolo_SUB_problem` | 365 | 148 |
| `ILA_Ridecore_JAL_problem` | 1,241 | 381 |

- **Design:** an instruction-level-abstraction (ILA) refinement check that a RISC-V core
  (Flute, Piccolo or Ridecore) implements one instruction according to its spec.
- **Translator note:** the Flute files have 512-bit constants that `baa` couldn't print in
  decimal. `patronus-lean` now prints constants wider than 128 bits in hex (`0x…#w`).
- **Why it's hard:** the invariant has to describe the whole pipeline: in-flight
  instructions, register-file consistency and the commit point. The Lean files are
  0.6–2.3 MB, and a single `bv_decide` call on the full transition relation is probably
  intractable.
- **Possible approach:**
  - Follow the ILA methodology: write refinement maps and per-stage invariants ("the stage-k
    valid bit implies its contents match the spec"), as in the solved
    `ILA_AES_LOAD_problem`.
  - Use a cone-of-influence reduction before calling `bv_decide`.
  - Split `inv_step` per conjunct, unfolding only the next-state fields each conjunct
    mentions.

### `yosyshq_appnote_123_cv32e40x_p228`, `_p88`, `_p530` (2024/yosyshq): ~640–710 states

- **Size:** the Lean files for p228 and p88 are about 22 MB each, the largest in the set
  (the BTOR2 is about 620k lines); p530 is 0.4 MB.
- **Design:** the CV32E40X RISC-V core with SVA properties from YosysHQ appnote 123. These
  files also needed the hex-literal translator fix.
- **Why it's hard:** at 22 MB, just elaborating the file in Lean is a challenge. Expect very
  long `whnf` and `simp` times before any decision procedure runs. The properties are deep
  pipeline invariants.
- **Possible approach:**
  - First make sure the file elaborates (it may need `maxHeartbeats 0` and more stack). The
    translator could emit shared subterms as top-level `def`s instead of one giant `let`
    chain.
  - Then try the property-local cone of influence: p530 is much smaller, so start there.

### `yosyshq_appnote_123_veer_p7` (2024/yosyshq): 2,988 states, 2.6 MB Lean

- **Design:** the VeeR RISC-V core with an appnote-123 property. The same challenges as
  cv32e40x apply, with even more state.
- **Possible approach:** cone-of-influence reduction plus Houdini on the reduced design;
  the property may be local, for example a single-module protocol check.

---

## Tooling notes

All helper scripts are in the session scratchpad, not the repo:

- `apply.py`: re-translates a file fresh and inserts a proof template. Template lines of
  the form `--sub: .f=.«long name»` give short field aliases.
- `check.sh`: compiles a file, prints the axioms of its top-level theorems, and reports
  errors, `sorry` and any `trace_safe_iff_safe` use.
- `houdini.py`, `lean2smt.py`, `inv2lean.py`: see `../../INVARIANT_SEARCH.md`. Houdini
  crashes with `(and true)` when every candidate is eliminated; that just means no
  invariant was found.
- Pono is built at `patronus-benchmarks/model_checkers/pono/build/pono` (engines `bmc`,
  `ind`, `ic3bits`, ...). Engines that need MathSAT (`ic3ia`) aren't available.

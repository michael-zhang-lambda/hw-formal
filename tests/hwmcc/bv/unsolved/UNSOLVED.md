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
| Proved | 19 | `Mono6_1` (unsafe), `ILA_Ridecore_JAL_problem` (unsafe), `geo2_ll2_unwindbound1`, `prodbin_ll_unwindbound50`, `fermat1_ll`, `fifo_p0`, `rast_p17`, `rast_p20`, `dspfilters_fastfir_second_p10`, `a16_p75`, `xepic_a12`, `pgm_protocol_8_prop6_func_interl`, `benchmarks_initial_output_btor2_example_{10,82,95}_miter_miter`, `yosyshq_appnote_123_cv32e40x_p530`, `ILA_Piccolo_{BGEU,ADD,SUB}_problem` |
| Unsolved | 20 | the rest of this page |

## Prior results for the proved benchmarks

"Unsolved" means no HWMCC'25 solver answered within 3600 s (7 configurations each). Earlier
records, checked against the HWMCC'19, '20, '24 and '25 result tables:

| File | Earlier verdict | Source |
|---|---|---|
| `pgm_protocol_8_prop6_func_interl` | safe | `expected-results.txt` in HWMCC'19's `beem_btor.tar.xz` (explicit-state checker, 2012) |
| `dspfilters_fastfir_second_p10` | safe | HWMCC'20 bv track: `uns` from 9 of 10 solvers (abc, abc17, avr, avy, btormc, cosa2, nuxmv, pdtrav, pono) |
| `rast_p17` | none | HWMCC'20: every solver timed out or returned unknown |
| `rast_p20`, `fifo_p0`, `a16_p75` | none | not in the '19/'20/'24 tables; HWMCC'25 timeouts only |
| `xepic_a12` | none known | HWMCC'25 timeouts; earlier tables not checked |
| `yosyshq_appnote_123_cv32e40x_p530` | none known | HWMCC'25 timeouts; earlier tables not checked |
| `ILA_Piccolo_{BGEU,ADD,SUB}_problem` | none known | HWMCC'25 timeouts; for BGEU, pono `bmc -k 60` found nothing (§3.7 of METHODS.md); earlier tables not checked |
| `ILA_Ridecore_JAL_problem` | none known | HWMCC'25 timeouts. QiMeng-TheoremV (arXiv:2611.36857) reported the two underlying RTL bugs (its B1, B3) but not a counterexample for this benchmark; see `RIDECORE.md` §7 |
| `benchmarks_initial_output_btor2_example_{10,82,95}_miter_miter` | none | only in the HWMCC'25 tables, where every configuration returned none or unknown |
| `geo2_ll2_unwindbound1`, `prodbin_ll_unwindbound50`, `fermat1_ll` | true (expected) | sv-benchmarks `.yml` labels (below); individual SV-COMP tool results not checked |

## Expected verdicts (SV-COMP-derived files)

These come from the `.yml` task files in sv-benchmarks
(`gitlab.com/sosy-lab/benchmarking/sv-benchmarks`, branch `main`), for property `unreach-call`.

| File | Expected | Lean result |
|---|---|---|
| `Mono6_1` | false (unsafe) | proved unsafe |
| `geo2_ll2_unwindbound1` | true | proved safe |
| `prodbin_ll_unwindbound50` | true | proved safe |
| `fermat1_ll` | true | proved safe |
| `sqrt_Newton_pseudoconstant` | true | open |
| `Problem13_label56` | true | open |
| `Problem13_label59` | true | open |
| `Problem15_label46` | true | open |
| `Problem17_label22` | true | open |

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
- **Design-aware Houdini templates (`rast_p17`, `rast_p20`):** generic templates (constants,
  pair equalities) failed. What worked was reading the Yosys source comments in the BTOR2 file
  to identify each register's role, then generating candidates from those roles. The
  `rast` design is a rasterizer: a bbox pipeline (R11 → R12 → R13) feeding a test iterator
  that steps a sample point through the box by `2^(7+subSample)`. The roles were:
  - per stage: the box corners `ll` and `ur`, and the stage's valid bit;
  - the iterator's sample point.

  The 99 candidates were:
  - grid alignment of each coordinate, per `subSample` value;
  - `0 ≤ c ≤ 2^19`;
  - `valid → ll ≤s ur`;
  - `TEST → ll ≤s sample ≤s ur`.

  83 survived and implied safety; minimizing cut them to 39 (p17) and 40 (p20). The
  property holds because the corners are grid-aligned, so the iterator hits `ur_x` exactly
  instead of skipping past it and wrapping.

  The generated `rast_*_sys` definition alone needs `set_option maxRecDepth 100000` at file
  level. `tools/smt2lean.py` converts the invariant to Lean, including `extract` and
  `bvsle`.
- **The design's own formal assertions (`dspfilters_fastfir_second_p10`):** the BTOR2 came
  from ZipCPU's `fastfir.v`. HWMCC made one assertion the `bad` and the others
  `constraint`s, so the PHASE_TWO "internal pipeline state" assertion in the Verilog was
  the missing strengthening. Houdini over candidates from it (keyed on
  `f_counts_since_impulse`) left one gap: the bad CTI needed a negative tap. A concrete
  simulation showed that is unreachable once the counter passes 1, because a negative tap
  with a zero sample violates the abstract multiplier's sign assumption. Adding
  `c ≥ 2 → tap ≥ 0` gave a 337-conjunct invariant. The Lean proof needs `TransSys.Constraint`
  in the `simp only` set and file-level `maxHeartbeats 0`; it checks in about 95 s. See
  METHODS.md §3.5.
- **A protocol's own safety argument, written over message "slots" (`pgm_protocol_8_prop6_func_interl`):**
  BEEM PGM multicast, property "RN channel never reaches 7 NAKs". Mined pair relations and
  blocking cubes from the 3M-state reachable set never converged. What worked was the DVE
  source plus a timing argument:
  - the receiver's `RXW_LEAD` trails `TXW_LEAD` by at most 4, because the latest SPM carries
    `TXW_LEAD − c` and an SPM is in flight ≤ 6 ticks while advances need `x ≥ 5`;
  - RN holds strictly increasing NAKs in `[TXW_LEAD − 4, RXW_LEAD]`, so at most 5.

  Each fact is stated per slot (channel entry, element- or receiver-held message) with
  elapsed time `base − time`, reading fields through the channel processes' handshake
  states. The reachable set only *tests* candidates. Houdini over the design facts plus
  well-formedness helpers went SAFE after 7 CTI fixes; 781 conjuncts after unsat-core
  minimization, about 20 s in Lean. See METHODS.md §3.6.
- **Understanding the design, refined with counterexamples to induction (CTIs) (`a16_p75`):**
  the BTOR2 has no names. Reading the next-state functions showed a 4-entry instruction-fetch
  line buffer:
  - Each entry has valid, stale and 2-bit word-offset fields, a 4-bit age row and a 32-bit line
    address. Entries are allocated thermometer-style, and the oldest ready entry is picked
    with an age matrix.
  - A fetch-address register `s_80`, the PC `s_0`, and an SVA-style monitor block whose
    registers become the constraints.

  The property says the oldest ready entry's word address equals the PC's. Candidates were
  written from those roles and refined one CTI at a time:
  - Use only the *immediately* older entry when stating "consecutive lines".
  - Guard age facts by validity; age rows of invalid entries hold garbage.
  - Guard everything by the monitor bits. The environment assumptions (e.g. `i_1 → i_3`) act
    one cycle late, so a post-state reached by an illegal input only has a cleared monitor
    bit.
  - Add the constants `s_470 = s_474 = 0`; otherwise the `ite s_470 1 …` guards make the
    constraint vacuous.
  - Used-up entries can be freed out of order, so chain and frontier facts hold only for
    fresh (not used-up) entries. Add "used-up entries are older than fresh ones".
  - With no fresh entry, `s_80[31:2] = P`.
  - Add the registered check `s_476 = 1`.

  108 candidates are inductive and imply safety. Lean checks the whole file in about 10 s.
  No model checker was used to produce the invariant. See METHODS.md §3.4.
- **Reusing a proved sibling, plus a "quiet output" for a data property (`xepic_a12`):** the
  same fetch buffer as `a16_p75` (states 0–213 match index for index; 95 of a16's conjuncts carry
  over after renumbering the monitor), but the checked assertion is different: while the output
  is valid and not accepted, the upper 16 bits of a 32-bit instruction must not change.
  - The key conjunct compares last cycle's output (`s_861`) with `Q(328)`, the output the
    *registers alone* present (the next-state term evaluated on the all-zero input). In Lean that
    is a field of `xepic_a12_sys.next s qi`.
  - The CTIs led to: just-allocated entries are fresh (and have no errors or requests unless a
    branch, which forces `s_862 = 0`); the monitor's outstanding-request counter equals
    Σ (req − rcv); the age order is transitive; requests are issued and answered in age order;
    "done issuing" follows from the request count, start word, error bits and cacheability; words
    requested but not yet received carry no error; a pending upper half implies an odd PC; a valid,
    unaccepted output stays valid.
  - A random simulator of the model screened candidates before each Houdini run.
  - 251 conjuncts after minimization; Lean checks the file in about 37 s. See METHODS.md §3.4.
- **HLS miters of two copies of one design (`example_10`, `example_82`, `example_95`):**
  `canon.py` showed that A and B have the same datapath register updates. The two FSM updates
  differ as logic, but from every one-hot state both go through the same linear schedule: wait
  in state 0 for the latched `ap_start`, then 1 → … → last → 0 (44 / 43 / 46 states). The
  operands are latched once and shared by both copies.
  - Invariant: the FSMs are equal and one-hot, and for every register `r`,
    `2^k_r ≤ fsm → A.r = B.r`, where `k_r` is one past `r`'s write state. Uninitialized registers
    differ until written, and nothing is claimed in state 0.
  - Conditional writes (`if (g) r <= …`, found by `condw.py`; 2 each in 82 and 95, where `g` is a
    1-bit register) get `2^k ≤ fsm → g_A = 1 → A.r = B.r` instead: when `g` is clear, `r` keeps its
    uninitialized value, and its consumers read it only under `g`.
  - A few registers get no conjunct at all (6 in `example_95`). The copies may differ on them, but
    the difference never reaches the output.
  - `example_82` seemed to have a datapath difference. That was a naming artifact: each copy has
    4 unnamed registers, which must be paired by position.
  - `example_10` was first solved with a purely syntactic forward pass (`flow.py`). For 82 and 95
    the candidates go through Houdini (`hou.py`); a candidate drops only for the reasons above.
  - 224 / 169 / 241 conjuncts. Lean checks `example_10` in about 100 s. See METHODS.md §3.8 and
    `tools/miter/`.
- **An ILA refinement check with prophecy recorders (`ILA_Piccolo_BGEU_problem`):** the wrapper
  records the RTL fetch address one cycle after the BGEU issues, records the register file when
  the BGEU reaches stage 3 (these "recorders" are free values frozen at reset and pinned by an
  assumption, so `ILA.x1..x31` are prophecy values), and asserts `ILA.pc = recorded target` at
  retirement. The core argument is a chain of implications: if the prophecy values of rs1/rs2
  equal the values the pipeline will write back (stage-3 bypass, else the register file), the
  spec pc equals the fetch address / recorded target. Piccolo's pipeline advances in lockstep,
  which keeps the chain short. The other 246 conjuncts are control facts (e.g. branch in stage
  2 or 3 ⇒ CPU running) found by Houdini over pairwise clauses filtered with random simulation.
  287 conjuncts; Lean checks the file in about 2 minutes. See METHODS.md §3.10, `tools/pic/`.
  **ADD/SUB** reuse it: the RTL is identical node for node, the wrapper has the same shape, so the
  BGEU control facts are translated by role (`pic/rolemap.py`, `pic/xlate.py`) and only the core
  changes (`pic/gen_alu.py`): in stage 2/3, `ILA.xk` is the recorder except
  `ILA.x[rd] = rec[rs1] op rec[rs2]`; the stage-2 result is `op` on the stage-3-bypassed register
  file, the stage-3 result is `op` on the register file; after retirement `ILA.xk = arr[k]`.
  451 conjuncts each, about 2.5 minutes in Lean.
- **A core's own RTL, read from the source, for an SVA property (`yosyshq_appnote_123_cv32e40x_p530`):**
  the property is the cv32e40x sequencer assertion `a_max_seq_len_pop`
  (`valid_i && seq_instr == POP |-> instr_cnt_q < 14`). The BTOR2 is a yosys `clk2fflogic`
  model (clock and reset are inputs fixed by constraints; each register is a Q/D pair) with no
  register names, so roles came from the public RTL (sequencer, alignment buffer, prefetcher,
  OBI interface, MPU, sleep unit, controller) matched against the next-state logic.
  - Facts are stated over each register's *visible* value, i.e. its next-state term with
    clk/rst taken from the state (`Vs s := sys.next s (qi s)` in Lean), and the invariant is
    `constraint(s, qi s) → Core s`, because the testbench's bus assumptions are registered.
  - The counter argument: IDLE ⇒ `cnt = 0`; PUSH/POP ⇒ `1 ≤ cnt < regs(rlist)`; RA ⇒ `regs`;
    SP ⇒ `regs+1`; A0/RET ⇒ `regs+2`/`regs+3`, with `regs ≤ 12`, all relative to the
    instruction stored at `resp_q[rptr]` (which the buffer keeps while a sequence runs).
  - Keeping that word in place needs the buffer bookkeeping: FIFO shape, an exact parse of the
    stored halfwords (instruction count and `aligned_q`/`complete_q`), `count + 2·live ≤ 4`,
    `words + live ≤ 3`, `outstanding = OBI-granted + held request`, flush/kill and pointer-fetch
    modes, and sleep-unit facts (a gated core has nothing outstanding and is in SLEEP).
  - 104 candidates after about ten CTI-driven fixes, all inductive; 93 after minimizing; Lean checks the file in
    about 5.5 minutes. See METHODS.md §3.9 and `tools/cv/`.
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

- **Expected:** safe. The sv-benchmarks `sqrt_Newton_pseudoconstant.yml` gives `expected_verdict: true` for `unreach-call`.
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
- **Expected:** safe for all four. The sv-benchmarks `.yml` files give
  `expected_verdict: true` for `unreach-call` (old filenames `Problem*_label*_true-unreach-call.c`),
  so each needs an invariant, not a counterexample. Step 3 below won't apply.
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

### Processor refinement checks (2024/hkust/refinement_checking)

| File | States | Inputs |
|---|---|---|
| `ILA_Flute_BGEU_problem`, `ILA_Flute_BLT_problem`, `ILA_Flute_SRAI_problem`, `ILA_Flute_XORI_sanity` | 2,568 | 221 |

- **Design:** an instruction-level-abstraction (ILA) refinement check that a RISC-V core
  (Flute, Piccolo or Ridecore) implements one instruction according to its spec.
- **Translator note:** the Flute files have 512-bit constants that `baa` couldn't print in
  decimal. `patronus-lean` now prints constants wider than 128 bits in hex (`0x…#w`).
- **Why it's hard:** the invariant has to describe the whole pipeline: in-flight
  instructions, register-file consistency and the commit point. The Lean files are
  0.6–2.3 MB, and a single `bv_decide` call on the full transition relation is probably
  intractable.
- **The three Piccolo benchmarks (BGEU, ADD, SUB) are proved** and no longer counted here
  (METHODS.md §3.10, tools in `tools/pic/`). Flute is the 5-stage version of the same CPU family
  (2.2 MB); the Piccolo recipe is the starting point for it.
- **Ridecore (`ILA_Ridecore_JAL_problem`, 1,241 states, 381 inputs) is unsafe, proved in Lean
  (2026-12-07)**, and no longer counted here. Two RTL bugs combine:
  - a misprediction kill that ignores `specbit`;
  - free-list recovery that fails when the youngest branch in a full window mispredicts.

  Together they let a stale instruction overwrite the tracked JAL's result. `bad` is reached at
  step 62. The proof is kernel-checked; see `RIDECORE.md`, with tools in `tools/rc/cex/`.
- **Possible approach:**
  - Follow the ILA methodology: write refinement maps and per-stage invariants ("the stage-k
    valid bit implies its contents match the spec"), as in the solved
    `ILA_AES_LOAD_problem`.
  - Use a cone-of-influence reduction before calling `bv_decide`.
  - Split `inv_step` per conjunct, unfolding only the next-state fields each conjunct
    mentions.

### `yosyshq_appnote_123_cv32e40x_p228`, `_p88` (2024/yosyshq): ~640–710 states

- **Size:** the Lean files for p228 and p88 are about 22 MB each, the largest in the set
  (the BTOR2 is about 620k lines). Their sibling p530 (0.4 MB) is proved; see above.
- **Design:** the CV32E40X RISC-V core with SVA properties from YosysHQ appnote 123. These
  files also needed the hex-literal translator fix.
- **Why it's hard:** at 22 MB, just elaborating the file in Lean is a challenge. Expect very
  long `whnf` and `simp` times before any decision procedure runs. The properties are deep
  pipeline invariants.
- **Elaboration test (2026-12-06):** with `maxRecDepth 100000` / `maxHeartbeats 0`, p88's
  definitions alone ran 30 minutes and reached 18 GB before being stopped on a 28 GB machine
  (without the options it fails in 45 s on `maxRecDepth`). One p88 Python simulation step is
  ~0.2 s at ~4 GB. A proof needs a much larger machine or a translator that shares subterms.
- **Possible approach:**
  - First make sure the file elaborates (it may need `maxHeartbeats 0` and more stack). The
    translator could emit shared subterms as top-level `def`s instead of one giant `let`
    chain.
  - Then reuse the p530 approach (`tools/cv/`): the same core and clk2fflogic encoding, so
    `bt.py`/`vp.py` (visible-value printer), `sim.py`/`gen_in.py` (constrained random
    simulation) and `cvm.py`/`hou.py` (Houdini over visible values) apply directly; only the
    property-specific facts change.

### `yosyshq_appnote_123_veer_p7` (2024/yosyshq): 2,988 states, 2.6 MB Lean

- **Design:** the VeeR RISC-V core with an appnote-123 property. The same challenges as
  cv32e40x apply, with even more state.
- **Possible approach:** cone-of-influence reduction plus Houdini on the reduced design;
  the property may be local, for example a single-module protocol check.

---

## Tooling notes

All helper scripts are in the repo's `tools/` directory; `tools/AGENTS.md` describes each one:

- `apply.py`: re-translates a file fresh and inserts a proof template. Template lines of
  the form `--sub: .f=.«long name»` give short field aliases.
- `check.sh`: compiles a file, prints the axioms of its top-level theorems, and reports
  errors, `sorry` and any `trace_safe_iff_safe` use.
- `houdini.py`, `lean2smt.py`, `inv2lean.py`: see `../../INVARIANT_SEARCH.md`. Houdini
  crashes with `(and true)` when every candidate is eliminated; that just means no
  invariant was found.
- Pono is built at `patronus-benchmarks/model_checkers/pono/build/pono` (engines `bmc`,
  `ind`, `ic3bits`, ...). Engines that need MathSAT (`ic3ia`) aren't available.

# Methods: finding and proving HWMCC'25 `wordlevel-bv` properties in Lean

This page explains how the proofs in this directory were found and checked, and lists every
tool used or written along the way. `UNSOLVED.md` covers status and the open problems.

## 1. Goal and ground rules

Each benchmark is a BTOR2 file from
`patronus-benchmarks/benchmarks/hwmcc25/bv/<path>`, listed with track `wordlevel-bv` in
`hwmcc25-unsolved-btor2-cert.csv`. `btor2lean` turns it into a Lean file with:

- `structure State`, `structure Input`, and `X_sys : TransSys State Input State` (fields
  `init`, `next`, `constraint`, `bad`);
- two theorems: `X_safe : X_sys.safe` and `X_trace_safe : trace_safe X_sys`.

Rules followed throughout:

- **No `trace_safe_iff_safe`.** The two theorems are proved independently:
  - safe systems: `TransSys.safe_of_inv` and `Trace.safe_of_inv`, which take the same three
    lemmas;
  - unsafe systems: one concrete counterexample run, used once for `safe` and once for
    `trace_safe` through `TransSys.trace_runTrace`.
- **Unsafe benchmarks:** the generated theorems are false, so they are replaced by
  `¬ X_sys.safe` and `¬ trace_safe X_sys`. This was agreed with the user.
- **Every result is checked by Lean.** External tools (SMT solvers, model checkers, search
  scripts, explicit-state exploration) only *propose* invariants or counterexamples. A bug in
  any of them can make a proof attempt fail, but cannot produce a wrong proof.

## 2. Proof shapes

### Safe: an inductive invariant

```lean
def Inv (s : State) : Prop := ...
theorem inv_init : ∀ s i, X_sys.Init s i → X_sys.Constraint s i → Inv s
theorem inv_step : ∀ s s' i, Inv s → X_sys.Constraint s i → X_sys.Trans s s' i → Inv s'
theorem inv_safe : ∀ s i, Inv s → X_sys.Constraint s i → ¬ X_sys.Bad s i
theorem X_safe       : X_sys.safe    := X_sys.safe_of_inv Inv inv_init inv_step inv_safe
theorem X_trace_safe : trace_safe X_sys := Trace.safe_of_inv X_sys Inv inv_init inv_step inv_safe
```

Each lemma is closed by: `rintro`, then `simp only [X_sys, Inv, TransSys.Constraint, ...]`,
then `bv_decide`.

- `s` is kept abstract (no `cases s`). `simp` reduces projections of the next-state
  structure literal, and `bv_decide` treats `s.field` as an atom.
- `bv_decide` checks CaDiCaL's LRAT certificate inside Lean. Its proofs depend on one
  auxiliary axiom per call (`…_native.bv_decide.ax_…`, i.e. `Lean.ofReduceBool`), so the Lean
  compiler is part of the trusted base. Every proof in the repo shares this.

### Unsafe: a concrete counterexample

The proof defines `cex_o : State` (the oracle for uninitialized registers) and
`cex_inp : Nat → Input`, then proves:

- `validUpTo cex_o cex_inp n`, which is often `fun _ _ => rfl` when `constraint` is `true`;
- `Bad (run cex_o cex_inp n) (cex_inp n)`, by `decide` or `rfl`.

The template comes from `patronus-solved/microban_44.lean`.

## 3. Techniques

### 3.1 Nonlinear invariants: `grind` for the algebra, `generalize` for `bv_decide`

**Used for:** `geo2_ll2_unwindbound1`, `prodbin_ll_unwindbound50`, `fermat1_ll`.

`bv_decide` can't prove facts about 64-bit products: multiplier equivalence is hard for
SAT. The fix splits the work:

1. Define the arithmetic part of the invariant as a separate predicate, e.g.
   `P x y z a b := z + x*y = sext a * sext b`.
2. Prove one lemma per edge of the control-flow graph ("this edge preserves `P`"), including
   initialization and edges that change nothing. Each is an implication over field values,
   proved by `subst` and `grind`; `grind`'s ring solver works over `BitVec w` as a
   commutative ring.
3. In `inv_step`, instantiate those lemmas with `s.f` and `(X_sys.next s i).f` and add them
   as hypotheses.
4. `generalize (X_sys.next s i).f = f'` for every relevant field.
5. Unfold `X_sys`. This must happen *before* the next step, or products that only appear
   after unfolding don't get replaced.
6. `generalize` every product (`s.x * s.y = M`, `x' * y' = M'`, ...) into a fresh variable.
7. `bv_decide` now sees only linear bit-vector logic plus implications between atoms.

Pitfalls found the hard way:

- If any edge lacks its own lemma, `bv_decide` returns a counterexample in which the
  generalized product atoms are unrelated. Stutter edges and initialization edges need
  lemmas too.
- Shifts in the translator's text (`x <<< 2`) can be bridged to `4 * x` by a separate
  `bv_decide` lemma (`Qt_iff` in `fermat1_ll`) that also generalizes the squares.

### 3.2 Very long counterexamples: closed-form runs and induction

**Used for:** `Mono6_1`, which has a 10,000,003-step counterexample. No BMC engine can
reach that depth.

1. Describe the loop-head state as a function of the loop counter `x : BitVec 32`
   (`loopSt x`), together with the input that advances it (`loopInp x`).
2. Prove a single step lemma with `bv_decide`, assuming `x < 10^7`:
   `next (loopSt x) (loopInp x) = loopSt (x+1)`.
3. Lift it by induction on `k : Nat`: `run (k+2) = loopSt (ofNat k)` for `k ≤ N`. This
   needs `ofNat (k+1) = ofNat k + 1` and the range side condition (proved with `omega`).
4. Check the short prefix and the final step with `rfl` or `decide`. `State` has no
   `DecidableEq`, so state equalities use `rfl`.

### 3.3 Large SAT queries

**Used for:** `fifo_p0`. The invariant says every occupied FIFO slot holds a good packet,
where "good" means popcount(tag) = 2 and popcount(val) = 64.

The obligations are correct but heavy. They needed:

- `bv_decide (config := { timeout := 3000 })` (the default limit is 10 s);
- `set_option maxHeartbeats 0 in` for the step lemma;
- `set_option maxRecDepth 100000` for the step lemma.

The check takes about 8 minutes. The hard part is the read path: a variable shift of a
1924-bit vector followed by a popcount.

### 3.4 Houdini with design-aware templates

**Used for:** `rast_p17`, `rast_p20`.

Houdini finds the largest inductive subset of a fixed candidate set; see
`../../INVARIANT_SEARCH.md`. On `rast`, generic templates failed:

- constants and per-register bounds didn't imply the property;
- k-induction to depth 25 failed;
- BMC to depth 60 failed.

What worked was reading the design first:

1. **Recover register roles from the Yosys comments in the BTOR2 file.** Lines like
   `; ./rast.sv:2509` and cell names such as
   `dut.bbox.d_bbx_f3...` or `dut.test_iterator.d303...` show which state is which.
   Here that gave:
   - a bbox pipeline R11 → R12 → R13 (stored in the halves of the 48-bit registers, then
     24-bit registers);
   - a test iterator that holds the box and a sample point;
   - a valid bit for each stage, and a latched `subSample` value that sets the step
     `2^(7+ss)`.
2. **Write candidates in terms of those roles** (`rast_cands.py`), 99 in total:
   - each coordinate is aligned to the grid, for each `ss` value;
   - each coordinate is in `0 ≤ c ≤ 2^19`;
   - `valid → ll ≤s ur` for each stage;
   - `TEST → ll ≤s sample ≤s ur` for the iterator.
3. Houdini kept 83 candidates that are inductive and imply the property. `MINIMIZE=1` cut
   them to 39 (p17) and 40 (p20).
4. `smt2lean.py` turns the SMT candidates into a Lean `Inv` (handling `extract`, `bvsle` and
   implications). The generated `rast_*_sys` definition alone needs file-level
   `set_option maxRecDepth 100000`.

#### Unnamed designs: CTI-driven refinement (`a16_p75`)

`a16_p75` (2024/hkust/x-epic) has no register names, and pono timed out. **Model checkers
were deliberately not used to produce the invariant**: no tool solved this benchmark, and the
goal is an invariant that is understood. The workflow:

1. **Recover the structure from the next-state functions.** Dump every state's next-state
   function in compact form, with `concat` chains of single-bit states folded into
   `CAT[...]` (`a16/nexts.txt`). Expand selected helper terms one level at a time
   (`a16/show.py`). This showed:
   - write enables shared by groups of registers, which are entries of a 4-entry buffer;
   - thermometer allocation (entry `k` only when entries `< k` are valid);
   - a 4×4 age matrix picking the oldest ready entry;
   - per-entry 2-bit word offsets that start at address bit 2 and count consumed words;
   - stale bits set on a redirect;
   - a next-line fetch address `s_80`;
   - a PC `s_0` that advances by 1 or 2 halfwords.

   States `470–485` are an SVA-style monitor. `476` is the checked assertion (registered, so
   `bad = ¬s_476`). The others record the previous cycle's environment assumptions, and the
   `constraint` requires them to be 1.
2. **Write candidates from the roles** (`a16/gen.py`), as word-level facts over
   reconstructed fields (a 32-bit address from 32 single-bit states, offsets, age rows):
   - the property per entry;
   - age-matrix shape;
   - consecutive lines in age order;
   - the frontier `s_80 = (youngest line + 1) << 3`;
   - offsets.
3. **Refine one CTI at a time.** `hlog.py` is a Houdini that logs which candidate drops in
   each round. `ctiq.py` prints the counterexample to induction for one candidate as a
   per-entry table (valid, stale, offset, age row, address, line, PC, `s_80`). Each CTI
   showed one wrong belief about the design:

   | CTI showed | Fix |
   |---|---|
   | Entry compared with a non-adjacent older entry | Only the *immediately* older live entry |
   | Invalid entries keep stale age rows | Guard age facts with the entry's valid bit |
   | A redirect without `i_3` allocates from the old `s_80` | That input violates an assumption that is checked one cycle late (`s_480`), so guard every candidate with all monitor bits |
   | `s_470 = 1` makes most of the constraint vacuous | Add `s_470 = 0` and `s_474 = 0` |
   | A used-up oldest entry, a consumed younger one | "Younger offset is 0" only if the immediately older entry isn't used up |
   | Used-up entries freed out of order | Chain and frontier facts only for fresh entries, plus "used-up entries are older than fresh ones" |
   | Empty buffer | `s_484 ∧ no fresh entry → s_80[31:2] = P` |
   | Invariant inductive but `bad` not excluded | Add the registered check `s_476 = 1` |

4. **Lean.** `smt2lean2.py` converts the 108 surviving candidates and infers widths for
   `concat`, `bvadd` and `zero_extend`. The template is the same as for `dspfilters`
   (`TransSys.Constraint` in the `simp only` sets, file-level `maxHeartbeats 0`), and the file
   checks in about 10 s.

#### Reusing a sibling's invariant, and data properties (`xepic_a12`)

`xepic_a12` has the same fetch buffer as `a16_p75`, plus a 64-bit data path: line fills from
two tag-matched cache ports (`i_4`–`i_7`, a one-cycle lookup flagged by `s_77` for entry `s_78`),
and 32-bit bus words (`i_13`, `i_14`) with a bypass to the output. Its assertion (`s_484`, with
`s_483 ≡ 0`) says: if last cycle's output was valid and not accepted (`s_862`), and no error was
seen since the last branch (`s_853`), then a 32-bit instruction's upper half equals last cycle's
(`s_861`).

1. **Reuse.** The a16 candidates were renumbered (a16 `s_484` → `s_853`, `s_476` → `s_484`, new
   monitor bits) and 95 of them were still inductive.
2. **Quiet output.** The property relates an input-dependent output to a register. The invariant
   states instead that `s_861` equals what the registers present on the all-zero input
   (`Q(t)` = helper `s_tN` with all inputs 0; `xa/hou.py` declares these as shared SMT
   `define-fun`s). Then the CTIs are about why a real input could change the output (a late
   line hit, a bypassed word, a misrouted response), and each one points to a missing design fact.
3. **Simulation before SMT.** `xa/sim.py` compiles the SMT model to Python. `xa/simchk.py` runs
   random traces with inputs biased toward tag hits and responses, resampling inputs that would
   break the assumption monitors. It drops every candidate violated on a reachable state.
   `xa/ctiat.py` replays Houdini until a given candidate drops and prints its CTI against the set
   alive at that point.
4. **Facts found from CTIs:** see UNSOLVED.md. The less obvious ones: the age matrix must be
   *transitive* (a16 only needed antisymmetry); an error bit makes an entry "ready" for selection
   but not "available", so allocation errors only occur on branch allocations; cacheable entries
   fetch the whole line critical-word-first, so only non-cacheable entries have
   `start + req ≤ 2`.
5. **Lean.** `xa/tolean.py` writes `qi` (the all-zero `Input`), `Nq s := xepic_a12_sys.next s qi`
   and the 251-conjunct `Inv`. With `Nq` and `qi` in the `simp only` sets, `bv_decide` checks all
   three lemmas; the file checks in about 37 s.

**General lessons:**
- In HWMCC files built from SVA monitors, assumptions about inputs show up as monitor
  registers one cycle later, so the invariant must be guarded by them.
- When the reachable states contain garbage fields (invalid entries), guard every fact by the
  owning valid bit.

### 3.5 Invariants from the design's own formal assertions

**Used for:** `dspfilters_fastfir_second_p10` (ZipCPU's `fastfir.v`, 16 taps). pono BMC and
k-induction both timed out.

Many HWMCC hardware benchmarks come from designs with SymbiYosys properties. The author
usually wrote extra `assert`s to make induction pass. HWMCC splits each assertion into its
own benchmark: one becomes `bad`, and the others become `constraint`s on the current state.
So the extra assertions are available in the source but missing from the invariant.

1. **Get the source.** The BTOR2 names (`FILTER[k].tapk.o_acc`, `f_counts_since_impulse`,
   `$past$fastfir.v:148`) gave the repository and file. The `ifdef FORMAL` section of
   `fastfir.v` contains the property (`o_result == tapout[...] << f_zeros` after an
   impulse) and a PHASE_TWO assertion about every pipeline stage.
2. **Map Verilog to the Lean state.**
   - `f_impulse = $anyconst` is `_state_0`, initialized from `o`.
   - `result[m+1]` is `FILTER[m].tapk.o_acc`; `tapout[j+1]` is `FILTER[j].tapk.tap`.
   - The formal build replaces the multiplier with `abs_mpy`. Its output is a fresh input
     each cycle (`_state_k`). Its guarantees are constraints: the product is 0 if either
     operand is 0, its sign is the XOR of the operand signs, and it is exact when an
     operand is a power of two.
3. **Write candidates from the assertion** (`dsp/gen.py`), keyed on
   `c = f_counts_since_impulse`, with `V(tap, imp)` the exact product as an `ite` over the
   18 legal impulse values:
   - `c = 1 → product_k = V(tap_k, imp)`, and `c = 1 → o_acc_k = 0`;
   - `c ≥ 2 → product_k = 0`;
   - `c = c₀ → o_acc_k = sext(V(tap_(k−c₀+2), imp))`, or 0 when `k < c₀−2`;
   - `f_counts_to_clear ≠ 16 → product_k = 0`;
   - `c ≤ 17`.
4. **Houdini and a CTI.** All structural candidates survived, but they didn't imply
   safety. In the bad CTI, the accumulator held the correct signed product. `bad` compares
   it against a *zero-extended* tap, so the CTI needed a negative tap. Simulating that
   scenario step by step with bitwuzla (`dsp/sim.py`) showed the step was *infeasible*.
   Without reset, a negative tap and a zero sample violate the `abs_mpy` assumptions (the
   product must be 0, but its sign must be 1). Advancing `c` past 1 needs a zero sample. So
   the missing lemma is `c ≥ 2 → tap_j[8] = 0` for every tap. With it, Houdini reports SAFE.
   Dropping the `delayed_sample` facts and one redundant guard leaves 337 conjuncts.
5. **Lean** (`dsp/gen_lean.py` writes the proof file).
   - `def V` keeps the invariant readable; `simp only [..., V]` unfolds it for `bv_decide`.
   - `TransSys.Constraint` must be in every `simp only` set. Otherwise `bv_decide` ignores
     the constraint hypothesis and reports spurious counterexamples (here an illegal
     `f_impulse = 255`).
   - The system definition needs file-level `set_option maxHeartbeats 0`; otherwise the
     compiler times out on it.
   - The whole file checks in about 95 seconds.

**General lesson:** for a benchmark from an open-source formal testbench, read the
original `ifdef FORMAL` block first. When a CTI looks like a real bug, simulate it from
`init` before trusting it: `constraint`s can make apparently legal states unreachable.

### 3.6 Protocol models: explicit-state exploration to check, the protocol's own argument to prove (`pgm`)

**Used for:** `pgm_protocol_8_prop6_func_interl`, a BEEM protocol model (sender, clock,
network element, receiver and four timed FIFO channels, interleaved). Houdini with bound
templates (2,440 candidates), pono k-induction, and cube-based strengthening from the reachable
set (below) all failed. The proof came from writing down *why* the protocol is safe.

1. **Check the step semantics with SMT** (`smtq.py`): a valid step fires exactly one
   transition input `f###`, and `dve_invalid` is absorbing. The BEEM encoding stores each
   variable XOR'd with its initial value (all-zero *is* the initial state), and a process's
   initial location is encoded by its location bit being 0.
2. **Compile the BTOR2 to C and run BFS** (`btor2c.py`, `bfs.c`): 3,069,390 reachable states
   in 2 minutes, equal to the published BEEM count. `bad` is unreachable. This agrees with
   `expected-results.txt` in the 2012 `beem-btor` archive (shipped in HWMCC'19's
   `beem_btor.tar.xz`), which lists `pgm_protocol.8.prop6: safe` from an explicit-state
   model checker. So the verdict was already known; what was new is an inductive invariant.
   The reachable set (`states.bin`, decoded by `cols.py`) is used only to *test* hand-written candidates before
   any SMT call (`prune.py`), never to generate them.
3. **Dead end: mined lemmas.** `cegar.py`/`cegar2.py` strengthened with value-pair relations
   and 3-variable blocking cubes from the reachable set. The cube count grew linearly
   (445 cubes at round 713) without converging: cubes don't capture timing.
4. **Get the source.** The BEEM archive (paradise.fi.muni.cz/data/beem_models_data.tar.gz)
   has `pgm_protocol.8.dve`; property 6 is "receiver in `r4` and `RN_size ≥ 7`".
5. **The protocol argument** (`pgm2/views.py`, about 400 conjuncts once unrolled over slots):
   - *Lag.* `RXW_LEAD` is at least the value of the last SPM the receiver processed. The
     sender's latest SPM carries `TXW_LEAD − c`. If it is delivered, `TXW_LEAD − RXW_LEAD ≤ c`;
     if it is in flight, the previous SPM (3 advances earlier) was delivered, so the lag is
     at most `c + 3`.
   - *Timing.* A message is in flight at most 6 ticks (3 per hop; the clock cannot tick while
     a message is due). Each `TXW_LEAD` advance (and each window-trail step once
     `TXW_LEAD = 12`) needs `x ≥ 5` and resets `x`. So for every in-flight SPM with elapsed
     time `E`: `x ≤ E` with no reset since, or `x + 5 ≤ E` with one; never two. Hence `c ≤ 1`
     while an SPM is in flight, and the lag is at most 4.
   - *NAKs.* The receiver enqueues NAK `RXW_LEAD+1` and then increments `RXW_LEAD`. So RN holds
     strictly increasing values `≤ RXW_LEAD`, each `≥ TXW_LEAD − 3` when inserted. A NAK lives
     at most 3 ticks, so `TXW_LEAD` advances at most once meanwhile: `v ≥ TXW_LEAD − 3`, or
     `v ≥ TXW_LEAD − 4 ∧ x ≤ E`. Five distinct values fit in `[TXW_LEAD − 4, TXW_LEAD]`, so
     `RN_size ≤ 6`, and `bad` is unreachable.
   - *Message views.* Each fact quantifies over "slots": channel entries, the element's held
     message and the receiver's held message, with elapsed time `base − time`. The channel
     processes hand a 3-field message over in 3 synchronous steps and shift `buf_0`, `buf_1`,
     `buf_2`, then the times, at different steps, so each slot's fields are read through an
     `ite` on the channel's location (`chan_slots`).
6. **Helpers and refinement.** Well-formedness facts (`helpers.py`: handshake coupling between
   sender/element/receiver and channel locations, in-progress message fields, times ≤ 3,
   sequence bookkeeping `TXW_TRAIL = max(1, TXW_LEAD − 4)`), plus each variable's observed
   range (`ranges.py`). Houdini (`run.sh` → `hlog.py`) then showed which design facts broke
   first, and `ctiat.sh` printed each CTI against the candidates alive at that point. Fixes, in
   order: the `out_k` shift order of the trail field; `close ≤ 1`; that the close SPM needs
   `TXW_TRAIL = 13`, which needs window-trail steps that also reset `x`; and `c = 3 → x = 0 ∧
   TXW_TRAIL = 8` at `TXW_LEAD = 12`. Seven iterations reached `SAFE` with 935 conjuncts.
7. **Lean.** `minimize.py` closes the safety unsat core under "premises needed at the next
   step" (781 conjuncts). `tolean.py` emits them with decoded names (`s.v ^^^ k`), and
   `bv_decide` checks `inv_init`, `inv_step` and `inv_safe`.

If the property had been reachable, the BFS parent pointers would give a shortest
counterexample, which converts directly to `cex_inp`.

### 3.7 Triage and ground truth

- **pono runs:** `bmc -k 60` (300 s) and `ind -k 25` (900 s). These established which
  benchmarks are out of reach for push-button tools; they found no new results.
- **Expected verdicts:** for SV-COMP-derived files, from the sv-benchmarks `.yml` task files
  (property `unreach-call`).
- **Competition results:** the official HWMCC'25 per-tool results
  (`hwmcc25-wordlevel-bv.csv` on Zenodo record 17428464). They confirm that no tool solved
  any of the proved benchmarks.
- **Reading the model:** abbreviating the generated Lean (regex renames of the long
  register names) and reading `bad` plus the next-state functions was always the first step.
  It identified `Mono6_1` as unsafe and gave the `fifo`, `prodbin`, `fermat1` and `geo2`
  invariants directly.

### 3.8 Miters of two copies of one design: per-register equality stages (`example_10`, `_82`, `_95`)

**Used for:** `benchmarks_initial_output_btor2_example_{10,82,95}_miter_miter` (2025/hkust).
Each miter runs two HLS outputs, `instance_A` and `instance_B`, on the same latched operands
(`op_*_internal`, set once from the inputs and then frozen). `bad` holds when both FSMs are in
their last state and the outputs differ. Houdini with plain pair equalities fails, because the
uninitialized registers make `A.r = B.r` false at the start.

1. **Compare the copies structurally** (`miter/canon.py`): hash each register's next-state DAG
   with `instance_A.`/`instance_B.` erased. Only `ap_CS_fsm` differs in all three. Unnamed states
   must be paired first: `example_82` has 4 per copy, matched by position (`ev.py`). Without the
   pairing, a datapath register looks different.
2. **Tabulate the FSMs** (`miter/fsm.py`): evaluate each FSM update on every one-hot state,
   with `ap_start` and the free `'bx` default input at both extremes. All are linear schedules
   (0 waits for start, then 1 → … → last → 0), so `A.fsm = B.fsm` and one-hot are inductive.
3. **Write stages** (`miter/stages.py`, by sampling): most registers change in exactly one FSM
   state `w`. A few (multiplier pipeline registers and the like) change every cycle.
   **Conditional writes** (`miter/condw.py`): specialize the update at `w` and look for
   `ite(g, f, r)`. Then `r` is written only when `g` holds and otherwise keeps its uninitialized
   value. The consumers read it under `g` too (for example `ite(ret_V_117, sub_ln1345, 0)`).
4. **Candidates and Houdini** (`miter/hou.py`): one threshold candidate per register,
   `2^k ≤ fsm → A.r = B.r`. Each conditional write also gets `2^(w+1) ≤ fsm → g_A = 1 → A.r = B.r`.
   `k` is the syntactic pass's threshold (`flow.py`, below) when it has one. Otherwise `k` is
   `w+1` for a register written only in state `w`. For a register updated every cycle, `k` is one
   past the largest threshold of the registers it reads. Houdini keeps the inductive ones. Each
   conjunct says what the schedule does: once a value has been computed from equal operands in
   this run, the copies agree on it. Dropped candidates were the unguarded forms of conditional
   writes, and registers whose difference is masked before the output (6 in `example_95`).
   - **Only one threshold per register.** Offering every threshold for the every-cycle registers
     made `example_10`'s first query too hard for bitwuzla. So did `w+1` for registers that only
     become equal later, because a sat query on these designs is much slower than an unsat one.
   - **List candidates by threshold.** bitwuzla is very sensitive to assertion order. In register
     order, the same (true) consecution query for `example_10` ran over 10 minutes without
     finishing. Sorted by threshold, it takes about 20 s. Model production is requested only after
     a sat answer.
   - `example_10` has no conditional writes, and a purely syntactic forward pass (`miter/flow.py`)
     was enough: constant-fold each update at `fsm = 2^s`, then check that it reads only shared
     states and registers already equal. That pass fails on 82 and 95 because of the conditional
     writes.
5. **Check** (`miter/chk.py`, bitwuzla), then `miter/tolean.py`. The plain
   `simp only [...]; bv_decide` lemmas check in Lean; for `example_10` this takes about 100 s.
   The multipliers in the step obligation were not a problem.

`miter/run.sh NAME` runs steps 1–5. It reproduces all three invariants, in about 1 / 0.5 / 6 minutes
(`example_10` / `_82` / `_95`).

### 3.9 A processor core from its public RTL: clk2fflogic models and visible values (`cv32e40x_p530`)

**Used for:** `yosyshq_appnote_123_cv32e40x_p530`. The property is the sequencer assertion
`a_max_seq_len_pop`: `valid_i && seq_instr == POP |-> instr_cnt_q < 14`. A Zcmp `cm.pop` emits
up to 12 s-register loads, `ra` and the stack-pointer update, so the counter stops at 13.

1. **Read the encoding.** The BTOR2 is a yosys `clk2fflogic` model with almost no names:
   - The clock (`IN7`) and `rst_n` (`IN21`) are inputs, fixed by constraints to
     `formal_setup_inst.clk` (toggles every step) and to "reset counter = 0".
   - Every register is a pair: Q (uninitialized) and D (last step's sampled input). Its value
     in a step is `rst ? (past_rst ? 0 : (edge ? D : Q)) : 0`, which is exactly Q's next-state
     term. That term is the register's **visible value** `V(Q)`. The core runs on a gated clock
     (sleep unit latch); the testbench monitors run on the ungated one.
   - Other constraints are the testbench's bus assumptions (`rvalid` only when its OBI counter
     is nonzero, address/payload stability, tie-offs). They are registered, so an illegal input
     only shows up in the next state.
   `cv/bt.py` and `cv/vp.py` print BTOR2 nodes, with visible values substituted as `V<id>`.
2. **Get the roles from the RTL.** The sources (sequencer, SVA file, alignment buffer,
   prefetcher, OBI interface, MPU, sleep unit, controller FSM) are public on GitHub. Each role
   was matched to a register by its next-state logic:
   - sequencer: state `108866`, counter `401536`;
   - alignment buffer: `valid_q` `107504`, `rptr` `107492`, `wptr` `493956`, `resp_q`
     `107480`, `addr_q` `15957`, `instr_cnt` `16433`, `pop_q` `16440`, `aligned_q`/`complete_q`
     `493787`/`493906`, `n_flush` `108097`, `outstanding` `16415`, pointer flags,
     `ptr_fetch_accepted` `16423`;
   - prefetcher state `16119`, OBI REGISTERED `16532`, MPU state `16514`;
   - testbench OBI counter `859869`, controller FSM `13732`;
   - sleep unit: `core_busy_q` `107359`, `fetch_enable_q` `16094`.
   `cv/rtlchk.py` checks the RTL-level argument on simulated runs before any SMT.
3. **Simulate under the assumptions** (`cv/sim.py` compiles the BTOR2 to Python;
   `cv/gen_in.py` and `gen3.py` generate inputs). Random inputs break the assumptions within a
   few cycles. What works:
   - hold inputs over a whole clock period;
   - look ahead two steps;
   - resample only the inputs in a failing assumption's cone (as a group: previous value, zero
     or random);
   - force the tie-offs to 0;
   - bias instruction words toward push/pop/move encodings.
   Simulation only screens candidates (`cv/simchk.py`).
4. **Invariant shape.** `Inv s := constraint(s, qi s) → Core s`, where `qi s` is the input with
   clk/rst taken from the state and every other input 0, and `Core` is stated over
   `Vs s := sys.next s (qi s)`. `cv/cvm.py` builds the matching SMT query: a second copy of the
   design for the post-state, with fresh inputs `j_k`, so that `V` can be evaluated in both
   states.
5. **Candidates** (`cv/gen.py`) and the CTIs that shaped them (`cv/cti.py`, `cti2.py`):
   - *Sequencer:* IDLE ⇒ `cnt = 0`. In any other state, the word at `rptr` is valid, has no
     pointer flag, and decodes to the matching instruction class. PUSH/POP ⇒
     `1 ≤ cnt < regs(rlist)`; RA ⇒ `regs`; SP ⇒ `regs+1`; A0 ⇒ `regs+2`;
     RET ⇒ `regs+2`/`regs+3`; DMOVE ⇒ `1`.
   - *Bus bookkeeping:* MPU idle (no PMA regions); `outstanding = TB + REG`; `TB ≤ 2`;
     `n_flush ≤ outstanding`; `words + live ≤ 3`, where live is `outstanding − n_flush`.
   - *FIFO shape:* the valid bits are the circular range from `rptr`, and `wptr` follows it.
   - *Exact parse:* walk the stored halfwords from `addr_q[1]` (compressed = 1 halfword, else 2).
     `instr_cnt − pop_q` equals the number of complete instructions, and `aligned_q`/
     `complete_q` say how the parse ends. Plain "words ≤ instructions + 1" was not inductive.
   - *Fetch rule:* `count + 2·live ≤ 4`, since a fetch is issued only with 0 instructions, or
     1 with nothing outstanding.
   - CTI fixes:
     - the testbench counter can wrap (`TB ≤ 2`);
     - the testbench counter keeps counting while the core is clock-gated. Fixed with: not busy
       ⇒ nothing outstanding; not busy ∧ fetch enabled ⇒ SLEEP (`instr_req = 0`); fetch
       disabled ⇒ RESET;
     - RESET ⇒ buffer empty (the boot `pc_set` comes without `kill_if`);
     - prefetcher BRANCH_WAIT ⇒ buffer killed and every outstanding response flushed;
     - `n_flush ≠ 0` ⇒ buffer empty;
     - a pointer fetch makes `instr_cnt` meaningless, so the parse facts are guarded by
       `!ptr_fetch_accepted`. Pointer flag ⇒ accepted ∨ (BRANCH_WAIT ∧ pointer access pending);
       pointer mode ⇒ `words + live ≤ 1`.
   - Finally, `bad` only needs the assertion's registered violation flag `V(3229) = 0`.
6. **Result.** Houdini (`cv/hou.py`) keeps all 104 candidates, and they exclude `bad`. Greedy
   minimization (`cv/minimize.py`) leaves 93. `cv/tolean.py` writes `rstOf`, `qi`, `Vs`, `Core`,
   `Inv` and the three lemmas (`simp only [..., Inv, Core, Vs, qi, rstOf]; bv_decide`). The file
   checks in about 5.5 minutes. `cv/run.sh` reruns steps 4–6.

### 3.10 Refinement checks with prophecy recorders (`ILA_Piccolo_BGEU_problem`)

**Used for:** `ILA_Piccolo_BGEU_problem` (Piccolo RV32 core, 3-stage pipeline, against the ILA
spec of BGEU). pono `bmc -k 60` found nothing; no HWMCC'25 configuration answered.

1. **Read the wrapper.** Inputs and outputs carry names (`__START__`, `__STARTED__`, `__ENDED__`,
   `__auxvarN__recorder`, `monitor_s1_already/s2/s3`, `ILA.*`), and the RTL registers keep their
   Bluespec names. The check:
   - `__ISSUE__` starts the instruction. At `__START__`, assumptions say the instruction input is
     the RTL's stage-1 instruction and is BGEU, `ILA.pc = icache.rg_addr`, and
     `ILA.xk = __auxvar(k)__recorder` for every k.
   - The monitors follow the BGEU through the pipeline: `s2` (stage 2), `s3` (stage 3), then
     `__auxvar0__delay_d_0` at retirement, which triggers the check.
   - A recorder is a value loaded from a free input at reset and frozen; a one-shot assumption
     pins it to an RTL value when its trigger fires (`..._sn_condmet` marks it as used).
     `__auxvar1` = `icache.rg_addr` one cycle after issue (the redirected fetch address);
     `__auxvar2..33` = `regfile.arr[k]` when the BGEU is in stage 3. So `ILA.x1..x31` are
     **prophecy values**: arbitrary at `START`, pinned two cycles later.
   - `bad` at retirement: `ILA.pc = __auxvar1`, plus `ILA.load_en`/`store_en` against two
     recorded stage-1 bits.
   `pic/` maps `ILA.xk` → recorder → `arr[k]` by constant-folding the assumption muxes (`map.json`).
2. **Core argument (`pic/gen.py`).** The whole pipeline advances on one enable, so the BGEU sits
   in stage 2 for exactly one advance. With rs1/rs2 from the stage-2 (resp. stage-3) instruction
   field and `F(r)` = the stage-3 result if stage 3 writes `r`, else `arr[r]`:
   - stage 2, target not yet recorded: `X(rs1)=F(rs1) ∧ X(rs2)=F(rs2) → ILA.pc = rg_addr`;
   - stage 2, recorded: the same with `ILA.pc = __auxvar1`;
   - stage 3, registers not yet recorded: `X(r)=arr[r]` for rs1, rs2 `→ ILA.pc = __auxvar1`;
   - registers recorded: `ILA.pc = __auxvar1`.
   Plus: after `START`, `ILA.xk = recorder_k`, `ILA.x0 = 0`; stage-2/3 monitors ⇒ that stage is
   full and holds a BGEU; load/store enables are 0.
3. **Control facts.** The first CTIs had the CPU in impossible states (`rg_state = 15`, stage 2
   emptied while the BGEU monitor is set, a hart reset in flight). They came from:
   - pairwise wrapper-flag clauses (6,050 candidates, Houdini keeps 1,869);
   - unary value exclusions and pairwise clauses over every 1-bit register and the small control
     registers (`rg_state`, cache/near-mem FSMs, priv): 109k clauses, too many for Houdini, so
     they are **filtered by random simulation** first (`pic/run_sim.py`, 150k states) — sound,
     since simulation only drops candidates;
   - monitor flag ⇒ control literal (2,200 candidates). This gave the missing key fact:
     BGEU in stage 2 or 3 ⇒ `rg_state = 3` (running).
   Houdini (`pic/phou.py`) then keeps 3,129 candidates, which exclude `bad`.
4. **Simulation needed design knowledge.** `pic/sim.py` (BTOR2 → Python) only reached stage 2
   after: forcing the hart-reset request's run-on-reset bit to 1 (otherwise the core waits for a
   debugger); generating legal RV32I instructions; and noticing that the cache RAMs are not
   modeled — every RAM read returns a fresh input (`ram_*_cset.arb*`), so a hit needs
   `DOB[22]=1, DOB[21:0]=rg_addr[31:12]`. To fire the monitors, `__ISSUE__` is raised when a
   one-step lookahead shows a BGEU entering stage 1.
5. **A suspected counterexample, ruled out.** No assumption mentions the hart reset request, so a
   reset between issue and the register recording looked like a real bug. `pic/cex.py` builds a
   directed run that satisfies *all* assumptions: it replays the run, finds the first failing
   `frozen = expr` equality, sets that register's reset-time input to the observed value, and
   repeats. With the reset injected 1–2 cycles after `START` the check held. The RTL explains
   why: Piccolo dequeues a reset request only in `rg_state = 0`, reachable while running only
   from WFI-pause, and a WFI behind the BGEU waits for the pipeline to drain.
6. **Result.** Unsat-core closure (`pic/pmin.py`: core of the safety query, then cores of each
   kept conjunct's step query until closed) reduces 3,129 conjuncts to 287 (41 core, 64 monitor,
   182 RTL control). `pic/ptolean.py` writes `Core`/`Inv` and the three lemmas
   (`simp only [..., Inv, Core] at *; bv_decide`). `check.sh` passes in about 2 minutes.
7. **ADD and SUB (`ILA_Piccolo_ADD_problem`, `ILA_Piccolo_SUB_problem`).** The RTL part of the
   three BTOR2 files is identical node for node (ids below 8560); the wrappers have the same 38
   recorders at the same pipeline points. Only the check differs: `ILA.xk = arr[k]` for every k,
   plus `ILA.x0 = 0`, pc and load/store enables, one cycle after retirement (`EDCOND`).
   - `pic/mkmap.py DIR` reads the recorders, their used-flags and the monitors from the
     `post_value_holder` assumptions (`map.json`). `pic/rolemap.py` maps every BGEU state to
     ADD/SUB (by name, else by role), and `pic/xlate.py` translates the BGEU invariant minus its
     core, which gives the control facts for free.
   - `pic/gen_alu.py DIR add|sub` writes the core (see UNSOLVED.md). Four CTIs needed fixes:
     the wrapper's always-1 reset flag (8579); the delay flags (`d1 ⇒ d0`, `d0 ∧ d1 ∧ STD ⇒ END`);
     `START`/not-started ⇒ every monitor and used-flag is 0; and **the stage-3 monitor outlives
     retirement**: stage 3 retires even when the front end is not running (`rg_state ≠ 3`), and
     the wrapper clears the monitor only on a pipeline advance, so the stage-3 facts are guarded
     with `¬d0`. The register file also has a second write port (CSR results, rd from
     `rg_trap_instr`, in CSR states of `rg_state`), excluded by `stage3/monitor ⇒ rg_state ≠ v`.
   - Houdini: 628 → 590 conjuncts, SAFE; `pmin.py` 590 → 451. The register selects are factored
     into Lean `def sel0/sel1` by `ptolean.py` (proof block 733 KB → 87 KB). `check.sh`: about
     2.5 minutes each, under a 12 GB cap. No simulation was needed for ADD/SUB.

## 4. Tools

**Status:**

- *Existing*: was already present before this session.
- *Modified*: an existing tool changed in this session.
- *New*: written in this session.

All tools live in the repo's `tools/` directory (paths below are relative to it); `tools/AGENTS.md`
describes each one and how to run it. Bare paths such as `xa/hou.py` elsewhere on this page are also
relative to `tools/`.

### Translation and proof assembly

| Tool | Status | Purpose |
|---|---|---|
| `~/RustroverProjects/patronus/tools/btor2lean` | Existing | BTOR2 → Lean `TransSys`. |
| `patronus-lean/src/lib.rs` (literal printing) | **Modified** | `baa` panics (`todo!()`) printing values wider than 128 bits in decimal. Literals wider than 128 bits are now printed in hex (`0x…#w`). This fixed 7 files (4 Flute ILA, 3 cv32e40x). Uncommitted. |
| `tools/apply.py` | New | Re-translates one benchmark from the CSV list, expands `--sub: .short=.«long field»` macros in a proof template, and inserts the proof. |
| `tools/insert_proof.py` | Existing | Replaces the generated `sorry` theorems with a proof block (`{N}` = system name). `--header:` lines go after `namespace`, for file-level `set_option`s. |
| `tools/check.sh` | New | Compiles a file and appends `#print axioms` for the top-level theorems. Reports error count, `sorry` count, theorems checked, and any `trace_safe_iff_safe` use. |

### Invariant search (SMT)

| Tool | Status | Purpose |
|---|---|---|
| `tools/lean2smt.py` | **Modified** | Parses the generated Lean model into SMT-LIB terms: `s_k`, `n_k`, `i_k`, `bad`, `constraint`. Every SMT-based tool builds on it. Now also reads the hex literals (`0x…#w`) that the translator emits for constants wider than 128 bits. |
| `tools/houdini.py` | Existing | Houdini over `S(k)` templates. Options: `PAIRS`, `GUARD`, `MINIMIZE`, plus an extra candidate file. Uses bitwuzla. It crashes with `(and true)` when every candidate is eliminated; that means no invariant was found. |
| `tools/inv2lean.py` | Existing | SMT candidates → Lean (equalities and implications only). |
| `tools/smt2lean.py` | New | SMT candidates → Lean `Inv`, also handling `extract`, `bvsle/bvule/bvslt/bvult`, `and` and `=>`. Reads the `---MIN---` section. |
| `tools/rast_cands.py` | New | Generates the design-aware candidates for `rast` (alignment, range, ordering, sample-in-box) from register roles. |
| `tools/a16/show.py` | New | Prints selected helper terms of a model with `concat` chains folded and small helpers inlined to a chosen depth. Used to read unnamed designs. |
| `tools/a16/gen.py` | New | The `a16_p75` fetch-buffer candidates (entries, age matrix, frontier, PC relation), guarded by the monitor bits. |
| `tools/a16/hlog.py` | New | Houdini that logs which candidates drop in each round, so the first wrong belief is visible. Writes `<cands>.surv`. |
| `tools/a16/ctiq.py` | New | For one candidate, finds a counterexample to induction (CTI) assuming the others and prints it as a per-entry table of buffer fields. |
| `tools/xa/hou.py`, `ctiat.py`, `cti.py` | New | Houdini with quiet-input helper copies `Q(N)`; CTI at drop time, printed per buffer entry (`xepic_a12`). |
| `tools/xa/sim.py`, `simchk.py` | New | Python simulator over the SMT model; drops candidates violated on random reachable states. |
| `tools/xa/gen.py`, `minimize.py`, `tolean.py` | New | `xepic_a12` candidates, unsat-core minimization, Lean `Inv` with `qi`/`Nq`. |
| `tools/cv/*` (`bt.py`, `vp.py`, `sim.py`, `gen_in.py`, `gen3.py`, `sev.py`, `simchk.py`, `rtlchk.py`, `cvm.py`, `gen.py`, `hou.py`, `cti.py`, `cti2.py`, `badcti.py`, `minimize.py`, `tolean.py`, `run.sh`) | New | `cv32e40x_p530`: BTOR2 printer with visible values, constrained random simulation, Houdini over visible values with a post-state copy, CTI printers, Lean proof writer (§3.9). |
| `tools/pic/*` (`pm.py`, `phou.py`, `cti.py`, `gen.py`, `sim.py`, `run_sim.py`, `cex.py`, `pmin.py`, `ptolean.py`, `map.json`, `inv.txt`) | New | `ILA_Piccolo_BGEU_problem`: SMT model for plain-register designs, Houdini, CTI printer, core candidates, random simulation with literal bitmasks, assumption-satisfying directed runs, unsat-core minimization, Lean writer (§3.10). |
| `tools/pic/*` (`fold.py`, `mkmap.py`, `rolemap.py`, `xlate.py`, `gen_alu.py`, `inv_add.txt`, `inv_sub.txt`, `map_add.json`, `map_sub.json`) | New | `ILA_Piccolo_{ADD,SUB}_problem`: constant-folding printer, wrapper map, BGEU→ADD/SUB role map and invariant translation, ADD/SUB core; `ptolean.py` now takes the benchmark name and factors register selects (§3.10 step 7). |
| `tools/smt2lean2.py` | New | SMT → Lean with width inference (`concat`, `bvadd`, `zero_extend`, `not`, `#b` literals). |
| `tools/aig/btor2v.py` | New (not used for proofs) | BTOR2 → Verilog → (yosys) AIGER. It was written to try ABC `pdr` on `a16_p75`, which was then **dropped on purpose**: invariants for unsolved benchmarks must come from understanding the design. |
| `tools/dsp/gen.py` | New | Generates the `fastfir` candidates from the PHASE_TWO assertion (§3.5). |
| `tools/miter/run.sh` (+ `canon.py`, `fsm.py`, `stages.py`, `condw.py`, `hou.py`, `chk.py`, `tolean.py`) | New | HLS miters: structural A/B comparison, FSM schedule, write stages and conditional writes, threshold Houdini, bitwuzla check, Lean `Inv` (§3.8). |
| `tools/dsp/cti.py` | New | Prints a bad CTI under a Houdini result, showing the key registers and inputs. |
| `tools/dsp/sim.py` | New | Concrete step-by-step simulation with bitwuzla: fixed inputs, free abstract inputs solved for, the constraint enforced, `bad` checked at each step. If a step is infeasible, it bisects the flattened constraint to find the conflicting conjuncts. |
| `tools/dsp/gen_lean.py` | New | Writes the `fastfir` Lean proof (`def V`, `Inv`, the three lemmas). |
| `tools/smtq.py` | New | Ad-hoc SMT queries over a model, with `S{name}` and `N{name}` shorthands for current and next state. Used to check the semantics of the `pgm` encoding. |

### Explicit-state exploration

| Tool | Status | Purpose |
|---|---|---|
| `tools/pgm/btor2c.py` | New | Compiles a bit-vector-only BTOR2 model (widths ≤ 32) to C: `step`, `bad`, `init`, state widths and names. |
| `tools/pgm/bfs.c` | New | BFS over single-transition steps with a hash set of packed states and parent pointers (for counterexamples). Writes per-variable value statistics (`stats.txt`) and all states (`states.bin`). |
| `tools/pgm/mine.c` | New | Reads `states.bin` and writes each variable's observed value set and the observed value-pair table for every pair of non-constant variables (`pairs.txt`). |
| `tools/pgm/cegar.py` | New | The CTI-guided strengthening loop with mined lemmas (§3.6). Writes the final lemma list. Superseded by `cegar2.py`. |
| `tools/pgm/coi.py` | New | Cone of influence of `bad` over the SMT model (173 of 178 `pgm` states). |
| `tools/pgm/proj.c` | New | Server: given a CTI state, returns a small set of variables whose joint values occur in no reachable state (a blocking cube). |
| `tools/pgm/cegar2.py` | New | `cegar.py` plus cube blocking from `proj.c` instead of dropping lemmas. Logs to `cegar2.log` and saves lemmas every 20 rounds. |
| `tools/pgm/cols.py` | New | Loads `states.bin` column-wise and undoes the BEEM XOR encoding (decoded value per variable per reachable state). |
| `tools/pgm2/dsl.py` | New | Candidate DSL over decoded variable names: compiles each formula to SMT (stored XOR encoding) and to a Python check. `at(proc, loc)` decodes control locations. |
| `tools/pgm2/views.py` | New | The protocol invariant for `pgm` (lag, SPM timing, NAK window), stated over message slots with handshake-aware field views. |
| `tools/pgm2/helpers.py`, `ranges.py` | New | Well-formedness helpers (handshake coupling, in-progress fields, sequence bookkeeping) and observed per-variable ranges. |
| `tools/pgm2/prune.py` | New | Checks DSL candidates on (a sample of) the reachable states before any SMT call. |
| `tools/pgm2/run.sh`, `ctiat.sh`, `drops.py`, `ctiq.py` | New | Houdini driver; CTI for a candidate against the set alive when it dropped, printed in protocol terms; drop order. |
| `tools/pgm2/minimize.py` | New | Shrinks an inductive invariant by closing the safety unsat core under next-step unsat cores (bitwuzla). |
| `tools/pgm2/tolean.py` | New | Emits `Inv` in Lean from DSL candidates with decoded names (`s.v ^^^ k`). |

### Model checking and triage

| Tool | Status | Purpose |
|---|---|---|
| pono (`patronus-benchmarks/model_checkers/pono/build/pono`) | Existing | BMC and k-induction triage. |
| `tools/one.sh`, `tools/run_pono.sh` | New | Run pono with a given engine, bound and timeout over the benchmark list, 3–5 in parallel. |
| bitwuzla | Existing | SMT solver behind Houdini, `smtq.py` and `cegar.py`. |
| `tools/wit2lean.py` | Existing | BTOR2 witness → `cex_o`/`cex_inp`. Not needed this session: no counterexample came from a model checker. |

### Lean tactics

| Tactic | Role |
|---|---|
| `bv_decide` | Bit-blasting to CaDiCaL with an LRAT check. Does all bit-vector obligations. |
| `grind` | Ring reasoning over `BitVec w` for the algebraic step lemmas. |
| `generalize` | Hides products from `bv_decide`. |
| `omega` | Natural-number side conditions in the `Mono6_1` induction. |
| `rfl` / `decide` | Concrete evaluation (counterexample prefixes and final steps). |

### External data

| Source | Use |
|---|---|
| sv-benchmarks `*.yml` (gitlab.com/sosy-lab/benchmarking/sv-benchmarks) | Expected verdicts for the SV-COMP-derived files. |
| HWMCC'25 results (zenodo.org/records/17428464) | Per-tool outcomes for each benchmark. |
| Literature search (HWMCC reports, Certifaiger, Btor2-Cert, CIll, CircuitProver, ...) | Placing this work relative to prior work. No prior proof-assistant proofs of HWMCC instances were found. |

## 5. How to choose a technique

1. Read `bad` and the state layout. Abbreviate names first.
2. **SV-COMP-derived** (`valid`/`pc` encoding): recover the program's control-flow graph by
   hand. The invariant is usually a `pc` disjunction plus the program's loop invariant.
   - Nonlinear arithmetic: use §3.1.
   - Unsafe with a deep bug: use §3.2.
3. **Unnamed hardware** (no Yosys names, e.g. x-epic): reconstruct the structure from the
   next-state functions (`show.py`), guard every candidate with the monitor bits, then refine
   role-based candidates CTI by CTI (`hlog.py`, `ctiq.py`; §3.4).
4. **Hardware from an open-source formal testbench** (ZipCPU, YosysHQ, ...): fetch the
   source and turn its other `assert`s into candidates (§3.5).
5. **Hardware with a recognizable structure** (FIFO, pipeline, iterator): name the
   registers' roles from the Yosys comments, then either write the invariant directly or
   generate role-based Houdini candidates (§3.4).
6. **Protocol or puzzle models with a moderate reachable set** (up to about 10⁸ states):
   compile to C and BFS. If the property is unsafe, the BFS gives the shortest
   counterexample for free. If safe, get the model's source and write its safety argument
   per message slot, testing candidates on the reachable set and refining CTI by CTI (§3.6);
   lemmas mined from the reachable set alone did not converge.
7. **Processor core with SVA properties (yosys clk2fflogic, e.g. cv32e40x):** get the RTL and the
   SVA file, map roles to registers via next-state logic, state facts over visible values, and
   screen them with constrained random simulation (§3.9).
8. **Refinement check with recorders/prophecy values (ILA wrappers):** find what each recorder
   pins and when; write the instruction's correctness as implications conditioned on the
   prophecy values matching the pipeline's future write-back; get control facts from
   simulation-filtered pairwise Houdini; check suspected bugs with assumption-satisfying
   directed runs (§3.10).
9. **Miter of two copies of one design:** compare the copies structurally, then give each
   register an FSM-state threshold after which A and B agree (§3.8).
10. If `bv_decide` times out on a correct obligation, raise `timeout`, `maxHeartbeats` and
   `maxRecDepth` (§3.3) before restructuring the proof.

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

### 3.6 Explicit-state exploration plus mined lemmas (in progress)

**Used for:** `pgm_protocol_8_prop6_func_interl`, a BEEM protocol model. Houdini with
bound templates (2,440 candidates) and pono k-induction both failed.

1. **Check the step semantics with SMT** (`smtq.py`):
   - a valid step fires exactly one transition input `f###`;
   - `dve_invalid` is absorbing.

   So the reachable valid states are exactly a BFS over single-transition steps from the
   all-zero state. The BEEM encoding stores each variable XOR'd with its initial value, so
   all-zero *is* the initial state.
2. **Compile the BTOR2 to C and run BFS** (`btor2c.py`, `bfs.c`).
   - It finds 3,069,390 reachable states in 2 minutes. That equals the published BEEM count
     for `pgm_protocol.8`, which checks the compiler.
   - `bad` is unreachable, so the benchmark is safe.
3. **Mine lemmas from the reachable set** (`mine.c`): for each variable, its observed value
   set; for each pair of the 135 non-constant variables, its observed table of value pairs.
4. **Strengthen guided by counterexamples to induction (CTIs)** (`cegar.py`).
   - Every candidate holds in all reachable states, guarded by `dve_invalid = 0 → …`.
   - When consecution or safety fails, the SMT model's pre-state must be unreachable, so it
     violates some mined unary or pair relation. Those violated relations are added as new
     candidates; this is the IC3 idea of strengthening instead of dropping.
   - Candidates are dropped Houdini-style only when the pre-state satisfies every mined
     relation.
   - First run: after about 1,780 lemmas, the loop cycled. A pre-state satisfied *every*
     mined unary and pair relation and still stepped outside them, so pairwise relations
     alone are not inductive, and dropping (always-true) lemmas was the wrong response.
   - Second run (`cegar2.py` with `proj.c`): such a pre-state is instead blocked with a
     small cube. `proj.c` loads `states.bin` column-wise. It greedily picks variables
     until no reachable state agrees with the CTI on all of them, then removes unneeded
     ones. The lemma `dve_invalid = 0 → ¬(x₁ = v₁ ∧ x₂ = v₂ ∧ x₃ = v₃)` is again true in
     every reachable state. Almost all cubes have 3 variables, a few have 4.
5. **Lean** (pending): the resulting lemma conjunction becomes `Inv`, checked with
   `bv_decide` like the others.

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

## 4. Tools

**Status:**

- *Existing*: was already present before this session.
- *Modified*: an existing tool changed in this session.
- *New*: written in this session.

Paths starting with `scratch/` are in the session scratchpad
(`/private/tmp/claude-501/s/078843057691/scratchpad/`). **They are temporary and should be
moved into the repo if they are to be kept** (for example to a `tools/` directory).

### Translation and proof assembly

| Tool | Status | Purpose |
|---|---|---|
| `~/RustroverProjects/patronus/tools/btor2lean` | Existing | BTOR2 → Lean `TransSys`. |
| `patronus-lean/src/lib.rs` (literal printing) | **Modified** | `baa` panics (`todo!()`) printing values wider than 128 bits in decimal. Literals wider than 128 bits are now printed in hex (`0x…#w`). This fixed 7 files (4 Flute ILA, 3 cv32e40x). Uncommitted. |
| `scratch/apply.py` | New | Re-translates one benchmark from the CSV list, expands `--sub: .short=.«long field»` macros in a proof template, and inserts the proof. |
| `scratch/insert_proof.py` | Existing | Replaces the generated `sorry` theorems with a proof block (`{N}` = system name). `--header:` lines go after `namespace`, for file-level `set_option`s. |
| `scratch/check.sh` | New | Compiles a file and appends `#print axioms` for the top-level theorems. Reports error count, `sorry` count, theorems checked, and any `trace_safe_iff_safe` use. |

### Invariant search (SMT)

| Tool | Status | Purpose |
|---|---|---|
| `scratch/lean2smt.py` | Existing | Parses the generated Lean model into SMT-LIB terms: `s_k`, `n_k`, `i_k`, `bad`, `constraint`. Every SMT-based tool builds on it. |
| `scratch/houdini.py` | Existing | Houdini over `S(k)` templates. Options: `PAIRS`, `GUARD`, `MINIMIZE`, plus an extra candidate file. Uses bitwuzla. It crashes with `(and true)` when every candidate is eliminated; that means no invariant was found. |
| `scratch/inv2lean.py` | Existing | SMT candidates → Lean (equalities and implications only). |
| `scratch/smt2lean.py` | New | SMT candidates → Lean `Inv`, also handling `extract`, `bvsle/bvule/bvslt/bvult`, `and` and `=>`. Reads the `---MIN---` section. |
| `scratch/rast_cands.py` | New | Generates the design-aware candidates for `rast` (alignment, range, ordering, sample-in-box) from register roles. |
| `scratch/a16/show.py` | New | Prints selected helper terms of a model with `concat` chains folded and small helpers inlined to a chosen depth. Used to read unnamed designs. |
| `scratch/a16/gen.py` | New | The `a16_p75` fetch-buffer candidates (entries, age matrix, frontier, PC relation), guarded by the monitor bits. |
| `scratch/a16/hlog.py` | New | Houdini that logs which candidates drop in each round, so the first wrong belief is visible. Writes `<cands>.surv`. |
| `scratch/a16/ctiq.py` | New | For one candidate, finds a counterexample to induction (CTI) assuming the others and prints it as a per-entry table of buffer fields. |
| `scratch/smt2lean2.py` | New | SMT → Lean with width inference (`concat`, `bvadd`, `zero_extend`, `not`, `#b` literals). |
| `scratch/aig/btor2v.py` | New (not used for proofs) | BTOR2 → Verilog → (yosys) AIGER. It was written to try ABC `pdr` on `a16_p75`, which was then **dropped on purpose**: invariants for unsolved benchmarks must come from understanding the design. |
| `scratch/dsp/gen.py` | New | Generates the `fastfir` candidates from the PHASE_TWO assertion (§3.5). |
| `scratch/dsp/cti.py` | New | Prints a bad CTI under a Houdini result, showing the key registers and inputs. |
| `scratch/dsp/sim.py` | New | Concrete step-by-step simulation with bitwuzla: fixed inputs, free abstract inputs solved for, the constraint enforced, `bad` checked at each step. If a step is infeasible, it bisects the flattened constraint to find the conflicting conjuncts. |
| `scratch/dsp/gen_lean.py` | New | Writes the `fastfir` Lean proof (`def V`, `Inv`, the three lemmas). |
| `scratch/smtq.py` | New | Ad-hoc SMT queries over a model, with `S{name}` and `N{name}` shorthands for current and next state. Used to check the semantics of the `pgm` encoding. |

### Explicit-state exploration

| Tool | Status | Purpose |
|---|---|---|
| `scratch/pgm/btor2c.py` | New | Compiles a bit-vector-only BTOR2 model (widths ≤ 32) to C: `step`, `bad`, `init`, state widths and names. |
| `scratch/pgm/bfs.c` | New | BFS over single-transition steps with a hash set of packed states and parent pointers (for counterexamples). Writes per-variable value statistics (`stats.txt`) and all states (`states.bin`). |
| `scratch/pgm/mine.c` | New | Reads `states.bin` and writes each variable's observed value set and the observed value-pair table for every pair of non-constant variables (`pairs.txt`). |
| `scratch/pgm/cegar.py` | New | The CTI-guided strengthening loop with mined lemmas (§3.6). Writes the final lemma list. Superseded by `cegar2.py`. |
| `scratch/pgm/coi.py` | New | Cone of influence of `bad` over the SMT model (173 of 178 `pgm` states). |
| `scratch/pgm/proj.c` | New | Server: given a CTI state, returns a small set of variables whose joint values occur in no reachable state (a blocking cube). |
| `scratch/pgm/cegar2.py` | New | `cegar.py` plus cube blocking from `proj.c` instead of dropping lemmas. Logs to `cegar2.log` and saves lemmas every 20 rounds. |

### Model checking and triage

| Tool | Status | Purpose |
|---|---|---|
| pono (`patronus-benchmarks/model_checkers/pono/build/pono`) | Existing | BMC and k-induction triage. |
| `scratch/one.sh`, `scratch/run_pono.sh` | New | Run pono with a given engine, bound and timeout over the benchmark list, 3–5 in parallel. |
| bitwuzla | Existing | SMT solver behind Houdini, `smtq.py` and `cegar.py`. |
| `scratch/wit2lean.py` | Existing | BTOR2 witness → `cex_o`/`cex_inp`. Not needed this session: no counterexample came from a model checker. |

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
   compile to C, BFS, then mine lemmas (§3.6). If the property is unsafe, the BFS gives the
   shortest counterexample for free.
7. If `bv_decide` times out on a correct obligation, raise `timeout`, `maxHeartbeats` and
   `maxRecDepth` (§3.3) before restructuring the proof.

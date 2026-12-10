# tools/: invariant search and proof assembly for the HWMCC benchmarks

These scripts were written while proving the HWMCC'25 `wordlevel-bv` benchmarks in
`tests/hwmcc/` (see `tests/hwmcc/bv/unsolved/UNSOLVED.md` for status and
`tests/hwmcc/bv/unsolved/METHODS.md` for how each proof was found).

## Ground rules

- **Lean is the only judge.** Every tool here only *proposes* invariants or counterexamples. A
  result counts once `check.sh NAME` reports `errors=0 sorry=0` and both top-level theorems are
  checked. Never use `trace_safe_iff_safe`.
- **No model checker as an invariant generator.** For benchmarks no HWMCC tool solved, do not get
  the invariant from ABC `pdr`, IC3/PDR or pono. Use model checkers only for triage (BMC
  reachability, etc.). Write candidates from an understanding of the design, and explain each
  invariant in design terms. `aig/btor2v.py` exists but was deliberately not used for proofs.
- **Simulation and explicit-state data only test candidates, never generate them.**

## Requirements

- `python3` (3.10+), `bitwuzla` on `PATH` (all SMT queries), a C compiler for `pgm/`.
- `lake` in the repo root (for `check.sh`).
- External paths, overridable by environment variables:
  - `PATRONUS` (default `~/cornell/research/pdr/patronus-benchmarks`): BTOR2 benchmarks and pono;
  - `BTOR2LEAN` (default `~/RustroverProjects/patronus/target/release/btor2lean`);
  - `PONO` (default `$PATRONUS/model_checkers/pono/build/pono`).

## Conventions

- Scripts find the repo through their own location: `_TOOLS` is `tools/`, and `_BENCH` is
  `tests/hwmcc/bv/unsolved/`. Run them from any directory; they read and write candidate
  files in the **current directory**, so work in a scratch directory.
- **Candidate files** have one SMT-LIB Bool term per line. `S(k)` is state field `k` (the `k`-th
  field of `State`, counted across `$Chunk`s), and `Q(N)` (only in `xa/`) is helper `s_tN` evaluated
  on the all-zero input. Lines starting with `;` are ignored.
- **SMT variable names** (from `lean2smt.py`): `s_k` is the current state, `n_k` the next state,
  `z_k` the initial value, `o_k` the oracle for an uninitialized state, `i_k` input `k`, and
  `s_tN` the `let tN` helper in `next`. `constraint` and `bad` are Bool terms.
- Houdini outputs: `CANDS.surv` (survivors), then `SAFE` or `NOT SUFFICIENT`.

## Core (top level)

| Tool | Purpose |
|---|---|
| `lean2smt.py` | Parses a generated btor2lean `.lean` file into SMT-LIB (`Model`: `states`, `inputs`, `decls`, `init`, `next`, `constraint`, `bad`). Handles `$Chunk` structures, type annotations and hex literals (`0x…#w`); no `BVArray`. Everything SMT-based builds on it. |
| `houdini.py` | Generic Houdini over `S(k)` templates. `MODEL.lean [extra.smt]`; env `PAIRS=0` (no pair equalities), `GUARD=g` (guarded pairs), `MINIMIZE=1` (greedy shrink, writes a `---MIN---` section). Crashes with `(and true)` when every candidate drops: that means no invariant was found. |
| `inv2lean.py` | SMT candidates → Lean proposition (equalities and implications only). `MODEL.lean OUT.inv`. |
| `smt2lean.py` | Same, also `extract`, `bvsle/bvule/...`, `and`, `=>`; reads the `---MIN---` section. |
| `smt2lean2.py` | Same, with width inference for `concat`, `bvadd`, `zero_extend`, `not`, `#b` literals. |
| `smtq.py` | Ad-hoc queries: `MODEL.lean 'assert' ...`, with `S{name}` / `N{name}` shorthands for current and next state fields. |
| `wit2lean.py` | BTOR2 witness → Lean `cex_o` / `cex_inp` for an unsafe proof (`MODEL.lean WITNESS`). |
| `cfg.py` | Prints the transition disjuncts of an SV-COMP/CPAchecker `valid` update with abbreviated names (to recover the program CFG). |
| `rast_cands.py` | Design-aware candidates for `rast_p17`/`rast_p20` (grid alignment, ranges, `ll ≤ ur`, sample in box). |

## Proof assembly and checking

| Tool | Purpose |
|---|---|
| `apply.py` | `NAME PROOF`: re-translate benchmark `NAME` (looked up in `list.txt`) with btor2lean, expand `--sub: .short=.«long name»` macros in the proof template, and insert it. |
| `insert_proof.py` | `FILE.lean PROOF`: replace the generated `sorry` theorems by the proof block (`{N}` = system name; `--header:` lines go right after `namespace`, e.g. `set_option`s). |
| `splice.py` | `PROVED.lean NEW.lean OUT.lean`: move a proof onto a fresh translation (after a translator change). |
| `check.sh` | `NAME`: compile `tests/hwmcc/bv/unsolved/NAME.lean`, print axioms, report errors / `sorry` / theorems checked / `trace_safe_iff_safe` uses. |
| `list.txt` | The 39 unsolved `wordlevel-bv` benchmark paths (relative to `$PATRONUS/benchmarks/hwmcc25/bv`). |

## Triage

| Tool | Purpose |
|---|---|
| `one.sh` | `ENGINE BOUND TIMEOUT FILE`: run pono on one benchmark; output in `tools/runs/` (or `$RUNS`). |
| `run_pono.sh` | `ENGINE BOUND TIMEOUT [LIST]`: `one.sh` over `list.txt`, 5 in parallel. |
| `aig/btor2v.py` | BTOR2 → Verilog (→ yosys AIGER). Written for ABC; **not to be used to produce invariants** (see ground rules). |

## Per-benchmark directories

### `a16/`: `a16_p75` (unnamed fetch buffer)
| Tool | Purpose |
|---|---|
| `show.py` | `DEPTH MAXLEN s_tN...`: print helper terms with `concat` chains folded to `CAT[...]`, inlining small helpers to the given depth. The main way to read an unnamed design. |
| `gen.py` | The 4-entry fetch-buffer candidates (entries, age matrix, frontier, PC relation), guarded by the monitor bits. Writes `cands.txt`. |
| `hlog.py` | `MODEL.lean CANDS`: Houdini that logs which candidates drop in each round. |
| `ctiq.py` | `MODEL.lean CANDS IDX [ASSUME]`: CTI for one candidate, printed as a per-entry table. |
| `cands.txt.surv` | The final a16_p75 invariant (108 conjuncts). Input to `xa/gen.py`. |

### `xa/`: `xepic_a12` (same buffer + data path; data-stability property)
Run in a scratch directory, in this order: `gen.py` → `simchk.py cands.txt` → `hou.py cands.txt.ok`
→ (`ctiat.py`/`why.sh` on drops, extend `gen.py`, repeat) → `minimize.py cands.txt.ok.surv` →
`tolean.py cands.txt.ok.surv.min > inv.lean`.

| Tool | Purpose |
|---|---|
| `dump.py` | `MODEL.lean`: one line per state (`k name width init= next=`), plus `CONSTRAINT`, `BAD`, inputs. |
| `show.py`, `cone.py` | Expand helper terms; list the inputs and number of states in a helper's cone. |
| `inl.py` | Fully inline a helper with inputs zeroed (to measure size; the inlined form blows up, so `hou.py` uses shared `define-fun`s instead). |
| `hou.py` | Houdini with `Q(N)`: quiet copies `qs_tN`/`qn_tN` of every helper with all inputs 0, declared once and shared. `CANDS` → `CANDS.surv`, `SAFE`/`NOT SUFFICIENT`. Imported by the other `xa/` tools. |
| `cti.py` | `CANDS IDX [ASSUME]`: CTI for one candidate, printed per buffer entry (valid, stale, full, offset, age, data, start, rcv/req counters, flags), plus quiet vs real output terms and inputs. |
| `ctiat.py`, `why.sh` | Replay Houdini until a candidate drops and show its CTI against the set alive at that moment (`why.sh CANDS 'substring'` finds the candidate by text). Use this, not `cti.py` against the final survivors, to see the *first* wrong belief. |
| `sim.py` | Compiles the SMT model to Python (`step`, `cons`, `bad`, `init`). |
| `simchk.py` | `CANDS [runs] [len] [seed]`: random simulation with inputs biased toward tag hits and responses, resampling inputs that would break the assumption monitors. Reports violated candidates, writes `CANDS.ok` (the rest) and `CANDS.viol` (pickled violating states). |
| `gen.py` | All `xepic_a12` candidates (remapped a16 facts, quiet-output stability, allocation, counters, bus order, done/waiting, age transitivity, error facts). |
| `minimize.py` | `SURV`: safety unsat core closed under next-step cores; rechecks init/step/safe; writes `SURV.min`. |
| `tolean.py` | `CANDS`: Lean `qi` (all-zero `Input`), `Nq s := xepic_a12_sys.next s qi`, and `Inv`. `Q(N)` maps to registered fields of `Nq s` (`QF` table). |

### `dsp/`: `dspfilters_fastfir_second_p10`
| Tool | Purpose |
|---|---|
| `gen.py` | Candidates from fastfir's PHASE_TWO formal assertion (reads `states.txt`, the Verilog-name → index map). |
| `cti.py` | Prints a bad-state CTI under a Houdini result with the key registers and inputs. |
| `sim.py` | Concrete step-by-step simulation with bitwuzla; bisects the constraint when a step is infeasible. |
| `gen_lean.py` | Writes the Lean proof (`def V`, `Inv`, three lemmas) to `<N>.proof`. |

### `miter/`: HLS miters of two copies of one design (`example_10`, `_82`, `_95`)
All scripts read `m.btor2` / `m.lean` / `fields.txt` in the current directory (`run.sh` creates them).
| Tool | Purpose |
|---|---|
| `run.sh` | `NAME`: the whole pipeline below; writes `proof.lean` for `insert_proof.py`. |
| `ev.py` | BTOR2 parser and concrete evaluator (`ev(node, env, memo)`). Names unnamed states `instance_{A,B}.anonK` (paired by position); exports `FW` (FSM width) and `UNDEF` (the FSMs' free `'bx` inputs). |
| `canon.py` | Hashes each register's next-state DAG with `instance_A.`/`instance_B.` erased; lists the registers whose updates differ. |
| `fsm.py` | Tabulates both FSMs from every one-hot state; exits non-zero unless both are the linear schedule `0 -start-> 1 -> … -> FW-1 -> 0`. |
| `stages.py` | `stages.json`: the FSM states in which each register changes (random sampling). |
| `condw.py` | `condw.json`: conditional writes `ite(g, f, r)` at the write state, with the guard. |
| `hou.py` | Houdini over one threshold candidate per register (from `first.json`, else the write state, else the registers read) plus guarded candidates for conditional writes; writes `inv.json`. Candidates are sorted by threshold (bitwuzla is very order-sensitive), and models are requested only after a sat answer. |
| `chk.py` | bitwuzla check of init / safe / step for `inv.json`; exits non-zero on failure. |
| `tolean.py` | `inv.json` → `proof.lean` (`Inv` + the three lemmas + both theorems). |
| `flow.py` | Purely syntactic forward equality pass (constant-folds each update at `fsm = 2^s`). Writes `first.json` (the thresholds `hou.py` prefers) and lists registers it never shows equal. Enough on its own for `example_10`. |
| `cone.py`, `pretty.py` | Support set and bounded-depth pretty-print of a node or a state's next function. |

### `pgm/`: `pgm_protocol_8_prop6_func_interl` (explicit-state)
| Tool | Purpose |
|---|---|
| `btor2c.py` | Bit-vector BTOR2 (widths ≤ 32) → C `model.h` (`step`, `bad`, `init`, widths, names). |
| `bfs.c` | BFS over single-transition steps with parent pointers; writes `stats.txt` and `states.bin`. Compile with `model.h`. |
| `mine.c` | Per-variable value sets and value-pair tables from `states.bin` → `pairs.txt`. |
| `proj.c` | Server: for a CTI state, a small variable set whose joint values occur in no reachable state (blocking cube). |
| `cegar.py`, `cegar2.py` | CTI-guided strengthening with mined lemmas / cubes. **Dead end** (did not converge); kept for reference. |
| `coi.py` | Cone of influence of `bad` over the SMT model. |
| `cols.py`, `ana1.py` | Load `states.bin` column-wise, undo the BEEM XOR encoding; ad-hoc analysis. |

### `pgm2/`: the protocol argument that worked for `pgm`
| Tool | Purpose |
|---|---|
| `dsl.py` | Candidate DSL over decoded variable names → SMT (XOR-encoded storage) and Python checks; `at(proc, loc)`. |
| `views.py` | The protocol invariant (lag, SPM timing, NAK window) over message slots with handshake-aware views. |
| `helpers.py`, `ranges.py` | Well-formedness helpers and observed per-variable ranges. |
| `gen.py`, `gen2.py` | Earlier template generators (superseded by `views.py` + `helpers.py`). |
| `prune.py`, `miss.py` | Check candidates on (a sample of) reachable states before SMT; list the ones pruned away. |
| `run.sh`, `hlog.py`, `drops.py`, `ctiat.sh`, `ctiq.py`, `show.py` | Houdini driver, drop log, drop order, CTI at drop time in protocol terms, candidate printer. |
| `minimize.py` | Unsat-core minimization (same idea as `xa/minimize.py`). |
| `tolean.py` | Emits the Lean `Inv` with decoded names (`s.v ^^^ k`). |

### `cv/`: `yosyshq_appnote_123_cv32e40x_p530` (cv32e40x sequencer, yosys clk2fflogic)
All scripts read `m.btor2` (symlink to the BTOR2) and `m.lean` (the generated, unproved model) in
the current directory; run with `PYTHONPATH=tools/cv`. `run.sh` runs gen → simchk → hou → minimize →
tolean. Candidates use `V(id)` (visible value of register `id`, a BTOR2 node id: its next-state
term with clk/rst taken from the state) and `S(id)` (raw state).
| Tool | Purpose |
|---|---|
| `bt.py` | BTOR2 parser and printer (`bt.py DEPTH node|nSTATE ...`); `cone()`. |
| `vp.py` | Same, with clk2fflogic visible values shown as `V<id>`; `D<id>` prints a register's sampled D logic; negative depth recurses. |
| `coi.py` | Registers in the cone of `bad`, with widths, inits and dependencies. |
| `sim.py` | Compiles the BTOR2 to a Python step function (`init_state`, `step`, `cons_ok`, `bad`). |
| `gen_in.py`, `gen3.py` | Inputs that keep the testbench assumptions: hold inputs over a clock period, two-step lookahead, per-assumption cone resampling, tie-offs at 0; `gen3.G` biases instruction words toward Zcmp encodings. |
| `sev.py`, `simchk.py` | Evaluate SMT candidates on simulated states; `simchk.py CANDS a b n` writes `CANDS.ok`. |
| `rtlchk.py` | The RTL-level sequencer argument checked directly on simulated runs. |
| `cvm.py` | SMT model with a post-state copy (`nn_k`, inputs `j_k`, `cons_post`), `inst(c, 'pre'/'post')`, `solve`. |
| `gen.py` | The p530 candidates (sequencer, buffer parse, bus bookkeeping, sleep/pointer modes, property flag). |
| `hou.py` | Houdini for `Inv := constraint → Core` (`CANDS [ALL]` → `CANDS.surv`, SAFE/NOT SUFFICIENT). |
| `cti.py`, `cti2.py`, `badcti.py` | CTI for one candidate (key registers pre/post; `cti2` also prints the buffer words); a bad state under the invariant. |
| `minimize.py`, `tolean.py` | Greedy shrink (`.min`); Lean block with `rstOf`, `qi`, `Vs`, `Core`, `Inv` and the three lemmas. |
| `inv.txt` | The final 93-conjunct invariant. |

### `pic/`: `ILA_Piccolo_{BGEU,ADD,SUB}_problem` (ILA refinement checks with prophecy recorders)
Scripts read `m.btor2` and `m.lean` in the current directory (`map.json` too, for `gen.py`); run
with `PYTHONPATH=tools/pic:tools/cv` (they use `cv/bt.py`). BTOR2 states map to Lean states by
position. Candidates use `S(id)` (state, BTOR2 node id); there are no visible values, because the
design has ordinary registers.
| Tool | Purpose |
|---|---|
| `pm.py` | SMT model with a post-state copy (`n_k` = next state, `nn_k` = two steps), `inst(c,'pre'/'post')`, `solve`. |
| `phou.py` | Houdini for `Inv := Core` (`CANDS` → `CANDS.surv`, SAFE/NOT SUFFICIENT). |
| `cti.py` | `INV 'TARGET' [ids]`: a CTI for one candidate (or `bad`), key registers pre/post. |
| `gen.py` | Core candidates: the prophecy chain for BGEU (stage-2/3 bypass) and recorder facts. |
| `sim.py`, `run_sim.py` | BTOR2 → Python; random runs (legal RV32I, cache-hit-biased RAM reads, run-on-reset, BGEU-driven `__ISSUE__`) recording literal truth bitmasks into `masks.pkl` to filter pairwise clauses. |
| `cex.py` | `DELAY q`: directed run (fixed program, hart reset `DELAY` cycles after START) whose reset-time inputs are solved by replay until every assumption holds; reports `bad`. |
| `pmin.py` | Unsat-core closure minimization (`INV` → `INV.min`). |
| `ptolean.py` | `INV NAME`: Lean block (`sel*` register selects, `Core`, `Inv`, the three lemmas, both theorems). |
| `fold.py` | `DEPTH id…` (or `nID` for a next-state function): print a node with constant `ite`s folded and state names. |
| `mkmap.py` | `DIR`: writes `DIR/map.json` (ILA/arr ids, per-register recorder and used-flag, monitors M1–M3, A1/CM1) from the wrapper assumptions. |
| `rolemap.py`, `xlate.py` | `SRC DST`: map every state of one Piccolo wrapper to another (name, else role); translate an invariant through that map, dropping a given core. |
| `gen_alu.py` | `DIR add|sub`: core candidates for ADD/SUB. |
| `inv_add.txt`, `inv_sub.txt`, `map_add.json`, `map_sub.json` | The final 451-conjunct ADD/SUB invariants and their maps. |
| `map.json`, `c_flags.txt`, `inv.txt` | `ILA.xk` / recorder / `arr[k]` map; wrapper-flag pair candidates; the final 287-conjunct invariant. |

### `rc/`: `ILA_Ridecore_JAL_problem` (unsafe, proved; see `tests/hwmcc/bv/unsolved/RIDECORE.md`)
Scripts read `m.btor2` and `m.lean` in the current directory; run with `PYTHONPATH=tools/rc`
(`bt.py` is a copy of `cv/bt.py`; `pm.py` also loads `lean2smt` from `tools/`). Candidates use
`S(id)` (state, BTOR2 node id). The invariant search below is superseded: the benchmark is unsafe
(see `rc/cex/`).
| Tool | Purpose |
|---|---|
| `bt.py`, `fold.py`, `sim.py`, `sev.py`, `pm.py`, `btsmt.py` | BTOR2 parser and printer; folded node printer; BTOR2 → Python step function; SMT candidate evaluator on concrete states (with `rotate_left`); SMT model with post-state copy; BTOR2 nodes as SMT `define-fun`s (`B(id)`). |
| `drv.py`, `rsim.py` | Instruction encoders and a fixed-program driver; random legal-program runs (`SEEDS STEPS CANDS` → `CANDS.sim`, candidates true in every visited state). |
| `phou_rc.py` | Houdini for `Inv := (∃ i, Constraint) → Core` (assumes `cons_pre` and `cons_post`); writes `CANDS.drops` (`step R<TAB>cand`) and `CANDS.surv`. `phou.py` is the plain variant. |
| `ctir.py`, `cti.py`, `sdrops.py` | `CANDS DROPS ROUND 'TARGET' names…`: CTI against the candidates alive before round `ROUND`; single-file CTI; first structural drops, skipping mined and known-false forms. |
| `gen_rc.py` | JAL stage candidates (IF/ID/dispatch/commit vs the ILA spec through the recorders). Also exports the SMT helpers the other generators import. |
| `gen_ctl.py`, `gen_spec.py`, `gen_spec2.py`, `gen_spec4.py`, `gen_mpft.py` | Tag holders vs the rename window; speculation kill/age facts; tag rotations; decode-stage branches; mpft interval structure. |
| `bits.py`, `bits_id.py`, `bits_id2.py` | Mine 2-literal clauses over narrow fields, and decode-slot clauses guarded by slot validity, from simulation. |
| `cex.py`, `ok.py` | Directed runs: squashed wrong-path JAL with tag reuse (reaches `bad` only through constraint failures); a correctly predicted JAL. |
| `search_full.py`, `search_full2.py`, `craft*.py`, `fullbr*.py`, `grid.py` | Searches for the full-window youngest-branch misprediction (RIDECORE.md §4); none has hit it. |
| `pmin.py` | Unsat-core closure minimization (copy of `pic/pmin.py`). |
| `cands/` | Simulation-filtered candidate sets: `ring1`, `ord1`, `oh1`, `mpft1`, `mpft2`, `spec2`–`spec4`, `ctlS`, `bid2s`. |

#### `rc/cex/`: the counterexample
Copy these files next to the `rc/` scripts, with `m.btor2`/`m.lean`, and run them from that
directory.
| Tool | Purpose |
|---|---|
| `h.py` | Fixed-program harness: reset at t = 0, an all-zero line at t ≤ 1, predictor not taken; per-cycle window trace and a `stop` hook. |
| `p2.py`, `s5.py` | Program layout (ADD chain, non-ALU filler, waiter W, BEQ1, BEQ2) and the search for a lost head with W still waiting. |
| `cexw.py`, `cexw2.py` | Full run: the tracked JAL after the buggy recovery, with reset-time recorder inputs solved by replay (never overriding `init` states); `cexw2.py dmul` finds `bad`. |
| `mkwit.py` | Replays the run, writes `cex.wit` (BTOR2 witness) and `cex_run.pkl`. |
| `cmpbs.py`, `bisect_c.py` | Compare `sim.py` with `btorsim --states` frame by frame; bisect which constraint conjunct `btorsim` thinks fails. |
| `genlean.py` | `MODEL.lean > data.lean`: `cex_o`, `inp0..inpN`, `cex_inp` (and `st0..stN`). |
| `cex.wit` | The witness: 63 frames, `b0@62`. |

#### `rc/bltu/`: `ILA_Ridecore_BLTU_problem` (array track; unsafe, proved; see `tests/hwmcc/array/unsolved/RIDECORE_BLTU.md`)
Run from a directory holding the `rc/` and `rc/cex/` scripts, `bv.btor2` (the `bv` sibling, also linked as `m.btor2`) and `arr.btor2` (the array benchmark).
| Tool | Purpose |
|---|---|
| `bltu.py` | Program (JAL prefix plus BLTU tail), harness and recorder replay on the `bv` model; writes `oracle_b.pkl`. |
| `mkwit_b.py` | Replays it and writes `bv.wit` and `cex_run_bv.pkl`. |
| `names.py`, `match.py` | Names for wrapper states from output aliases; maps array-model states to `bv` states. |
| `asim.py` | Generic BTOR2 simulator with arrays (tuples). |
| `arun.py` | Replays the `bv` run on the array model with a per-step state comparison; writes `cex_run_arr.pkl`. |
| `mkwit_a.py` | Array witness `arr.wit`, with array elements given as `k [idx] val`. |
| `genlean_a.py` | `MODEL.lean > data.lean`: `cex_o` (with `BVArray` literals), `inp0..inpN`, `cex_inp`. |
| `arr.wit` | The witness: 69 frames, `b0@68`. |

## Typical workflow for a new safe benchmark

1. `xa/dump.py MODEL.lean` (or `a16/show.py`) to read `bad`, the constraint and the next-state
   functions; identify monitor registers (assumptions show up one cycle late) and register roles.
2. Write a `gen.py` for the design; guard candidates with the monitor bits.
3. Filter with simulation (`xa/simchk.py`, or `pgm2/prune.py` for explicit-state models).
4. Houdini (`xa/hou.py` / `houdini.py`); for each important drop, read the CTI at drop time
   (`xa/ctiat.py`), decide whether it is a false candidate or a missing fact, and fix `gen.py`.
5. Once `SAFE`: minimize, convert to Lean, insert with `insert_proof.py`, and run `check.sh`.
   If `bv_decide` times out, raise `timeout`, `maxHeartbeats` and `maxRecDepth` first.

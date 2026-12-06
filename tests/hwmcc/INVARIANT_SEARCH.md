# Finding inductive invariants with Houdini

This explains how the invariants for `cal28`, `cal49`, `cal76` and `a16_p89`
were found.
These designs are too large to work out an invariant by hand. The other safe
benchmarks were done by hand: we read the model, guessed an invariant, and let
`bv_decide` check it.

The search only proposes invariants. Every proof in `tests/hwmcc/` is checked
by Lean (`Trace.safe_of_inv` / `TransSys.safe_of_inv` plus `bv_decide`), so a
bug in the search could only make it fail to find an invariant. It could not
make a wrong proof go through.

## What has to be proved

Each proof needs a state predicate `Inv` that meets three conditions. These are
the hypotheses of `Trace.safe_of_inv`:

1. **Initiation:** `Init s i ∧ Constraint s i → Inv s`
2. **Consecution:** `Inv s ∧ Constraint s i ∧ s' = next s i → Inv s'`
3. **Safety:** `Inv s ∧ Constraint s i → ¬ Bad s i`

The safety property itself (`¬ Bad`) is usually not inductive by itself. The
search looks for extra facts that make it inductive.

## Houdini

Houdini (Flanagan & Leino, 2001) finds the **largest inductive subset of a
fixed set of candidate facts**:

1. Start with a set `C` of candidate facts about the state, for example
   `s.a = s.b`.
2. Remove every candidate that is false in some initial state.
3. Repeat until nothing changes: assume all of `C` in the current state, take
   one step, and remove every candidate that can be false in the next state.
4. What is left (the conjunction of the remaining candidates) satisfies
   initiation and consecution by construction. Check separately that it also
   implies safety.

Every candidate that is part of *some* inductive subset of `C` survives, so the
result is the strongest invariant that can be built from `C`. If it doesn't
imply safety, the candidate set was too weak, and you add more templates.

## Implementation

There are three short Python scripts, run with `bitwuzla` as the SMT solver.

### 1. `lean2smt.py`: generated Lean model → SMT-LIB

The script reads the **generated `.lean` file**, not the BTOR2. That way the SMT
model is the same model Lean checks, including the translator's own encoding
(for example `if (c == 1#1)`, `BitVec.ofBool`, and `let` bindings).

The translator only emits a small set of fully parenthesized forms, so a small
recursive-descent parser covers all of them:

| Lean | SMT-LIB |
|---|---|
| `n#w` | `(_ bvn w)` |
| `(a + b)`, `-`, `*`, `&&&`, `\|\|\|`, `^^^` | `bvadd`, `bvsub`, `bvmul`, `bvand`, `bvor`, `bvxor` |
| `(~~~a)`, `(-a)` | `bvnot`, `bvneg` |
| `(a == b)` | `(= a b)` (Bool) |
| `(BitVec.ofBool p)` | `(ite p #b1 #b0)` |
| `(if (c == 1#1) then a else b)` | `(ite (= c #b1) a b)` |
| `BitVec.extractLsb hi lo`, `append`, `zeroExtend`, `signExtend` | `extract`, `concat`, `zero_extend`, `sign_extend` |
| `BitVec.ult/ule/slt/sle` | `bvult/bvule/bvslt/bvsle` |
| `smtUDiv`, `smtSDiv`, `umod`, `srem`, `smod` | `bvudiv`, `bvsdiv`, `bvurem`, `bvsrem`, `bvsmod` |
| `a <<< (b).toNat`, `ushiftRight`, `sshiftRight` | `bvshl`, `bvlshr`, `bvashr` (shift amount resized to `a`'s width) |
| `let tN : BitVec w := e` | `(define-fun tag_tN () (_ BitVec w) e)` |

Widths are tracked during parsing. They come from field declarations, literals
and `extractLsb`/`zeroExtend` arguments, and they are needed for
`zero_extend`/`concat`. The script outputs:

- variables `s_k` (current state), `o_k` (oracle for uninitialized state) and
  `i_k` (inputs), where `k` is the field index in `State`/`Input`
- `n_k`: the next-state value of field `k` (from `next`)
- `z_k`: the initial value of field `k` (from `init`, over `o_*`/`i_*`)
- `constraint` and `bad` as Bool terms over `s_*`/`i_*`

The parser also handles two newer translator forms:

- **Type annotations** such as `(BitVec.append a b : BitVec 17)`. The annotation
  is skipped, because the width is already tracked.
- **Chunked structures.** When `State` or `Input` would have more than 256
  fields, the translator splits it into `State.«$Chunk0»`, `State.«$Chunk1»`,
  … and adds `@[reducible]` accessor defs. The parser flattens the chunks into
  one field list in declaration order, so `k` keeps counting across chunks.
  It also skips the `«$cK» := {` lines that open each chunk in `init`/`next`.
  Expressions still use the flat accessor names (`s.«_state_64»`).

Arrays (`BVArray`) are not supported. None of the designs searched use them.

### 2. `houdini.py`: the search

Candidates are written over placeholders `S(k)`. They are instantiated as `s_k`
for the current state and `n_k` for the next state.

**Default candidate templates:**

- `S(a) = 0` for every state `a`, and also `S(a) = 1` if `a` is 1 bit wide
- `S(a) = S(b)` for every pair of states with the same width (`PAIRS=0` turns
  these off; that matters for large designs, where the number of pairs grows
  quadratically)
- with `GUARD=g`, also `S(g) = 1 → S(a) = S(b)` for every pair of states with
  the same width

You can add more candidates from a file, one SMT-LIB term per line.

**Removing several candidates per query:** each candidate `j` gets a Boolean
name `c_j`. One query asks whether any candidate can fail:

```
(assert <assumptions>)
(assert (not (and c_0 c_1 ... c_n)))
(check-sat)
(get-value (c_0 c_1 ... c_n))
```

If the result is `sat`, every `c_j` that the model makes `false` is removed
together, and the loop repeats. If it is `unsat`, the remaining set has
reached a fixpoint. The assumptions differ for each phase:

| Phase | Assumptions | Candidates checked over |
|---|---|---|
| Initiation | `s_k = z_k` for all `k`, plus `constraint` | `s_*` |
| Consecution | every remaining candidate over `s_*`, plus `constraint` | `n_*` |
| Safety (one check) | every remaining candidate over `s_*`, plus `constraint` plus `bad` | must be `unsat` |

**Optional shrinking (`MINIMIZE=1`):** Houdini returns the *largest*
inductive set, which can be big (cal28 ended with 248 candidates). Large
invariants make `bv_decide` slower and are hard to read. So the script tries
removing each candidate in turn, longest first. It keeps the removal if the
smaller set is still inductive and still implies safety. A subset of the
initiation-checked set still passes initiation, so that check isn't repeated.

### 3. `inv2lean.py`: back to Lean

The script turns the surviving SMT terms back into a Lean proposition. It
replaces `S(k)` with the `k`-th `State` field name from the generated file:

```
(=> (and (= S(2) #b1) (= S(4) (_ bv2 2))) (= S(3) S(5)))
  ↦  ((s.«_state_2» = 1#1 ∧ s.«_state_4» = 2#2) → s.«_state_3» = s.«_state_5»)
```

The result becomes `def Inv` in the same proof template used for the
hand-written invariants. Lean then checks it with `bv_decide`.

## What happened on each design

The cal designs are equivalence checks between two copies of a circuit. At step
0, `_state_0 = 0`. At step 1, `_state_2 = 0`, and every register reads a fresh
input (`if s._state_2 = 1 then s.x else i.input_k`), so the run starts from an
arbitrary state. Corresponding registers of the two copies sometimes share one
input. From step 2 on, `_state_2 = 1`. The property compares the two copies'
outputs whenever `_state_0 = 1`.

**cal76** (35 state fields): ran with `GUARD=2`. 232 candidates were cut down in
about 30 rounds (under 1 s) to 4. That set already implies safety:

```
_state_2 = 1 → _state_1  = _state_3
_state_2 = 1 → _state_28 = _state_33
_state_2 = 1 → _state_29 = _state_34
_state_2 = 1 → _state_30 = _state_32
```

**cal49** (37 state fields): same run, 5 candidates left, which imply safety:

```
_state_2 = 1 → _state_1  = _state_4      _state_2 = 1 → _state_31 = _state_35
_state_2 = 1 → _state_3  = _state_5      _state_2 = 1 → _state_32 = _state_36
_state_2 = 1 → _state_30 = _state_34
```

**cal28** (22 state fields) needed more templates:

1. The default templates (97 candidates) were all removed. Plain equalities
   between the copies are not invariant here.
2. Adding per-bit equalities and `bit = 0` candidates (359 more) also left
   nothing.
3. Reading the `bad` expression showed that it compares only bit 0 of
   `_state_3` and `_state_5`, and only when `_state_1 = 1` and
   `_state_4 = 2`. So the two registers only need to agree under some
   control-state condition. The new candidates were equalities of
   `_state_3`/`_state_5` (full width and bit 0), guarded by `_state_2 = 1`
   plus one or two literals `S(k) = v` over the 1- and 2-bit control registers
   (9 registers, 32 literals, 968 candidates).
4. 248 candidates survived and implied safety. `MINIMIZE=1` shrank them to one:

   ```
   (_state_2 = 1 ∧ _state_4 = 2) → _state_3 = _state_5
   ```

Each invariant was then checked by Lean. Each cal file takes about 10 s with
`bv_decide` and needs `set_option maxRecDepth 100000`.

**a16_p89** (361 state fields, split into two chunks; 267 registers start
uninitialized). The bad state is `¬_state_346 ∧ ¬_state_356`. With 361
registers, all-pairs equalities would mean tens of thousands of candidates, so
the run used `PAIRS=0`, keeping only the per-register constant candidates (714).
94 held initially, 9 were inductive, and those 9 imply safety. `MINIMIZE=1`
shrank them to:

```
_state_64 = 0 ∧ _state_356 = 1
```

This works because `_state_356' = ¬_state_64`, and `_state_64` is never set.
The search took under 1 s.

The Lean proof for a16 differs from the standard template in one place. In the
template, `cases s` turns every field into a variable. Here that leaves
projections out of chunk literals (`{ «$c0» := …, … }.«$c0»._state_64`), and
`bv_decide` treats those as opaque atoms and reports a spurious
counterexample. The fix is to keep `s` abstract (no `cases`) and add the
invariant's accessors to the `simp` set
(`simp only [a16_p89_sys, Inv, TransSys.Constraint, State.«_state_64», State.«_state_356»]`).
That makes projections out of the next-state literal reduce.

## Limitations

- **Fixed templates.** Houdini can only find invariants that are conjunctions
  of the candidates you give it. When it fails (cal28 at first), you have to
  look at the property and add templates that fit it. IC3/PDR builds new facts
  as it goes and doesn't have this problem, but it is harder to implement and
  to read the result out of.
- **The number of candidates can blow up.** Templates over pairs of variables
  with guards grow quickly. One query with `get-value` removes many candidates
  at a time, which helps, but candidate sets of more than a few thousand can
  get slow.
- **Bitvectors only.** `lean2smt.py` doesn't handle `BVArray`, and it only
  knows the forms btor2lean currently emits. If the translator's output format
  changes, the parser has to change too.
- **Possible translation mismatch.** If `lean2smt.py` got some operator's
  meaning wrong, the search could return an invariant that Lean then rejects.
  It can't produce a wrong proof. In practice Lean accepted every invariant it
  found. (For a16 the proof script had to change, as described above, but the
  invariant didn't.)

## Reproducing

The scripts are in the repo's `tools/` directory (see `tools/AGENTS.md`):

```sh
# model: a generated (unproved) btor2lean file
GUARD=2 python3 tools/houdini.py model.lean [extra_candidates.smt] > out.inv
PAIRS=0 python3 tools/houdini.py model.lean > out.inv                     # constants only (large designs)
MINIMIZE=1 GUARD=2 python3 tools/houdini.py model.lean extra.smt > out   # adds ---MIN--- section
python3 tools/inv2lean.py model.lean out.inv                              # prints the Lean `Inv` body
```

Progress (`dropped k, n left`, `SAFE` or `NOT SUFFICIENT`) goes to stderr, and
the surviving candidates go to stdout.

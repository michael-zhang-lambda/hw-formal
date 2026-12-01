# btor2lean issues found on HWMCC benchmarks

Benchmarks are from
`patronus-benchmarks/test_files/patronus_pdr_solved.csv`.
They were translated with `~/RustroverProjects/patronus/tools/btor2lean` at
patronus commit `bcb4ce4`. That commit includes the fixes for shared
subexpressions (`let` bindings) and for system-name sanitization. 16 of the 20
benchmarks now translate, elaborate and are proved. The other 4 are blocked by
the open issues below.

## Open issues

### 1. Structures with more than 256 fields

Lean's compiler rejects constructors with more than 256 fields:

```
error: constructor 'a16_p89.State.mk' has too many fields
```

| Benchmark | Structure | Fields |
|---|---|---|
| a16-p89 | `State` | 361 |
| elevator_spec3_product19.cil | `Input` | 364 |

**Possible fix:** when a structure would go over the limit, split it into
nested sub-structures (for example chunks of at most 256 fields), or group
signals of the same width into arrays.

### 2. `BitVec.append` widths in `if` branches don't unify

In both dblclockfft designs, the two branches of an `if` are `append`s whose
parts have different widths but whose total widths are equal:

```lean
(if (t0 == 1#1) then (-(BitVec.append t0 s.«r_dif_r»))            -- 1 + 16
 else (BitVec.append 0#2 (BitVec.extractLsb 14 0 s.«r_dif_r»)))   -- 2 + 15
```

Lean elaborates the then branch first, with type `BitVec (1 + 16)`. It then
unifies the else branch's `BitVec (?n + ?m)` with that type structurally, which
gives `?n := 1`, and fails on `0#2`:

```
error: Application type mismatch: The argument 0#2 has type BitVec 2
but is expected to have type BitVec 1 in the application (0#2).append
```

| Benchmark | Errors |
|---|---|
| dblclockfft_butterfly_ck1-p119 | lines 68, 72, … |
| dblclockfft_butterfly_ck1-p46 | lines 66, 68, … |

**Possible fix:** give `append` its result width explicitly, for example
`(BitVec.append a b : BitVec 17)`. The `let` bindings already do this with
`let tN : BitVec w := …`. The same problem can also come from other
width-polymorphic forms where a branch's width is only implied by a sum.

### 3. Smaller notes

- **No `import Std.Tactic.BVDecide`.** Proofs that use `bv_decide` have to add
  this import by hand.
- **`maxRecDepth` is still exceeded** on cal28, cal49, cal76, gen18, gen26 and
  Problem02_label43 (Problem02 also needs `maxHeartbeats 0`). The proofs set
  these options at the top of the namespace.
- **Vacuous benchmark.** In ILA_AES_LOAD_problem the constraints can't be
  satisfied in any initial state. `ILA.__START__ = 1` at init, so they require
  `__ILA_SO_aes_status = 1 = aes_reg_state`, but `aes_reg_state` is initialized
  to `0`. `mc` (BMC) reports this too, as `Found unsatisfiable constraints in
  cycle 0`. This is a property of the benchmark, not a translator bug, but the
  proof is trivially true.

## Fixed in `bcb4ce4`

- **Shared subexpressions were repeated, so output grew exponentially.** cal28,
  cal49, cal76 and elevator used to time out, and elevator wrote 3.2 GB in 60 s.
  All 20 benchmarks now translate in under a second. The largest output is
  elevator, at 271 KB.
- **Generated names were not valid Lean identifiers.** For example `77.c` is now
  `System_77_c`, `a16-p89` is now `a16_p89`, and `….cil` is now `…_cil`. Files in
  `tests/hwmcc/` are named after the namespace.

## Skipped benchmarks

| Benchmark | Expected | Issue |
|---|---|---|
| a16-p89 | unsat | 1 |
| elevator_spec3_product19.cil | sat | 1 |
| dblclockfft_butterfly_ck1-p119 | unsat | 2 |
| dblclockfft_butterfly_ck1-p46 | unsat | 2 |

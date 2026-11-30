# btor2lean issues found on HWMCC benchmarks

Benchmarks are from
`patronus-benchmarks/test_files/patronus_pdr_solved.csv`.
They were translated with `~/RustroverProjects/patronus/tools/btor2lean` at
patronus commit `b095ee9`. 11 of the 20 benchmarks were skipped because of the
issues below.

## 1. Shared subexpressions are repeated, so output grows exponentially

`translate_expr` in `patronus-lean/src/lib.rs` recurses into every operand and
builds a string each time. A BTOR2 node that is used `k` times is printed `k`
times, so expressions with a lot of sharing grow exponentially.

| Benchmark | BTOR2 lines | Result |
|---|---|---|
| cal28 | 4124 | timed out after 60 s |
| cal49 | 4335 | timed out after 60 s |
| cal76 | 4247 | timed out after 60 s |
| elevator_spec3_product19.cil | 4228 | timed out after 60 s, having written 3.2 GB |
| a16-p89 | 2763 | finished, but the output is 9 MB |
| Problem02_label43 | 4468 | finished, but the output is 1.4 MB, with one 1.3 MB line |

Problem02_label43 still elaborates, with `maxHeartbeats 0` and a higher
`maxRecDepth`. The smaller gen18 and gen26 also go past the default
`maxRecDepth` (the 512-bit `BitVec.append` chains nest very deeply).

**Possible fix:** give each shared node a name with `let` (or with
auxiliary `def`s) instead of printing it inline, for example any node with more
than one parent.

## 2. Generated names are not valid Lean identifiers

`sys.name` is used unchanged as the namespace and as the prefix of
`<name>_sys`, `<name>_safe` and `<name>_trace_safe`. It is never escaped.

| Benchmark | Generated namespace | Problem |
|---|---|---|
| 77.c | `77.c` | starts with a digit, and contains `.` |
| minepump_spec5_product10.cil | `minepump_spec5_product10.cil` | `.` makes a nested namespace, and `…cil_sys` is wrong |
| dblclockfft_butterfly_ck1-p119 | `dblclockfft_butterfly_ck1-p119` | contains `-` |
| dblclockfft_butterfly_ck1-p46 | `dblclockfft_butterfly_ck1-p46` | contains `-` |
| qspiflash_qflexpress_divfive-p20 | `qspiflash_qflexpress_divfive-p20` | contains `-` |
| a16-p89 | `a16-p89` | contains `-` |

The same names also make invalid module file names under the `Tests` lib glob:
`-` is not allowed, and a `.` in the file name is read as a path separator.

**Possible fix:** turn the system name into a valid identifier, for example by
replacing characters that aren't alphanumeric or `_` with `_` and adding a
prefix if it starts with a digit. Field names already go through
`escape_name` (`«…»`), but that doesn't work here, because the name is joined
with suffixes such as `_sys`.

## 3. `BitVec.smtUDiv` / `BitVec.smtSDiv` are not defined

`udiv` and `sdiv` are translated to `BitVec.smtUDiv` and `BitVec.smtSDiv`. That
gives the SMT-LIB result for division by zero. Neither function is defined in
`HwFormal` or in Lean core.

- Affected: loopv3.

**Possible fix:** define both in `HwFormal` (for example in a new
`HwFormal/BitVec.lean`, imported from `HwFormal.lean`) and have the translator
import it:

```lean
def BitVec.smtUDiv (a b : BitVec w) : BitVec w := if b = 0 then BitVec.allOnes w else a / b
def BitVec.smtSDiv (a b : BitVec w) : BitVec w := ... -- SMT-LIB bvsdiv semantics
```

Also check that `urem` (`BitVec.umod`), `srem` and `smod` match SMT-LIB when
the divisor is zero.

## 4. Smaller notes

- **No `import Std.Tactic.BVDecide`.** Proofs that use `bv_decide` have to add
  this import by hand.
- **Vacuous benchmark.** In ILA_AES_LOAD_problem the constraints can't be
  satisfied in any initial state. `ILA.__START__ = 1` at init, so they require
  `__ILA_SO_aes_status = 1 = aes_reg_state`, but `aes_reg_state` is initialized
  to `0`. `mc` (BMC) reports this too, as `Found unsatisfiable constraints in
  cycle 0`. This is a property of the benchmark, not a translator bug, but the
  proof is trivially true.

## Skipped benchmarks

| Benchmark | Expected | Issue |
|---|---|---|
| cal28, cal49, cal76 | unsat | 1 |
| elevator_spec3_product19.cil | sat | 1 |
| a16-p89 | unsat | 1, 2 |
| 77.c | unsat | 2 |
| minepump_spec5_product10.cil | unsat | 2 |
| dblclockfft_butterfly_ck1-p119, -p46 | unsat | 2 |
| qspiflash_qflexpress_divfive-p20 | unsat | 2 |
| loopv3 | unsat | 3 |

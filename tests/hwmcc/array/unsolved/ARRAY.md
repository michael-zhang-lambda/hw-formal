# HWMCC'25 `wordlevel-array` benchmarks: status

The unsolved array benchmarks are the `wordlevel-array` rows of `hwmcc25-unsolved-btor2-cert.csv`.
Their BTOR2 files come from Zenodo record 17428464 (`hwmcc25-benchmarks-wordlevel-array.tar.gz`)
and are translated with `btor2lean`.

| Benchmark | Result | Proof | Notes |
|---|---|---|---|
| `2024/hkust/.../ILA_Ridecore_BLTU_problem` | unsafe | concrete 69-step run, `decide +kernel` | `RIDECORE_BLTU.md` |
| `2020/mann/zero_array` | safe | 3-conjunct invariant quantified over the array; `read_write` reasoning plus `bv_decide` | below |

## `zero_array` (2026-12-09)

**The model.**
- `mem : BVArray 10 32` is uninitialized, and `N` is constant with `N > 0`.
- `i` starts at 0 and increments every step, wrapping at 1024.
- While `!initialized ∧ i ≤ N`, the model writes `mem[i] := 0`.
- `initialized` is 1 exactly in the cycle after `i = N`.
- `bad` is `initialized ∧ idx ≤ N ∧ mem[idx] ≠ 0`, where `idx` is an input.

**The invariant (`Inv`):**
- (C) `initialized → i = N + 1`;
- (A) `∀ j, j < i → j ≤ N → mem[j] = 0`;
- (B) `initialized → ∀ j ≤ N, mem[j] = 0`.

(B) is needed because of the wrap. With `N = 1023`, `N + 1 = 0`, so (A) is vacuous in exactly
the cycle where `initialized` rises. (A) survives later wraps of `i`, because every write
stores 0.

**The proof.**
- `read_ite_write` rewrites `read (if c then write m a v else m) j` to a scalar `if`.
- In each step goal, `j` is fixed and `mem.read j` is generalized to a fresh `r`, which leaves
  a pure bit-vector goal for `bv_decide`.
- The whole file checks in about a second.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`, and the two
  `inv_step._native.bv_decide.ax_*` (`bv_decide`'s `ofReduceBool` certificates, as in the
  `bv`-track proofs; see `tests/hwmcc/bv/unsolved/METHODS.md`).

**What it exercised in `HwFormal/BVArray`:**
- `write` under a binder, an array that comes only from `o` in `init`, and `read` at a free
  index.
- It did not need `equals`, `ext_read` or `const`.

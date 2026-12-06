#!/bin/bash
# check.sh NAME : compile tests/hwmcc/bv/unsolved/NAME.lean, print axioms of its top-level theorems,
# and report error count, sorry count, theorems checked and any trace_safe_iff_safe use.
ROOT=$(cd "$(dirname "$0")/.." && pwd); cd "$ROOT"
S=$(mktemp -d)
f=tests/hwmcc/bv/unsolved/$1.lean
cp $f $S/_chk_$1.lean
for t in $(grep -oE "^theorem $1_(safe|trace_safe|unsafe|trace_unsafe)" $f | awk '{print $2}'); do echo "#print axioms $1.$t" >> $S/_chk_$1.lean; done
out=$(lake env lean $S/_chk_$1.lean 2>&1)
nerr=$(echo "$out" | grep -c "error")
nsorry=$(echo "$out" | grep -c "sorry")
nthm=$(echo "$out" | grep -c "depends on axioms")
iff=$(grep -c trace_safe_iff_safe $f)
echo "$1: errors=$nerr sorry=$nsorry thms_checked=$nthm iff_uses=$iff  [$(grep -oE "^theorem $1_\w+" $f | awk '{print $2}' | tr '\n' ' ')]"
rm -rf $S

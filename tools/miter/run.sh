#!/bin/bash
# run.sh NAME : invariant for an HLS miter of two copies of one design (2025/hkust example_*).
# Works in the current directory: copies the BTOR2 and the generated Lean model there, checks the
# shape (identical datapaths, linear FSM schedule), finds write stages and conditional writes,
# runs Houdini over the threshold candidates, re-checks the result, and writes proof.lean for
# insert_proof.py.
set -e
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd)
PATRONUS=${PATRONUS:-~/cornell/research/pdr/patronus-benchmarks}
cp $PATRONUS/benchmarks/hwmcc25/bv/2025/hkust/$1.btor2 m.btor2
cp $ROOT/tests/hwmcc/bv/unsolved/$1.lean m.lean
sed -n '/^structure State.«\$Chunk0»/,/^structure State where/p' m.lean | grep -o '«[^»]*» : BitVec [0-9]*' | grep -v '\$' > fields.txt
python3 $D/canon.py | tail -1       # expect: only ap_CS_fsm differs
python3 $D/fsm.py                   # exits non-zero unless the schedule is linear
python3 $D/stages.py | head -1      # stages.json: FSM states in which each register changes
python3 $D/condw.py                 # condw.json: conditional writes `if (g) r <= ...`
python3 $D/flow.py | tail -2        # first.json: syntactic thresholds (used for every-cycle registers)
python3 $D/hou.py                   # inv.json
python3 $D/chk.py
python3 $D/tolean.py

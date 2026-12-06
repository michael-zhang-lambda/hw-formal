#!/bin/bash
# run.sh NAME : invariant for an HLS miter of two copies of one design (2025/hkust example_*).
# Works in the current directory. Copies the BTOR2 and the generated Lean model there, checks the
# shape (identical datapaths, linear FSM schedule), computes per-register equality stages,
# checks the invariant with bitwuzla, and writes proof.lean for insert_proof.py.
set -e
D=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$D/../.." && pwd)
PATRONUS=${PATRONUS:-~/cornell/research/pdr/patronus-benchmarks}
cp $PATRONUS/benchmarks/hwmcc25/bv/2025/hkust/$1.btor2 m.btor2
cp $ROOT/tests/hwmcc/bv/unsolved/$1.lean m.lean
python3 $D/canon.py | tail -1
python3 $D/fsm.py
python3 $D/flow.py
sed -n '/^structure State.«\$Chunk0»/,/^structure State where/p' m.lean | grep -o '«[^»]*» : BitVec [0-9]*' | grep -v '\$' > fields.txt
python3 $D/mk.py
python3 $D/chk.py
python3 $D/tolean.py
echo "wrote proof.lean"

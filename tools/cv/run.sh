#!/bin/bash
# run.sh : reproduce the yosyshq_appnote_123_cv32e40x_p530 invariant in the current (scratch) directory.
# Needs $PATRONUS (BTOR2 benchmarks) and the generated (unproved) Lean model of p530 as m.lean.
set -e
T=$(cd "$(dirname "$0")" && pwd)
B=${PATRONUS:-$HOME/cornell/research/pdr/patronus-benchmarks}/benchmarks/hwmcc25/bv/2024/yosyshq/appnote_123/cv32e40x/yosyshq_appnote_123_cv32e40x-p530.btor2
[ -f m.btor2 ] || ln -s "$B" m.btor2
[ -f m.lean ] || { echo "put the generated (sorry) p530 .lean file here as m.lean"; exit 1; }
export PYTHONPATH=$T
python3 $T/gen.py                          # cands.txt (design facts, see METHODS.md §3.9)
python3 $T/simchk.py cands.txt 1 4 800     # drop candidates violated in random simulation -> cands.txt.ok
python3 $T/hou.py cands.txt.ok cands.txt   # Houdini -> cands.txt.ok.surv, SAFE / NOT SUFFICIENT
python3 $T/minimize.py cands.txt.ok.surv   # greedy shrink -> .min
python3 $T/tolean.py cands.txt.ok.surv.min > proof.lean
echo "insert with: tools/insert_proof.py <p530.lean> proof.lean"

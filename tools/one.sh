#!/bin/bash
# one.sh ENGINE BOUND TIMEOUT FILE : run pono on one benchmark (FILE relative to $PATRONUS/benchmarks/hwmcc25/bv).
# Output goes to $RUNS (default tools/runs/<name>.<engine>.out); prints "exitcode name first-line".
T=$(cd "$(dirname "$0")" && pwd)
PATRONUS=${PATRONUS:-~/cornell/research/pdr/patronus-benchmarks}
P=${PONO:-$PATRONUS/model_checkers/pono/build/pono}
B=$PATRONUS/benchmarks/hwmcc25/bv
RUNS=${RUNS:-$T/runs}; mkdir -p "$RUNS"
n=$(basename $4 .btor2 | tr ".-" "__"); out=$RUNS/$n.$1.out
timeout $3 $P -e $1 -k $2 --witness $B/$4 > $out 2>&1; echo "$? $n $(head -1 $out)"

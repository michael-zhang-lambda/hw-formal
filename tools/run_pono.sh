#!/bin/bash
# run_pono.sh ENGINE BOUND TIMEOUT [LIST] : one.sh over every benchmark in LIST (default tools/list.txt), 5 in parallel.
T=$(cd "$(dirname "$0")" && pwd)
xargs -P 5 -n 1 $T/one.sh $1 $2 $3 < ${4:-$T/list.txt}

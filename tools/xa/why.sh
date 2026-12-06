#!/bin/sh
# why.sh CANDS 'substring' [nth]: CTI (at drop time) of the candidate containing substring
n=$(grep -nF "$2" "$1" | sed -n "${3:-1}p" | cut -d: -f1); echo "line $n"; python3 "$(dirname "$0")/ctiat.py" "$1" $((n-1)) 2>&1 | tail -16

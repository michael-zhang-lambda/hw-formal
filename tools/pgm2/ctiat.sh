#!/bin/bash
# ctiat.sh BASE IDX : CTI for IDX using the candidates still alive when Houdini dropped it
python3 - "$1" "$2" <<'PY'
import re,sys
base,idx=sys.argv[1],int(sys.argv[2])
cs=[l for l in open(base+'.txt') if l.strip()]
dead=set()
for line in open(base+'.log'):
    ids=[int(x) for x in re.findall(r'#(\d+)',line)]
    if idx in ids: break
    dead|=set(ids)
open('alive.txt','w').write(''.join(c for i,c in enumerate(cs) if i not in dead))
PY
timeout 300 python3 ctiq.py $1.txt $2 alive.txt | cut -c1-330

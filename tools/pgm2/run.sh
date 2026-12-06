#!/bin/bash
# run.sh OUT pkl...  -> combine, write OUT.pkl/OUT.txt, run Houdini to OUT.log
out=$1; shift
python3 -c "
import pickle,sys; from dsl import smt
cs=[]
for f in sys.argv[1:]: cs+=pickle.load(open(f,'rb'))
seen=set(); cs=[c for c in cs if not (repr(c) in seen or seen.add(repr(c)))]
pickle.dump(cs,open('$out.pkl','wb')); open('$out.txt','w').write('\n'.join(smt(c) for c in cs)+'\n'); print(len(cs))" "$@"
timeout 3000 python3 -u hlog.py "$(dirname "$0")/../../tests/hwmcc/bv/unsolved/pgm_protocol_8_prop6_func_interl.lean" $out.txt > $out.log 2>&1
tail -1 $out.log

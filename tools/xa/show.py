import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re; sys.path.insert(0, _TOOLS)
from lean2smt import Model
m=Model(_os.path.join(_BENCH, 'xepic_a12.lean'))
d={fn:(w,b) for _,(fn,w,b) in m.decls}
def comp(x): return re.sub(r'(\(concat s_\d+ )+s_\d+\)+', lambda g: 'CAT['+','.join(re.findall(r's_(\d+)',g.group(0)))+']', x)
def expand(x, depth):
    if depth==0: return x
    return re.sub(r's_t\d+', lambda g: (('{'+g.group(0)+'='+expand(d[g.group(0)][1],depth-1)+'}') if len(d[g.group(0)][1])<int(sys.argv[2]) else g.group(0)), x)
for t in sys.argv[3:]:
    print(t, d[t][0], comp(expand(d[t][1], int(sys.argv[1])))[:1500]); print()

import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re; sys.path.insert(0, _TOOLS)
from lean2smt import Model
m=Model(_os.path.join(_BENCH, 'xepic_a12.lean'))
d={fn:(w,b) for _,(fn,w,b) in m.decls}
memo={}
def cone(t):
    if t in memo: return memo[t]
    b=d[t][1]; S=set(re.findall(r'\b([si]_\d+)\b',b))
    for u in re.findall(r'\bs_t\d+\b',b): S|=cone(u)
    memo[t]=S; return S
for t in sys.argv[1:]:
    c=cone(t); print(t, 'inputs:', sorted((x for x in c if x[0]=='i'),key=lambda x:int(x[2:])), 'nstates:', len([x for x in c if x[0]=='s']))

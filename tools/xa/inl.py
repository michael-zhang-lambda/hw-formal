"""Inline s_tN terms over S(k), substituting given inputs by constants."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re; sys.path.insert(0, _TOOLS)
from lean2smt import Model
m=Model(_os.path.join(_BENCH, 'xepic_a12.lean'))
d={fn:(w,b) for _,(fn,w,b) in m.decls}
IW={f"i_{k}":w for k,(_,w) in enumerate(m.inputs)}
def mk(sub):
    memo={}
    def go(t):
        if t in memo: return memo[t]
        b=d[t][1]
        b=re.sub(r'\bs_t\d+\b', lambda g: go(g.group(0)), b)
        b=re.sub(r'\bi_\d+\b', lambda g: (f"(_ bv{sub[g.group(0)]} {IW[g.group(0)]})" if g.group(0) in sub else g.group(0)), b)
        b=re.sub(r'\bs_(\d+)\b', r'S(\1)', b)
        memo[t]=b; return b
    return go
QUIET={'i_6':0,'i_7':0,'i_14':0,'i_10':0,'i_4':0,'i_5':0,'i_13':0}
if __name__=='__main__':
    q=mk(QUIET)
    for t in sys.argv[1:]: e=q(t); print(t, len(e), sorted(set(re.findall(r'i_\d+',e))))

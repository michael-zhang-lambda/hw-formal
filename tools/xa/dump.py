import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re; sys.path.insert(0, _TOOLS)
from lean2smt import Model
m=Model(sys.argv[1])
def comp(x): return re.sub(r'(\(concat s_\d+ )+s_\d+\)+', lambda g: 'CAT['+','.join(re.findall(r's_(\d+)',g.group(0)))+']', x)
for k,(n,w) in enumerate(m.states):
    z=m.init[n]; z='O' if z==f'o_{k}' else z
    print(k, n.strip('«»'), w, 'init=', comp(z), ' next=', comp(m.next[n]))
print('CONSTRAINT', comp(m.constraint)); print('BAD', comp(m.bad))
print('INPUTS', [(n,w) for n,w in m.inputs])

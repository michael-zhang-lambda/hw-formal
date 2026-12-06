import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, pickle
sys.path.insert(0, _os.path.join(_TOOLS, 'pgm'))
from dsl import *
import cols
R = []
for n in NAMES:
    if n.startswith('a_') or n == 'dve_invalid': continue
    mx = max(cols.col(n))
    for k in sorted({mx, max(mx, 13)}): R.append(IMP(VALID, le(V(n), C(k))))
pickle.dump(R, open('ranges.pkl', 'wb')); print(len(R))

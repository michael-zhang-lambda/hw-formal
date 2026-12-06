import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import pickle, sys, random
sys.path.insert(0, _os.path.join(_TOOLS, 'pgm'))
from dsl import *
import cols
cands = pickle.load(open(sys.argv[1], 'rb'))
step = int(sys.argv[2]) if len(sys.argv) > 2 else 40
N = len(cols.data) // cols.B
idxs = list(range(0, N, step))
colv = {n: cols.col(n) for n in NAMES}
def py_e(e):
    t = e[0]
    if t == 'v': return f"s[{NAMES.index(e[1])}]"
    if t == 'c': return str(e[1] % 256)
    if t == '+': return f"(({py_e(e[1])}+{py_e(e[2])})%256)"
    if t == 'ite': return f"({py_e(e[2])} if {py(e[1])} else {py_e(e[3])})"
def py(p):
    t = p[0]
    if t == 'true': return "True"
    if t == 'le': return f"({py_e(p[1])}<={py_e(p[2])})"
    if t == 'eq': return f"({py_e(p[1])}=={py_e(p[2])})"
    if t == 'and': return "(" + " and ".join(py(x) for x in p[1:]) + ")" if len(p) > 1 else "True"
    if t == 'or': return "(" + " or ".join(py(x) for x in p[1:]) + ")" if len(p) > 1 else "False"
    if t == 'not': return f"(not {py(p[1])})"
    if t == 'imp': return f"((not {py(p[1])}) or {py(p[2])})"
fs = [eval("lambda s: " + py(c)) for c in cands]
cols_list = [colv[n] for n in NAMES]
alive = list(range(len(cands)))
for i in idxs:
    s = [c[i] for c in cols_list]
    alive = [j for j in alive if fs[j](s)]
pickle.dump([cands[j] for j in alive], open(sys.argv[1].replace('.pkl', '.pruned.pkl'), 'wb'))
print(f"{len(cands)} -> {len(alive)} on {len(idxs)} sampled reachable states")

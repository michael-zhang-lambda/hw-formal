import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, os
sys.path.insert(0, _TOOLS)
sys.argv = [sys.argv[0], sys.argv[1]]; os.environ['PAIRS'] = '0'
src = open(_os.path.join(_TOOLS, 'houdini.py')).read().split('# --- candidates')[0]
exec(src)
cands = [l.strip() for l in open('h1.out') if l.strip()]
names = [n.strip('«»') for n, _ in m.states]; inames = [n.strip('«»') for n, _ in m.inputs]
want = [k for k, n in enumerate(names) if not n.startswith('FILTER') or n in ('FILTER[15].tapk.o_acc','FILTER[14].tapk.o_acc','FILTER[0].tapk.tap','FILTER[15].tapk.product')]
wi = [k for k, n in enumerate(inames) if n in ('i_ce', 'i_reset', 'i_sample', 'i_tap_wr', '_state_6', '_state_7')]
res, model = solve([inst(c, 's') for c in cands] + [m.constraint, m.bad], [f"s_{k}" for k in want] + [f"i_{k}" for k in wi])
print(res)
for name, val in re.findall(r"\((\w+) (#b[01]+)\)", model):
    k = int(name[2:]); nm = names[k] if name[0] == 's' else inames[k]
    print(nm, int(val[2:], 2), len(val) - 2)

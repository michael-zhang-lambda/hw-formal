"""Load states.bin column-wise with decoded (XOR'd back) values: cols.py imported as a module."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re
sys.path.insert(0, _TOOLS)
from lean2smt import Model
m = Model(_os.path.join(_BENCH, 'pgm_protocol_8_prop6_func_interl.lean'))
names = [n.strip('«»') for n, _ in m.states]; W = [w for _, w in m.states]
XOR = {}
for n, _ in m.states:
    mm = re.match(r"\(bvxor \(_ bv(\d+) \d+\)", m.next[n]); XOR[n.strip('«»')] = int(mm.group(1)) if mm else 0
data = open(__import__('os').path.join(__import__('os').path.dirname(__file__), 'states.bin'), 'rb').read()
B = int.from_bytes(data[:4], 'little'); data = data[4:]
off = {}; o = 0
for n, w in zip(names, W): off[n] = o; o += 2 if w > 8 else 1
assert o == B
def col(n):
    c = data[off[n]::B]
    x = XOR[n]
    return bytes(b ^ x for b in c) if x else c

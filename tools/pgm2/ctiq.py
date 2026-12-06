"""ctiq.py CANDFILE IDX [ASSUMEFILE]: CTI for candidate IDX assuming the others, printed in protocol terms."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, os
sys.path.insert(0, _TOOLS)
cfile, idx = sys.argv[1], int(sys.argv[2]); afile = sys.argv[3] if len(sys.argv) > 3 else cfile
model = _os.path.join(_BENCH, 'pgm_protocol_8_prop6_func_interl.lean')
sys.argv = [sys.argv[0], model]; os.environ['PAIRS'] = '0'
exec(open(_os.path.join(_TOOLS, 'houdini.py')).read().split('# --- candidates')[0])
from dsl import NAMES, XOR, PROC, INITLOC
cands = [l.strip() for l in open(cfile) if l.strip()]
assume = [l.strip() for l in open(afile) if l.strip()]
inames = [n.strip('«»') for n, _ in m.inputs]
vals = [f"{p}_{k}" for p in "sn" for k in range(N)] + [f"i_{k}" for k in range(len(inames))]
target = cands[idx]
res, mdl = solve([inst(c, "s") for c in assume] + [m.constraint, f"(not {inst(target, 'n')})"], vals)
print(res)
if res != "sat": sys.exit()
v = {a: int(b[2:], 2) for a, b in re.findall(r"\((\w+) (#b[01]+)\)", mdl)}
def get(p, n): return v[f"{p}_{NAMES.index(n)}"] ^ XOR[n]
def loc(p, proc):
    base, others = PROC[proc]
    if get(p, base) == 0: return INITLOC[proc]
    on = [o for o in others if get(p, (f"a_{o}" if proc in ('sender', 'element', 'receiver') else f"a_q_{o}_{proc}")) == 1]
    return base + "=1:" + ",".join(on)
fired = [inames[k] for k in range(len(inames)) if v.get(f"i_{k}") == 1]
for p in "sn":
    print(f"=== {'PRE' if p == 's' else 'POST'}  invalid={get(p, 'dve_invalid')}")
    print("  locs:", {pr: loc(p, pr) for pr in PROC})
    g = lambda n: get(p, n)
    print(f"  x={g('v_x')} sqn={g('v_sqn_global')} c={g('v_c')} close={g('v_close')} TXW=[{g('v_TXW_TRAIL')},{g('v_TXW_LEAD')}] RXW=[{g('v_RXW_TRAIL')},{g('v_RXW_LEAD')}] nloss={g('v_nloss')} rs={[g(f'v_rs_{k}') for k in range(3)]}/{g('v_rs_len')} elem(pkt={g('v_packet_element')},seq={g('v_seq')},tr={g('v_trail_element')}) rcv(pkt={g('v_packet_receiver')},sqn={g('v_sqn_receiver')}) sender.packet={g('v_packet_global')}")
    for X in ('SN', 'NR'):
        print(f"  {X} size={g(f'v_{X}_size')}:", [(g(f'v_buf_0_{X}_{k}'), g(f'v_buf_1_{X}_{k}'), g(f'v_buf_2_{X}_{k}'), 't%d' % g(f'v_{X}_time_{k}')) for k in range(7)])
    for X in ('NS', 'RN'):
        print(f"  {X} size={g(f'v_{X}_size')}:", [(g(f'v_buf_0_{X}_{k}'), 't%d' % g(f'v_{X}_time_{k}')) for k in range(7)])
print("fired:", fired)

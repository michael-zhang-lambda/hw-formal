"""ctiq.py MODEL CANDS IDX [ASSUME_FILE]: CTI for candidate IDX assuming all candidates (or ASSUME_FILE) at s."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import sys, re, os
sys.path.insert(0, _TOOLS)
model, cfile, idx = sys.argv[1], sys.argv[2], int(sys.argv[3])
afile = sys.argv[4] if len(sys.argv) > 4 else cfile
sys.argv = [sys.argv[0], model]; os.environ['PAIRS'] = '0'
exec(open(_os.path.join(_TOOLS, 'houdini.py')).read().split('# --- candidates')[0])
cands = [l.strip() for l in open(cfile) if l.strip()]
assume = [l.strip() for l in open(afile) if l.strip()]
inames = [n.strip('«»') for n, _ in m.inputs]
E = [dict(v=2, k=36, off=(37, 48), age=(47, 46, 45, 44), addr=list(range(111, 82, -1)) + [49, 82, 81]),
     dict(v=3, k=41, off=(38, 57), age=(56, 55, 54, 53), addr=list(range(150, 121, -1)) + [58, 121, 120]),
     dict(v=4, k=42, off=(39, 66), age=(65, 64, 63, 62), addr=list(range(181, 152, -1)) + [67, 152, 151]),
     dict(v=5, k=43, off=(40, 75), age=(74, 73, 72, 71), addr=list(range(212, 183, -1)) + [76, 183, 182])]
want = sorted(set([0, 30, 80, 484] + [x for e in E for x in [e['v'], e['k'], *e['off'], *e['age'], *e['addr']]]))
vals = [f"{p}_{k}" for p in "sn" for k in want] + [f"i_{k}" for k in range(len(inames))]
res, mdl = solve([inst(c, "s") for c in assume] + [m.constraint, f"(not {inst(cands[idx], 'n')})"], vals)
print(res)
if res == "sat":
    v = {a: int(b[2:], 2) for a, b in re.findall(r"\((\w+) (#b[01]+)\)", mdl)}
    for p in "sn":
        print(f"--- {'pre' if p == 's' else 'post'}: s0(PC/2)={v[p+'_0']:#x} s30={v[p+'_30']} s80={v[p+'_80']:#x} s484={v[p+'_484']}")
        for i, e in enumerate(E):
            a = 0
            for b in e['addr']: a = a * 2 + v[f"{p}_{b}"]
            print(f"  E{i}: V={v[f'{p}_{e['v']}']} K={v[f'{p}_{e['k']}']} off={v[f'{p}_{e['off'][0]}']}{v[f'{p}_{e['off'][1]}']} older={''.join(str(v[f'{p}_{x}']) for x in e['age'])} addr={a:#010x} line={a>>3:#x}")
    print("inputs:", {inames[k]: v[f"i_{k}"] for k in range(len(inames)) if inames[k] in ('_state_1','_state_2','_state_3','_state_15','_state_16','_state_0') or True})

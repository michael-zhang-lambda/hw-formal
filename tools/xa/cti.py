"""cti.py CANDS IDX [ASSUME]: CTI for candidate IDX (from CANDS) assuming ASSUME (default CANDS.surv) plus the candidate itself at s."""
import sys, re
from hou import *
cands = load(sys.argv[1]); c = cands[int(sys.argv[2])]
assume = load(sys.argv[3] if len(sys.argv) > 3 else sys.argv[1] + '.surv')
E = [dict(v=2, k=36, f=35, off=(37, 48), age=(47, 46, 45, 44), d=222, st=49, rcv=(9, 8), req=(11, 10), x=(6, 7, 33, 34, 112, 113)),
     dict(v=3, k=41, f=52, off=(38, 57), age=(56, 55, 54, 53), d=286, st=58, rcv=(15, 14), req=(17, 16), x=(12, 13, 50, 51)),
     dict(v=4, k=42, f=61, off=(39, 66), age=(65, 64, 63, 62), d=350, st=67, rcv=(21, 20), req=(23, 22), x=(18, 19, 59, 60)),
     dict(v=5, k=43, f=70, off=(40, 75), age=(74, 73, 72, 71), d=414, st=76, rcv=(27, 26), req=(29, 28), x=(24, 25, 68, 69))]
show = sorted(set([0, 30, 31, 32, 77, 78, 79, 80, 853, 861, 862, 484, 33, 34] + [x for e in E for x in [e['v'], e['k'], e['f'], *e['off'], *e['age'], e['st'], *e['rcv'], *e['req'], *e['x']]]))
terms = ["s_t328", "s_t135", "s_t138", "s_t130", "s_t99", "s_t102", "s_t101", "s_t105", "s_t108", "s_t111", "s_t114"]
qterms = [f"q{p}_{t}" for p in "sn" for t in ["t328", "t135", "t138", "t130"]]
dat = [f"{p}_{e['d']+b}" for p in "sn" for e in E for b in range(64)]
vals = [f"{p}_{k}" for p in "sn" for k in show] + [f"i_{k}" for k in range(18)] + terms + qterms + dat
res, mdl = solve([inst(a, "s") for a in assume] + [inst(c, "s"), m.constraint, f"(not {inst(c, 'n')})"], vals)
print(res); open("last.mdl","w").write(mdl)
if res == "sat":
    v = {a: int(b[2:], 2) if b.startswith('#b') else int(b[2:], 16) for a, b in re.findall(r"\((\w+) (#[bx][0-9a-f]+)\)", mdl)}
    for p in "sn":
        print(f"--- {'pre' if p=='s' else 'post'}: PC={v[p+'_0']:#x} s30={v[p+'_30']} s31={v[p+'_31']} s32={v[p+'_32']:#06x} s77={v[p+'_77']} s78={v[p+'_78']:04b} s79={v[p+'_79']:#x} s853={v[p+'_853']} s862={v[p+'_862']} s861={v[p+'_861']:#06x} s484={v[p+'_484']}")
        for i, e in enumerate(E):
            D = 0
            for b in range(63, -1, -1): D = D * 2 + v[f"{p}_{e['d']+b}"]
            print(f"  E{i}: V={v[f'{p}_{e['v']}']} K={v[f'{p}_{e['k']}']} F={v[f'{p}_{e['f']}']} off={v[f'{p}_{e['off'][0]}']}{v[f'{p}_{e['off'][1]}']} older={''.join(str(v[f'{p}_{x}']) for x in e['age'])} data={D:#018x} st={v[f'{p}_{e["st"]}']} rcv={v[f'{p}_{e["rcv"][0]}']}{v[f'{p}_{e["rcv"][1]}']} req={v[f'{p}_{e["req"][0]}']}{v[f'{p}_{e["req"][1]}']} x{e["x"]}={''.join(str(v[f'{p}_{q}']) for q in e['x'])}")
        print("  quiet:", {t: hex(v[f"q{p}_{t}"]) for t in ["t328", "t135", "t138", "t130"]})
    print("real(s):", {t: hex(v[t]) for t in terms})
    print("inputs:", {f"i_{k}": hex(v[f"i_{k}"]) for k in range(18)})

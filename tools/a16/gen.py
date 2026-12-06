"""Design-aware candidates for a16_p75: a 4-entry instruction-fetch line buffer."""
import itertools, sys
S = lambda k: f"S({k})"
def cat(bits): return "(concat " + " ".join(S(b) for b in bits[:-1]) + " " + S(bits[-1]) + ")" if len(bits) > 1 else S(bits[0])
def catn(bits):  # right-nested concat, msb first
    e = S(bits[-1])
    for b in reversed(bits[:-1]): e = f"(concat {S(b)} {e})"
    return e
E = [
 dict(v=2, k=36, off=(37, 48), age=(47, 46, 45, 44), addr=list(range(111, 82, -1)) + [49, 82, 81]),
 dict(v=3, k=41, off=(38, 57), age=(56, 55, 54, 53), addr=list(range(150, 121, -1)) + [58, 121, 120]),
 dict(v=4, k=42, off=(39, 66), age=(65, 64, 63, 62), addr=list(range(181, 152, -1)) + [67, 152, 151]),
 dict(v=5, k=43, off=(40, 75), age=(74, 73, 72, 71), addr=list(range(212, 183, -1)) + [76, 183, 182]),
]
for e in E: assert len(e['addr']) == 32
one = lambda k: f"(= {S(k)} #b1)"
zero = lambda k: f"(= {S(k)} #b0)"
def AND(*xs): return "(and " + " ".join(xs) + " true)"
def NOT(x): return f"(not {x})"
A = lambda e: catn(list(e['addr']))                 # 32-bit address
LINE = lambda e: f"((_ extract 31 3) {A(e)})"        # 29-bit line number
OFF = lambda e: catn(list(e['off']))
def ready(e): return AND(one(e['v']), zero(e['k']), zero(e['off'][0]))
def agebit(e, j): return e['age'][3 - j]          # bit j: entry j is older
def sel(i):
    e = E[i]
    return AND(ready(e), *[NOT(AND(one(agebit(e, j)), ready(E[j]))) for j in range(4) if j != i], zero(agebit(e, i)))
P = f"((_ extract 30 1) (bvadd {S(0)} ((_ zero_extend 30) {S(30)})))"
def L(e): return f"(bvadd (concat {LINE(e)} #b0) ((_ zero_extend 28) {OFF(e)}))"
live = lambda e: AND(one(e['v']), zero(e['k']))
fresh = lambda e: AND(one(e['v']), zero(e['k']), NOT(f"(= {OFF(e)} #b10)"))
out = []
for i, e in enumerate(E):
    out.append(f"(=> {AND(one(484), sel(i))} (= {L(e)} {P}))")
    out.append(f"(=> {sel(i)} (= {L(e)} {P}))")
    out.append(f"(=> {AND(one(484), live(e), *[NOT(AND(one(agebit(e, j)), live(E[j]))) for j in range(4) if j != i])} (= {L(e)} {P}))")
    out.append(f"(=> {one(e['v'])} {zero(agebit(e, i))})")
    for j in range(4):
        if j == i: continue
        out.append(f"(=> {AND(one(e['v']), zero(E[j]['v']))} {zero(agebit(e, j))})")
        out.append(f"(=> {AND(one(e['v']), one(E[j]['v']))} (not (= {S(agebit(e, j))} {S(agebit(E[j], i))})))")
        # j older than i, both live -> i holds the next line, aligned
        g = AND(fresh(e), fresh(E[j]), one(agebit(e, j)), *[NOT(AND(live(E[k]), one(agebit(e, k)), one(agebit(E[k], j)))) for k in range(4) if k not in (i, j)])
        out.append(f"(=> {g} (= {LINE(e)} (bvadd {LINE(E[j])} (_ bv1 29))))")
        out.append(f"(=> {g} (= ((_ extract 2 2) {A(e)}) #b0))")
        out.append(f"(=> {AND(g, NOT(f'(= {OFF(E[j])} #b10)'))} (= {OFF(e)} #b00))")
        out.append(f"(=> {AND(live(e), one(E[j]['v']), one(E[j]['k']))} {one(agebit(e, j))})")  # stale entries are older than live ones
        out.append(f"(=> {AND(fresh(e), live(E[j]), f'(= {OFF(E[j])} #b10)')} {one(agebit(e, j))})")  # exhausted entries are older than fresh ones
    young = [NOT(AND(one(agebit(E[j], i)), live(E[j]))) for j in range(4) if j != i]
    out.append(f"(=> {AND(fresh(e), *young)} (= {S(80)} (concat (bvadd {LINE(e)} (_ bv1 29)) #b000)))")
    out.append(f"(=> {live(e)} (bvule {OFF(e)} #b10))")
    out.append(f"(=> {AND(one(484), live(e), NOT(f'(= {OFF(e)} #b10)'), *[NOT(AND(one(agebit(e, j)), live(E[j]), NOT(f'(= {OFF(E[j])} #b10)'))) for j in range(4) if j != i])} (= {L(e)} {P}))")
open('cands.txt', 'w').write("\n".join(out) + "\n"); print(len(out))

nolive = AND(*[NOT(fresh(e)) for e in E])
extra = [one(476), f"(=> {AND(one(484), nolive)} (= ((_ extract 31 2) {S(80)}) {P}))",
         f"(=> {nolive} (= ((_ extract 31 2) {S(80)}) {P}))"]
open('cands.txt', 'a').write("\n".join(extra) + "\n"); print(len(out) + len(extra))
M = AND(*[one(k) for k in (471, 472, 473, 475, 477, 478, 479, 480, 481)])
allc = [l for l in open('cands.txt').read().splitlines() if l.strip()]
open('cands.txt', 'w').write("\n".join(f"(=> {M} {c})" for c in allc) + "\n")
open('cands.txt', 'a').write(zero(470) + "\n" + zero(474) + "\n")

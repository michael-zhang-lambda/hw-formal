"""xepic_a12 candidates: a16_p75 fetch-buffer facts (remapped) + instruction-data stability."""
import os as _os, sys as _sys
_TOOLS = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..')
_BENCH = _os.path.join(_TOOLS, '..', 'tests', 'hwmcc', 'bv', 'unsolved')
import re
one = lambda k: f"(= S({k}) #b1)"; zero = lambda k: f"(= S({k}) #b0)"
def AND(*xs): return "(and " + " ".join(xs) + " true)"
MON = [478, 479, 480, 482, 485, 486, 487, 488, 489]
M = AND(*[one(k) for k in MON])
A16M = "(and (= S(471) #b1) (= S(472) #b1) (= S(473) #b1) (= S(475) #b1) (= S(477) #b1) (= S(478) #b1) (= S(479) #b1) (= S(480) #b1) (= S(481) #b1) true)"
out = []
for l in open(_os.path.join(_TOOLS, 'a16', 'cands.txt.surv')).read().split('\n'):
    l = l.strip()
    if not l: continue
    if l.startswith(f"(=> {A16M} "):
        body = l[len(f"(=> {A16M} "):-1]
        body = body.replace("S(484)", "S(853)").replace("S(476)", "S(484)")
        out.append(f"(=> {M} {body})")
    elif l in ("(= S(470) #b0)", "(= S(474) #b0)"): pass
    else: raise SystemExit("unexpected: " + l[:200])
out += [zero(481), zero(483)]
# data stability: previous output upper half equals what the registers now present
G = [one(862), one(853)]
out.append(f"(=> {AND(M, *G, '(= Q(138) #b0)', '(= Q(135) #b1)')} (= S(861) Q(328)))")
open('cands.txt', 'w').write("\n".join(out) + "\n"); print(len(out))
# --- just-allocated entry (s_77: line lookup in flight for entry s_78)
E = [dict(v=2, k=36, f=35, off=(37, 48), age=(47, 46, 45, 44), rcv=(9, 8), req=(11, 10)),
     dict(v=3, k=41, f=52, off=(38, 57), age=(56, 55, 54, 53), rcv=(15, 14), req=(17, 16)),
     dict(v=4, k=42, f=61, off=(39, 66), age=(65, 64, 63, 62), rcv=(21, 20), req=(23, 22)),
     dict(v=5, k=43, f=70, off=(40, 75), age=(74, 73, 72, 71), rcv=(27, 26), req=(29, 28))]
ab = lambda e, j: e['age'][3 - j]
def NOT(x): return f"(not {x})"
new = []
new.append(f"(=> {AND(M, one(77))} (= (bvand S(78) (bvsub S(78) #x1)) #x0))")
new.append(f"(=> {AND(M, one(77))} (not (= S(78) #x0)))")
for k, e in enumerate(E):
    g = AND(M, one(77), f"(= ((_ extract {k} {k}) S(78)) #b1)")
    new += [f"(=> {g} {one(e['v'])})", f"(=> {g} {zero(e['f'])})", f"(=> {g} {zero(e['off'][0])})",
            f"(=> {g} {zero(e['k'])})", f"(=> {g} {AND(zero(e['rcv'][0]), zero(e['rcv'][1]))})"]
    for j in range(4):
        if j != k: new.append(f"(=> {AND(g, one(E[j]['v']))} {one(ab(e, j))} )".replace(" )", ")"))
open('cands.txt', 'a').write("\n".join(new) + "\n"); print(len(out) + len(new))
# --- word counters
START = [49, 58, 67, 76]
ERR = [(34, 33), (51, 50), (60, 59), (69, 68)]
def two(p): return f"(concat S({p[0]}) S({p[1]}))"
new = []
for k, e in enumerate(E):
    ptr = f"(bvadd ((_ zero_extend 1) S({START[k]})) {two(e['rcv'])})"
    OFF = two(e['off']); V = one(e['v']); live = AND(one(e['v']), zero(e['k']))
    clean = AND(zero(e['f']), zero(ERR[k][0]), zero(ERR[k][1]))
    new += [f"(=> {AND(M, live, clean)} (bvule {OFF} {ptr}))",
            f"(=> {AND(M, V, clean)} (bvule {OFF} {ptr}))",
            f"(=> {AND(M, live)} (bvule {ptr} #b10))",
            f"(=> {AND(M, live)} (bvule {two(e['rcv'])} {two(e['req'])}))",
            f"(=> {AND(M, V)} (bvule {two(e['rcv'])} {two(e['req'])}))",
            f"(=> {AND(M, V)} (bvule ((_ zero_extend 1) S({START[k]})) {OFF}))"]
open('cands.txt', 'a').write("\n".join(new) + "\n"); print(len(new))
# --- bus outstanding count and request/response order
DONE = [6, 12, 18, 24]; WAIT = [7, 13, 19, 25]
def z32(x2): return f"((_ zero_extend 30) {x2})"
terms = [f"(ite {one(e['v'])} (bvsub {z32(two(e['req']))} {z32(two(e['rcv']))}) #x00000000)" for e in E]
new = [f"(=> {M} (= S(851) (bvadd {' '.join(terms)})))"]
for k, e in enumerate(E):
    for j in range(4):
        if j == k: continue
        oj = AND(one(e['v']), one(E[j]['v']), one(ab(e, j)))   # j older than k
        new += [f"(=> {AND(M, oj, NOT(f'(= {two(e['req'])} #b00)'))} {one(DONE[j])})",
                f"(=> {AND(M, oj, NOT(f'(= {two(e['req'])} #b00)'))} {zero(WAIT[j])})",
                f"(=> {AND(M, oj, NOT(f'(= {two(e['rcv'])} #b00)'))} (= {two(E[j]['rcv'])} {two(E[j]['req'])}))"]
    new.append(f"(=> {AND(M, one(e['v']), one(WAIT[k]))} {zero(DONE[k])})")
open('cands.txt', 'a').write("\n".join(new) + "\n"); print(len(new))
# --- what 'done issuing' means
CACHE = [112, 114, 116, 118]
new = []
for k, e in enumerate(E):
    sr = f"(bvadd ((_ zero_extend 1) S({START[k]})) {two(e['req'])})"
    sr3 = f"(bvadd ((_ zero_extend 2) S({START[k]})) ((_ zero_extend 1) {two(e['req'])}))"
    errsel = f"(ite (= ((_ extract 0 0) {sr}) #b1) S({ERR[k][0]}) S({ERR[k][1]}))"
    why = f"(or (= S({e['req'][0]}) #b1) {one(e['f'])} (= {errsel} #b1) (and {zero(CACHE[k])} (or {one(e['k'])} (= ((_ extract 1 1) {sr}) #b1))))"
    new += [f"(=> {AND(M, one(e['v']), one(DONE[k]))} {why})",
            f"(=> {AND(M, one(e['v']))} (bvule {sr3} #b010))",
            f"(=> {AND(M, one(e['v']), zero(e['k']))} (bvule {sr3} #b010))"]
open('cands.txt', 'a').write("\n".join(new) + "\n"); print(len(new))
new = []
for k, e in enumerate(E):
    sr3 = f"(bvadd ((_ zero_extend 2) S({START[k]})) ((_ zero_extend 1) {two(e['req'])}))"
    g = AND(M, one(e['v']), one(WAIT[k]))
    new += [f"(=> {g} (bvult {sr3} #b010))", f"(=> {g} {zero(e['f'])})", f"(=> {g} {zero(e['k'])})",
            f"(=> {g} (= (concat S({ERR[k][0]}) S({ERR[k][1]})) #b00))"]
open('cands.txt', 'a').write("\n".join(new) + "\n"); print(len(new))
new = []
for k, e in enumerate(E):
    sr3 = f"(bvadd ((_ zero_extend 2) S({START[k]})) ((_ zero_extend 1) {two(e['req'])}))"
    V = one(e['v']); W8 = one(WAIT[k]); nc = zero(CACHE[k])
    new += [f"(=> {AND(M, V)} (bvule {two(e['req'])} #b10))",
            f"(=> {AND(M, V, nc)} (bvule {sr3} #b010))",
            f"(=> {AND(M, V, W8)} (bvult {two(e['req'])} #b10))",
            f"(=> {AND(M, V, W8, nc)} (bvult {sr3} #b010))"]
open('cands.txt', 'a').write("\n".join(new) + "\n"); print(len(new))
new = []
for a in range(4):
    for b in range(4):
        for c in range(4):
            if len({a, b, c}) < 3: continue
            g = AND(M, one(E[a]['v']), one(E[b]['v']), one(E[c]['v']), one(ab(E[a], b)), one(ab(E[b], c)))
            new.append(f"(=> {g} {one(ab(E[a], c))})")
open('cands.txt', 'a').write("\n".join(new) + "\n"); print(len(new))
new = [f"(=> {AND(M, one(30))} (= ((_ extract 0 0) S(0)) #b1))",
       f"(=> {AND(M, one(30), one(853))} (= ((_ extract 0 0) S(0)) #b1))"]
open('cands.txt', 'a').write("\n".join(new) + "\n")
new = []
for k, e in enumerate(E):
    g = AND(M, one(77), f"(= ((_ extract {k} {k}) S(78)) #b1)", one(862))
    new += [f"(=> {g} (= (concat S({ERR[k][0]}) S({ERR[k][1]})) #b00))", f"(=> {g} (= {two(e['req'])} #b00))",
            f"(=> {g} {zero(WAIT[k])})", f"(=> {g} {zero(DONE[k])})"]
open('cands.txt', 'a').write("\n".join(new) + "\n")
new = [f"(=> {AND(M, one(862), one(853))} (= Q(130) #b1))", f"(=> {AND(M, one(862))} (= Q(130) #b1))"]
open('cands.txt', 'a').write("\n".join(new) + "\n")
new = []
for k, e in enumerate(E):
    ptr = f"(bvadd ((_ zero_extend 1) S({START[k]})) {two(e['rcv'])})"
    OFF = two(e['off']); live = AND(one(e['v']), zero(e['k']))
    e0, e1 = ERR[k][1], ERR[k][0]   # word0 error, word1 error
    new += [f"(=> {AND(M, one(853), live, zero(e['f']))} (bvule {OFF} {ptr}))",
            f"(=> {AND(M, one(853), live, zero(START[k]), f'(bvuge {OFF} #b01)')} {zero(e0)})",
            f"(=> {AND(M, one(853), live, f'(= {OFF} #b10)')} {zero(e1)})",
            f"(=> {AND(M, one(853), live, f'(= {OFF} #b10)', zero(START[k]))} {zero(e0)})"]
open('cands.txt', 'a').write("\n".join(new) + "\n")
new = []
for k, e in enumerate(E):
    ptr = f"(bvadd ((_ zero_extend 1) S({START[k]})) {two(e['rcv'])})"
    OFF = two(e['off']); live = AND(one(e['v']), zero(e['k']))
    e0, e1 = ERR[k][1], ERR[k][0]
    new += [f"(=> {AND(M, one(853), zero(30), live, zero(e['f']))} (bvule {OFF} {ptr}))",
            f"(=> {AND(M, one(853), zero(30), live, zero(START[k]), f'(bvuge {OFF} #b01)')} {zero(e0)})",
            f"(=> {AND(M, one(853), zero(30), live, f'(= {OFF} #b10)')} {zero(e1)})",
            f"(=> {AND(M, one(853), live, zero(e['f']))} (bvule {OFF} (bvadd {ptr} ((_ zero_extend 1) S(30)))))",
            f"(=> {AND(M, one(853), zero(31), live, zero(e['f']))} (bvule {OFF} {ptr}))",
            f"(=> {AND(M, one(853), zero(31), live, zero(START[k]), f'(bvuge {OFF} #b01)')} {zero(e0)})",
            f"(=> {AND(M, one(853), zero(31), live, f'(= {OFF} #b10)')} {zero(e1)})"]
open('cands.txt', 'a').write("\n".join(new) + "\n")
new = []
for k, e in enumerate(E):
    V = one(e['v']); rcv, req = two(e['rcv']), two(e['req'])
    nxt = f"((_ extract 0 0) (bvadd ((_ zero_extend 1) S({START[k]})) {rcv}))"
    errat = f"(ite (= {nxt} #b1) S({ERR[k][0]}) S({ERR[k][1]}))"
    new += [f"(=> {AND(M, V, f'(bvult {rcv} {req})')} (= {errat} #b0))",
            f"(=> {AND(M, V, f'(= (bvsub {req} {rcv}) #b10)')} (= (concat S({ERR[k][0]}) S({ERR[k][1]})) #b00))"]
open('cands.txt', 'a').write("\n".join(new) + "\n")
new = []
for k, e in enumerate(E):
    V = one(e['v']); req = two(e['req'])
    nr = f"((_ extract 0 0) (bvadd ((_ zero_extend 1) S({START[k]})) {req}))"
    errnr = f"(ite (= {nr} #b1) S({ERR[k][0]}) S({ERR[k][1]}))"
    new += [f"(=> {AND(M, V, one(WAIT[k]))} (= {errnr} #b0))",
            f"(=> {AND(M, V, zero(DONE[k]))} (= {errnr} #b0))",
            f"(=> {AND(M, V, zero(DONE[k]))} {zero(e['f'])})"]
open('cands.txt', 'a').write("\n".join(new) + "\n")

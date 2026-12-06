"""simchk.py CANDS [runs] [len] [seed]: random simulation; report candidates violated on reachable states."""
import sys, re, random
from sim import Sim, parse, compile_, sg, sx
S = Sim(); m = S.m
cands = [l.strip() for l in open(sys.argv[1]) if l.strip() and not l.startswith(';')]
R = int(sys.argv[2]) if len(sys.argv) > 2 else 200; L = int(sys.argv[3]) if len(sys.argv) > 3 else 200
random.seed(int(sys.argv[4]) if len(sys.argv) > 4 else 1)
W = {f's_{k}': w for k, w in enumerate(S.SW)}
for _, (fn, w, b) in m.decls: W[fn] = w; W['q' + fn] = w
def cc(c):
    c = re.sub(r"Q\((\d+)\)", r"qs_t\1", c); c = re.sub(r"S\((\d+)\)", r"s_\1", c)
    return compile_(parse(c), W)[0]
code = "def chk(V):\n  return [" + ",".join(cc(c) for c in cands) + "]"
g = {'sg': sg, 'sx': sx, 'int': int}; exec(code, g); chk = g['chk']
QUIET = {k: 0 for k in range(48)}
P = {1: .04, 2: .01, 14: .5, 10: .05, 16: .5, 17: .6, 8: .7, 11: .6, 12: .6, 9: .5, 3: .8, 15: .5}
def rin(st):
    i = [random.getrandbits(w) for w in S.IW]
    for k, p in P.items(): i[k] = int(random.random() < p)
    for k in (6, 7):
        i[k] = ((1 << 21) | st[79]) if random.random() < .3 else random.getrandbits(22) & ~(1 << 21)
    if random.random() < .5: i[13] |= 3
    if random.random() < .5: i[0] &= ~1
    return i
SAVE = {}; viol = {}; steps = 0; bads = 0
for r in range(R):
    o = [random.getrandbits(w) for w in S.SW]; i0 = rin([0] * len(S.SW))
    V = {f'o_{k}': v for k, v in enumerate(o)}; V.update({f'i_{k}': v for k, v in enumerate(i0)})
    st = S.init(V)
    if not S.cons(S.env(st, i0)): continue
    for t in range(L):
        for tries in range(50):
            inp = rin(st); V = S.env(st, inp)
            nxt = S.step(V)
            if S.cons(S.env(nxt, inp)): break
        else: break
        # evaluate candidates at st (with quiet helper copies)
        qi = list(inp)
        for k, v in QUIET.items(): qi[k] = v
        Vq = S.env(st, qi); S.step(Vq)
        for kk, vv in Vq.items():
            if kk.startswith('s_t'): V['q' + kk] = vv
        res = chk(V); steps += 1
        if S.bad(V): bads += 1
        for j, ok in enumerate(res):
            if not ok and j not in viol: viol[j] = (r, t); SAVE[j] = (list(st), list(inp))
        st = nxt
print(f"steps={steps} bad={bads} violated={len(viol)}")
for j in sorted(viol): print(f"  #{j} first at run {viol[j][0]} step {viol[j][1]}")
import pickle; pickle.dump(SAVE, open(sys.argv[1] + '.viol', 'wb'))
open(sys.argv[1] + '.ok', 'w').write("\n".join(c for j, c in enumerate(cands) if j not in viol) + "\n")

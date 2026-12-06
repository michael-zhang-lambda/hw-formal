"""Layered, protocol-derived candidates for pgm_protocol_8 prop6.
A: value ranges.  B: process-location well-formedness and pairwise control coupling.
C: location-aware message views of the channels and the protocol relations over them."""
from dsl import *
import itertools, pickle, sys
CH3 = ('SN', 'NR'); CH1 = ('NS', 'RN'); J = range(6)
out = []
cand = out.append
# ---------- A: ranges
for n in NAMES:
    if n == 'dve_invalid' or n.startswith('a_'): continue
    for c in range(0, 14): cand(le(V(n), C(c)))
for X in CH3:
    for k in range(7): cand(OR(*[eq(V(f'v_buf_0_{X}_{k}'), C(u)) for u in (0, 3, 6, 9)]))
# ---------- B: locations
locs = []  # (proc, loc, pred)
for proc, (base, others) in PROC.items():
    bits = [(f"a_{o}" if proc in ('sender', 'element', 'receiver') else f"a_q_{o}_{proc}") for o in others]
    for b in bits: cand(IMP(eq(V(base), C(0)), eq(V(b), C(0))))
    for b1, b2 in itertools.combinations(bits, 2): cand(NOT(AND(eq(V(b1), C(1)), eq(V(b2), C(1)))))
    cand(IMP(eq(V(base), C(1)), OR(*[eq(V(b), C(1)) for b in bits])))
    for l in [INITLOC[proc]] + others:
        if proc in ('SN', 'NR', 'NS', 'RN') and l != 'q': l = l
        locs.append((proc, l, at(proc, l)))
for (p1, l1, a1), (p2, l2, a2) in itertools.combinations(locs, 2):
    if p1 != p2: cand(NOT(AND(a1, a2)))
# ---------- C: message views
def atany(X, ls): return OR(*[at(X, l) for l in ls])
OUT3 = ('out_1', 'out_2', 'out_3')
def typ(X, j):
    if j == 0: return V(f'v_buf_0_{X}_0')
    return ITE(atany(X, OUT3), V(f'v_buf_0_{X}_{j-1}'), V(f'v_buf_0_{X}_{j}'))
def seq(X, j):
    if X in CH1:
        if j == 0: return V(f'v_buf_0_{X}_0')
        return ITE(at(X, 'out_1'), V(f'v_buf_0_{X}_{j-1}'), V(f'v_buf_0_{X}_{j}'))
    if j == 0: return V(f'v_buf_1_{X}_0')
    return ITE(atany(X, ('out_2', 'out_3')), V(f'v_buf_1_{X}_{j-1}'), V(f'v_buf_1_{X}_{j}'))
def tm(X, j): return V(f'v_{X}_time_{j}')
size = lambda X: V(f'v_{X}_size')
def pres(X, j):
    outs = OUT3 if X in CH3 else ('out_1',)
    if j == 0: return AND(lt(C(0), size(X)), NOT(atany(X, outs)))
    return lt(C(j), size(X))
LEAD, TL, X_ = V('v_RXW_LEAD'), V('v_TXW_LEAD'), V('v_x')
rev = lambda X, j: OR(eq(typ(X, j), C(6)), eq(typ(X, j), C(3)))
for X in CH3 + CH1:
    for j in J:
        cand(IMP(AND(at(X, 'q'), le(size(X), C(j))), eq(tm(X, j), C(0))))
        cand(IMP(pres(X, j), le(tm(X, j), C(3))))
        cand(IMP(pres(X, j), le(C(1), tm(X, j)))) if False else None
        if j + 1 < 6:
            cand(IMP(pres(X, j + 1), le(tm(X, j), tm(X, j + 1))))
            cand(IMP(pres(X, j + 1), eq(tm(X, j), tm(X, j + 1))))
for X in CH3:
    for j in J:
        for t in (6, 3, 9):
            g = AND(pres(X, j), eq(typ(X, j), C(t)))
            for c in range(0, 5): cand(IMP(g, le(seq(X, j), add(LEAD, C(c)))))
            for c in range(0, 3): cand(IMP(g, le(add(LEAD, C(c)), seq(X, j))))
            cand(IMP(g, le(seq(X, j), TL)))
        for j2 in J:
            if j2 <= j: continue
            g = AND(pres(X, j), pres(X, j2), rev(X, j), rev(X, j2))
            cand(IMP(g, le(seq(X, j), seq(X, j2))))
            for c in range(0, 5): cand(IMP(g, le(seq(X, j2), add(seq(X, j), C(c)))))
for jn in J:
    for js in J:
        g = AND(pres('NR', jn), pres('SN', js), rev('NR', jn), rev('SN', js))
        cand(IMP(g, le(seq('NR', jn), seq('SN', js))))
        for c in range(0, 6): cand(IMP(g, le(seq('SN', js), add(seq('NR', jn), C(c)))))
for c in range(0, 6):
    cand(IMP(AND(pres('SN', 0), rev('SN', 0), eq(size('NR'), C(0)), at('NR', 'q'), at('element', 'e0')), le(seq('SN', 0), add(LEAD, C(c)))))
SEQ, PE = V('v_seq'), V('v_packet_element')
ELOCS = ('e0_2', 'e1', 'e_odata', 'e_odata1', 'e_odata2', 'e_spm', 'e_spm1', 'e_spm2', 'e_rdata', 'e_rdata1', 'e_rdata2')
for loc in ELOCS:
    for c in range(0, 6): cand(IMP(at('element', loc), le(SEQ, add(LEAD, C(c)))))
    for j in J:
        g = AND(at('element', loc), pres('NR', j), rev('NR', j))
        for c in range(0, 5): cand(IMP(g, le(SEQ, add(seq('NR', j), C(c)))))
        cand(IMP(g, le(seq('NR', j), SEQ)))
        cand(IMP(AND(at('element', loc), pres('SN', j), rev('SN', j)), le(SEQ, seq('SN', j))))
SR, PR = V('v_sqn_receiver'), V('v_packet_receiver')
for loc in ('r_trail', 'r_out', 'r_tmp', 'r3', 'r4'):
    for t in (6, 3, 9):
        g = AND(at('receiver', loc), eq(PR, C(t)))
        for c in range(0, 5): cand(IMP(g, le(SR, add(LEAD, C(c)))))
        for c in range(0, 5): cand(IMP(g, le(add(V('v_RN_size'), SR), add(LEAD, C(c)))))
        for j in J: cand(IMP(AND(g, pres('NR', j), rev('NR', j)), le(SR, seq('NR', j))))
for X in CH1:
    for j in J:
        cand(IMP(pres(X, j), le(seq(X, j), LEAD)))
        if j + 1 < 6: cand(IMP(AND(pres(X, j), pres(X, j + 1)), eq(seq(X, j + 1), add(seq(X, j), C(1)))))
    for s in range(1, 7):
        cand(IMP(AND(at(X, 'q'), eq(size(X), C(s))), eq(seq(X, s - 1), LEAD)))
        cand(IMP(AND(at(X, 'q'), eq(size(X), C(s)), NOT(at('receiver', 'r4'))), eq(seq(X, s - 1), LEAD)))
for v in ('v_packet_element', 'v_packet_global', 'v_rs_0', 'v_rs_1', 'v_rs_2'): cand(le(V(v), LEAD))
TIM = [X_] + [tm(X, j) for X in CH3 + CH1 for j in range(3)]
for a, b in itertools.permutations(TIM, 2):
    for c in range(-3, 6):
        cand(le(a, add(b, C(c))) if c >= 0 else le(add(a, C(-c)), b))
for j in J:
    for X in CH3:
        for g in (AND(pres('RN', 0), pres(X, j), rev(X, j), lt(add(LEAD, C(1)), seq(X, j))),
                  AND(pres('RN', 0), pres(X, j), eq(typ(X, j), C(3)), lt(LEAD, seq(X, j)))):
            for c in range(0, 4): cand(IMP(g, le(add(tm('RN', 0), C(c)), tm(X, j) if X == 'NR' else add(tm(X, j), C(3)))))
out = [IMP(VALID, p) for p in out if p is not None]
pickle.dump(out, open('cands2.pkl', 'wb')); print(len(out), file=sys.stderr)
extra = []
for loc in ('e1', 'e_odata', 'e_odata1', 'e_odata2', 'e_spm', 'e_spm1', 'e_spm2', 'e_rdata', 'e_rdata1', 'e_rdata2', 'e0_1', 'e0_2'):
    extra.append(IMP(at('element', loc), OR(*[eq(PE, C(u)) for u in (3, 6, 9)])))
for loc in ('r0_1', 'r0_2', 'r_trail', 'r_out', 'r_tmp', 'r3', 'r4'):
    extra.append(IMP(at('receiver', loc), OR(*[eq(PR, C(u)) for u in (3, 6, 9)])))
SEQS = ['v_RXW_LEAD', 'v_RXW_TRAIL', 'v_TXW_LEAD', 'v_TXW_TRAIL', 'v_sqn_global', 'v_seq', 'v_sqn_receiver', 'v_trail_element', 'v_trail_receiver', 'v_packet_element', 'v_packet_global', 'v_outdata']
for a, b in itertools.permutations(SEQS, 2):
    for c in range(0, 3): extra.append(le(V(a), add(V(b), C(c))))
for X in CH3:
    for j in J:
        extra.append(IMP(pres(X, j), OR(*[eq(typ(X, j), C(u)) for u in (3, 6, 9)])))
        for t in (6, 3, 9):
            extra.append(IMP(AND(pres(X, j), eq(typ(X, j), C(t))), le(seq(X, j), V('v_TXW_LEAD'))))
out2 = pickle.load(open('cands2.pkl', 'rb')) + [IMP(VALID, p) for p in extra]
pickle.dump(out2, open('cands2.pkl', 'wb')); print(len(out2), file=sys.stderr)

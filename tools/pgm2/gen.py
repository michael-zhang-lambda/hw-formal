"""Protocol-derived candidate templates for pgm_protocol_8 prop6 (see METHODS.md)."""
from dsl import *
import itertools, random, pickle, sys
CH3 = ('SN', 'NR'); CH1 = ('NS', 'RN'); K = range(5)
size = lambda X: V(f'v_{X}_size')
tm = lambda X, k: V(f'v_{X}_time_{k}')
typ = lambda X, k: V(f'v_buf_0_{X}_{k}')
sq = lambda X, k: V(f'v_buf_1_{X}_{k}') if X in CH3 else V(f'v_buf_0_{X}_{k}')
idle = lambda X: at(X, 'q')
pres = lambda X, k: AND(idle(X), lt(C(k), size(X)))
LEAD, TL, SQN, X_ = V('v_RXW_LEAD'), V('v_TXW_LEAD'), V('v_sqn_global'), V('v_x')
rev = lambda X, k: OR(eq(typ(X, k), C(6)), eq(typ(X, k), C(3)))
out = []
def cand(p): out.append(p)
# --- channel shape
for X in CH3 + CH1:
    for c in range(1, 8): cand(le(size(X), C(c)))
    for k in K:
        cand(IMP(AND(idle(X), le(size(X), C(k))), eq(tm(X, k), C(0))))
        cand(IMP(pres(X, k), le(tm(X, k), C(3))))
        if k + 1 < 5:
            cand(IMP(pres(X, k + 1), le(tm(X, k), tm(X, k + 1))))
            cand(IMP(pres(X, k + 1), eq(tm(X, k), tm(X, k + 1))))
# --- sequence numbers in SN/NR relative to RXW_LEAD, TXW_LEAD, and to each other
for X in CH3:
    for k in K:
        for t in (6, 3, 9):
            g = AND(pres(X, k), eq(typ(X, k), C(t)))
            for c in range(0, 5): cand(IMP(g, le(sq(X, k), add(LEAD, C(c)))))
            for c in range(0, 3): cand(IMP(g, le(add(LEAD, C(c)), sq(X, k))))
            cand(IMP(g, le(sq(X, k), TL)))
        for k2 in K:
            if k2 <= k: continue
            g = AND(pres(X, k2), rev(X, k), rev(X, k2))
            cand(IMP(g, le(sq(X, k), sq(X, k2))))
            for c in range(0, 5): cand(IMP(g, le(sq(X, k2), add(sq(X, k), C(c)))))
# cross channel: NR entries are downstream of SN entries
for kn in K:
    for ks in K:
        g = AND(pres('NR', kn), pres('SN', ks), rev('NR', kn), rev('SN', ks))
        cand(IMP(g, le(sq('NR', kn), sq('SN', ks))))
        for c in range(0, 6): cand(IMP(g, le(sq('SN', ks), add(sq('NR', kn), C(c)))))
# SN head when NR is empty and the element is idle
for c in range(0, 6):
    cand(IMP(AND(pres('SN', 0), rev('SN', 0), idle('NR'), eq(size('NR'), C(0)), at('element', 'e0')), le(sq('SN', 0), add(LEAD, C(c)))))
# element-held message (seq) vs downstream/upstream/lead
SEQ, PE = V('v_seq'), V('v_packet_element')
for loc in ('e1', 'e_odata', 'e_odata1', 'e_odata2', 'e_spm', 'e_spm1', 'e_spm2', 'e_rdata', 'e_rdata1', 'e_rdata2', 'e0_2'):
    for c in range(0, 6): cand(IMP(at('element', loc), le(SEQ, add(LEAD, C(c)))))
    for k in K:
        g = AND(at('element', loc), pres('NR', k), rev('NR', k))
        for c in range(0, 5): cand(IMP(g, le(SEQ, add(sq('NR', k), C(c)))))
        cand(IMP(g, le(sq('NR', k), SEQ)))
        g = AND(at('element', loc), pres('SN', k), rev('SN', k))
        cand(IMP(g, le(SEQ, sq('SN', k))))
for loc in ('e1', 'e_odata', 'e_odata1', 'e_odata2', 'e_spm', 'e_spm1', 'e_spm2', 'e_rdata', 'e_rdata1', 'e_rdata2'):
    for t in (6, 3, 9): cand(IMP(at('element', loc), OR(*[eq(PE, C(u)) for u in (6, 3, 9)])))
# receiver-held message
SR, PR = V('v_sqn_receiver'), V('v_packet_receiver')
for loc in ('r_trail', 'r_out', 'r_tmp', 'r3', 'r4'):
    for t in (6, 3, 9):
        g = AND(at('receiver', loc), eq(PR, C(t)))
        for c in range(0, 5): cand(IMP(g, le(SR, add(LEAD, C(c)))))
        for c in range(0, 5): cand(IMP(g, le(add(V('v_RN_size'), SR), add(LEAD, C(c)))))
        for k in K:
            gg = AND(g, pres('NR', k), rev('NR', k))
            cand(IMP(gg, le(SR, sq('NR', k))))
# --- RN/NS: NAKs
for X in CH1:
    for k in K:
        cand(IMP(pres(X, k), le(sq(X, k), LEAD)))
        if k + 1 < 5: cand(IMP(pres(X, k + 1), eq(sq(X, k + 1), add(sq(X, k), C(1)))))
    for s in range(1, 6):
        cand(IMP(AND(idle(X), eq(size(X), C(s))), eq(sq(X, s - 1), LEAD)))
        cand(IMP(AND(idle(X), eq(size(X), C(s)), NOT(at('receiver', 'r4'))), eq(sq(X, s - 1), LEAD)))
for v in ('v_packet_element', 'v_packet_global', 'v_rs_0', 'v_rs_1', 'v_rs_2'):
    cand(le(V(v), LEAD))
cand(IMP(eq(V('v_rs_len'), C(0)), eq(V('v_rs_0'), C(0))))
for c in range(0, 6): cand(le(V('v_rs_len'), C(c)))
# --- timing: x, channel times, RN time
TIM = [X_] + [tm(X, k) for X in CH3 + CH1 for k in range(3)]
for a, b in itertools.permutations(TIM, 2):
    for c in range(-3, 6):
        cand(le(a, add(b, C(c)))) if c >= 0 else cand(le(add(a, C(-c)), b))
for k in K:
    for X in CH3:
        g = AND(pres('RN', 0), pres(X, k), rev(X, k), lt(add(LEAD, C(1)), sq(X, k)))
        for c in range(0, 4): cand(IMP(g, le(add(tm('RN', 0), C(c)), tm(X, k) if X == 'NR' else add(tm(X, k), C(3)))))
        g = AND(pres('RN', 0), pres(X, k), eq(typ(X, k), C(3)), lt(LEAD, sq(X, k)))
        for c in range(0, 4): cand(IMP(g, le(add(tm('RN', 0), C(c)), tm(X, k) if X == 'NR' else add(tm(X, k), C(3)))))
for c in range(0, 6): cand(le(X_, C(c)))
out = [IMP(VALID, p) for p in out]
pickle.dump(out, open('cands.pkl', 'wb'))
print(len(out), file=sys.stderr)

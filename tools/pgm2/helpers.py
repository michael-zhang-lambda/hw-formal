"""Well-formedness helpers in the corrected message-view terms."""
from views import *
import itertools
H = []
OUTS3 = ['out_1', 'out_2', 'out_3']
for X in ('SN', 'NR', 'NS', 'RN'):
    outs = OUTS3 if X in ('SN', 'NR') else ['out_1']
    ins = ['in_1', 'in_2', 'in_3'] if X in ('SN', 'NR') else ['in_1']
    H.append(IMP(anyat(X, outs), le(C(1), sz(X))))
    H.append(IMP(anyat(X, ins), le(sz(X), C(6))))
    for k in range(1, 8): H.append(le(sz(X), C(k)))
    for j in range(7):
        H.append(IMP(le(sz(X), C(j)), eq(T(X, j), C(0))))
        H.append(IMP(lt(C(j), sz(X)), le(T(X, j), C(3))))
        if j + 1 < 7: H.append(IMP(lt(C(j + 1), sz(X)), le(T(X, j), T(X, j + 1))))
    if X in ('SN', 'NR'):
        for g, ty, sq, base, t in chan_slots(X, 0, 0):
            H.append(IMP(g, OR(eq(ty, C(3)), eq(ty, C(6)), eq(ty, C(9)))))
PE, PR, SEQ, SR = V('v_packet_element'), V('v_packet_receiver'), V('v_seq'), V('v_sqn_receiver')
for l in ['e0_1'] + E_: H.append(IMP(at('element', l), OR(eq(PE, C(3)), eq(PE, C(6)), eq(PE, C(9)))))
for l, t in (('e_odata', 6), ('e_odata1', 6), ('e_odata2', 6), ('e_rdata', 9), ('e_rdata1', 9), ('e_rdata2', 9), ('e_spm', 3), ('e_spm1', 3), ('e_spm2', 3)):
    H.append(IMP(at('element', l), eq(PE, C(t))))
for l in ['r0_1'] + R_: H.append(IMP(at('receiver', l), OR(eq(PR, C(3)), eq(PR, C(6)), eq(PR, C(9)))))
H.append(IMP(at('receiver', 'r4'), OR(AND(OR(eq(PR, C(6)), eq(PR, C(9))), lt(add(RL, C(1)), SR)), AND(eq(PR, C(3)), lt(RL, SR)))))
# sequence-number bookkeeping
SQ, TT, RT = V('v_sqn_global'), V('v_TXW_TRAIL'), V('v_RXW_TRAIL')
H += [le(SQ, add(TL, C(1))), le(TL, SQ), le(TT, add(TL, C(1))), le(RT, add(RL, C(1))), le(C(1), SQ), le(C(1), TT), le(C(1), RT)]
H.append(IMP(anyat('sender', ['s0_1', 's0_2']), le(SQ, TL)))
H.append(IMP(AND(at('sender', 's0'), lt(TL, SQ)), le(C(0), C(0))))
for v in ('v_packet_global',): H.append(IMP(anyat('sender', ['s1', 's1_1', 's1_2']), le(V(v), RL)))
for X in ('NS',):
    for j in range(7):
        H.append(IMP(AND(anyat(X, ['q', 'in_1']), lt(C(j), sz(X))), le(V(f'v_buf_0_{X}_{j}'), RL)))
        if j: H.append(IMP(AND(at(X, 'out_1'), lt(C(j), sz(X))), le(V(f'v_buf_0_{X}_{j-1}'), RL)))
        H.append(IMP(AND(at(X, 'in_1'), eq(sz(X), C(j))), le(V(f'v_buf_0_{X}_{j}'), RL)))
H.append(IMP(at('sender', 's1'), le(V('v_packet_global'), RL)))
H.append(IMP(at('element', 'e_nak'), le(PE, RL)))
for k in range(6): H.append(IMP(lt(C(k), V('v_rs_len')), le(V(f'v_rs_{k}'), RL)))
H.append(le(V('v_rs_len'), C(5)))
# trail fields bounded by TXW_TRAIL
for X in ('SN', 'NR'):
    for j in range(7):
        H.append(IMP(AND(anyat(X, ['q', 'in_1', 'in_2', 'in_3']), lt(C(j), sz(X))), le(b(X, 2, j), TT)))
        if j: H.append(IMP(AND(anyat(X, ['out_1', 'out_2']), lt(C(j), sz(X))), le(b(X, 2, j), TT)))
        if j: H.append(IMP(AND(at(X, 'out_3'), lt(C(j), sz(X))), le(b(X, 2, j - 1), TT)))
        H.append(IMP(AND(at(X, 'in_3'), eq(sz(X), C(j))), le(b(X, 2, j), TT)))
    H.append(IMP(anyat(X, ['out_1', 'out_2']), le(b(X, 2, 0), TT)))
H.append(IMP(anyat('element', ['e1'] + E_[1:]), le(V('v_trail_element'), TT)))
H.append(IMP(anyat('receiver', ['r_trail', 'r_out', 'r_tmp', 'r3', 'r4']), le(V('v_trail_receiver'), TT)))
H.append(IMP(anyat('receiver', ['r_out', 'r_tmp']), lt(RT, V('v_trail_receiver'))))
H.append(IMP(at('receiver', 'r_tmp'), le(RT, RL)))
H.append(IMP(anyat('receiver', ['r3', 'r4']), le(V('v_trail_receiver'), RT)))
# clock-related
H.append(IMP(anyat('sender', ['s0_3', 's0_4']), AND(eq(c, C(3)), eq(x, C(0)))))
H.append(IMP(anyat('sender', ['s0_5', 's0_6']), AND(eq(x, C(0)), eq(TL, C(12)))))
H.append(IMP(eq(V('v_close'), C(0)), AND(eq(TL, C(12)), eq(c, C(0)))))
H.append(le(V('v_nloss'), C(5)))
H = [IMP(VALID, p) for p in H]
if __name__ == '__main__':
    import pickle, sys
    pickle.dump(H, open('helpers.pkl', 'wb')); print(len(H), file=sys.stderr)
H2 = []
SQ = V('v_sqn_global')
for s in range(7):
    def nb(X, f): return b(X, f, s)
    g = lambda X, loc: AND(at(X, loc), eq(sz(X), C(s)))
    H2 += [IMP(AND(g('SN', 'in_1'), at('sender', 's0_1')), eq(nb('SN', 0), C(6))),
           IMP(AND(g('SN', 'in_2'), at('sender', 's0_2')), AND(eq(nb('SN', 0), C(6)), eq(nb('SN', 1), SQ))),
           IMP(AND(g('SN', 'in_1'), at('sender', 's0_3')), eq(nb('SN', 0), C(3))),
           IMP(AND(g('SN', 'in_2'), at('sender', 's0_4')), AND(eq(nb('SN', 0), C(3)), eq(nb('SN', 1), TL))),
           IMP(AND(g('SN', 'in_1'), at('sender', 's0_5')), eq(nb('SN', 0), C(3))),
           IMP(AND(g('SN', 'in_2'), at('sender', 's0_6')), AND(eq(nb('SN', 0), C(3)), eq(nb('SN', 1), TL))),
           IMP(AND(g('SN', 'in_1'), at('sender', 's1_1')), eq(nb('SN', 0), C(9))),
           IMP(AND(g('SN', 'in_2'), at('sender', 's1_2')), AND(eq(nb('SN', 0), C(9)), eq(nb('SN', 1), V('v_packet_global')))),
           IMP(g('SN', 'in_3'), at('sender', 's0')),
           IMP(g('NR', 'in_3'), at('element', 'e0')),
           IMP(AND(g('RN', 'in_1')), le(nb('RN', 0), RL))]
    for e in ('odata', 'rdata', 'spm'):
        H2 += [IMP(AND(g('NR', 'in_1'), at('element', f'e_{e}1')), eq(nb('NR', 0), PE)),
               IMP(AND(g('NR', 'in_2'), at('element', f'e_{e}2')), AND(eq(nb('NR', 0), PE), eq(nb('NR', 1), SEQ)))]
H2.append(IMP(le(SQ, TL), eq(x, C(0))))
H2.append(IMP(anyat('sender', ['s1', 's1_1', 's1_2']), le(V('v_packet_global'), TL)))
H2.append(IMP(anyat('sender', ['s1_1', 's1_2']), le(V('v_TXW_TRAIL'), V('v_packet_global'))))
H2.append(le(V('v_rs_len'), C(6)))
H += [IMP(VALID, p) for p in H2]
H = [h for h in H if 'v_rs_' not in repr(h) or 'v_rs_len' in repr(h) and 'v_rs_0' not in repr(h)]
if __name__ == '__main__':
    pickle.dump(H, open('helpers.pkl', 'wb')); print(len(H), file=sys.stderr)

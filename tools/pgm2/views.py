"""Design-level invariant for pgm_protocol_8 prop6 (RN overflow).
Argument:
 (lag)  RXW_LEAD >= value of the last *delivered* SPM.  The sender's latest SPM carries TL-c.
        If it is delivered: TL-RXW_LEAD <= c.  If in flight: the previous one (TL-c-3) is delivered.
 (time) An SPM is in flight at most 6 ticks; TL advances need x>=5 and reset x; so while an SPM is in
        flight c<=1, with x <= elapsed (c=0) or x+5 <= elapsed (c=1).  Hence TL-RXW_LEAD <= 4.
 (nak)  NAKs enter RN as RXW_LEAD+1 (then RXW_LEAD++), so RN holds strictly increasing values <= RXW_LEAD,
        each >= TL-3 at insertion.  A NAK lives <= 3 ticks, so TL advances at most once meanwhile:
        v >= TL-3, or v >= TL-4 and x <= elapsed.  So RN holds <= 5 entries.
Elapsed time of a slot = base - time (SN: 3-t, element: 3, NR: 6-t, receiver: 6)."""
from dsl import *
E_ = ['e0_2', 'e1', 'e_odata', 'e_odata1', 'e_odata2', 'e_rdata', 'e_rdata1', 'e_rdata2', 'e_spm', 'e_spm1', 'e_spm2']
R_ = ['r0_2', 'r_trail', 'r_out', 'r_tmp', 'r3', 'r4']
TL, RL, c, x, TT = V('v_TXW_LEAD'), V('v_RXW_LEAD'), V('v_c'), V('v_x'), V('v_TXW_TRAIL')
def anyat(P, ls): return OR(*[at(P, l) for l in ls])
def b(X, f, j): return V(f'v_buf_{f}_{X}_{j}')
def T(X, j): return V(f'v_{X}_time_{j}')
def sz(X): return V(f'v_{X}_size')
def chan_slots(X, base_entry, base_new):
    """(guard, type, seq, base, timevar) for messages in 3-field channel X (old numbering)."""
    out = []
    for j in range(7):
        g = AND(anyat(X, ['q', 'in_1', 'in_2', 'in_3']), lt(C(j), sz(X)))
        out.append((g, b(X, 0, j), b(X, 1, j), base_entry, T(X, j)))
        if j >= 1:
            out.append((AND(at(X, 'out_1'), lt(C(j), sz(X))), b(X, 0, j - 1), b(X, 1, j), base_entry, T(X, j)))
            out.append((AND(anyat(X, ['out_2', 'out_3']), lt(C(j), sz(X))), b(X, 0, j - 1), b(X, 1, j - 1), base_entry, T(X, j)))
        out.append((AND(at(X, 'in_3'), eq(sz(X), C(j))), b(X, 0, j), b(X, 1, j), base_new, None))
    return out
def msg_slots():
    s = chan_slots('SN', 3, 0)
    PE, SEQ = V('v_packet_element'), V('v_seq')
    s.append((at('element', 'e0_1'), PE, b('SN', 1, 0), 3, None))
    s.append((anyat('element', E_), PE, SEQ, 3, None))
    s += chan_slots('NR', 6, 3)
    PR, SR = V('v_packet_receiver'), V('v_sqn_receiver')
    s.append((at('receiver', 'r0_1'), PR, b('NR', 1, 0), 6, None))
    s.append((anyat('receiver', R_), PR, SR, 6, None))
    return s
def xle(k, base, t):  # x + k <= base - t
    return le(add(x, C(k)) if t is None else add(add(x, C(k)), t), C(base))
def rn_slots():
    out = []
    for j in range(7):
        out.append((AND(anyat('RN', ['q', 'in_1']), lt(C(j), sz('RN'))), V(f'v_buf_0_RN_{j}'), 3, T('RN', j)))
        if j >= 1: out.append((AND(at('RN', 'out_1'), lt(C(j), sz('RN'))), V(f'v_buf_0_RN_{j-1}'), 3, T('RN', j)))
        out.append((AND(at('RN', 'in_1'), eq(sz('RN'), C(j))), V(f'v_buf_0_RN_{j}'), 0, None))
    return out
core = []
spm_g = []
for g, ty, sq, base, t in msg_slots():
    G = AND(g, eq(ty, C(3)))
    spm_g.append(G)
    core.append(IMP(G, eq(add(sq, c), TL)))
    fresh = OR(lt(TL, C(12)), eq(TT, C(8)))   # no trail-only step since TL stopped at 12
    core.append(IMP(G, OR(AND(eq(c, C(0)), fresh, xle(0, base, t)),
                          AND(OR(AND(eq(c, C(1)), fresh), AND(eq(c, C(0)), eq(TL, C(12)), eq(TT, C(9)))), xle(5, base, t)),
                          AND(eq(TL, C(12)), eq(c, C(0)), eq(TT, C(13))))))
    for tt in (6, 3): core.append(IMP(AND(g, eq(ty, C(tt))), le(sq, TL)))
    core.append(IMP(AND(g, eq(ty, C(9))), le(sq, RL)))
    if t is not None: core.append(IMP(g, le(t, C(3))))
core.append(OR(le(TL, add(RL, c)), AND(OR(*spm_g), le(TL, add(add(RL, c), C(3))))))
core.append(IMP(eq(c, C(3)), AND(eq(x, C(0)), OR(lt(TL, C(12)), eq(TT, C(8))))))
core += [le(c, C(3)), le(x, C(5)), le(TL, C(12)), le(RL, TL)]
core.append(IMP(lt(TL, C(12)), OR(AND(le(TL, C(5)), eq(TT, C(1))), AND(le(C(5), TL), eq(add(TT, C(4)), TL)))))
core.append(IMP(eq(TL, C(12)), AND(le(C(8), TT), le(TT, C(13)))))
core.append(IMP(anyat('sender', ['s0_5', 's0_6']), AND(eq(TT, C(13)), eq(TL, C(12)), eq(V('v_close'), C(1)), eq(x, C(0)))))
core.append(IMP(AND(eq(V('v_close'), C(1)), eq(TL, C(12)), eq(TT, C(13))), eq(x, C(0))))
for g, v, base, t in rn_slots():
    core.append(IMP(g, AND(le(v, RL), OR(le(TL, add(v, C(3))), AND(le(TL, add(v, C(4))), xle(0, base, t))))))
    if t is not None: core.append(IMP(g, le(t, C(3))))
for j in range(6):
    core.append(IMP(AND(anyat('RN', ['q', 'in_1']), lt(C(j + 1), sz('RN'))), lt(V(f'v_buf_0_RN_{j}'), V(f'v_buf_0_RN_{j+1}'))))
    core.append(IMP(AND(at('RN', 'in_1'), eq(sz('RN'), C(j + 1))), lt(V(f'v_buf_0_RN_{j}'), V(f'v_buf_0_RN_{j+1}'))))
    if j >= 1: core.append(IMP(AND(at('RN', 'out_1'), lt(C(j + 1), sz('RN'))), lt(V(f'v_buf_0_RN_{j-1}'), V(f'v_buf_0_RN_{j}'))))
core.append(le(sz('RN'), C(6)))
# handshake coupling (synchronous channel pairs)
couple = [('element', 'e0_1', 'SN', 'out_1'), ('element', 'e0_2', 'SN', 'out_2'), ('receiver', 'r0_1', 'NR', 'out_1'), ('receiver', 'r0_2', 'NR', 'out_2')]
for e in ('odata', 'rdata', 'spm'):
    couple += [('element', f'e_{e}1', 'NR', 'in_1'), ('element', f'e_{e}2', 'NR', 'in_2')]
for s1, s2 in (('s0_1', 's0_2'), ('s0_3', 's0_4'), ('s0_5', 's0_6'), ('s1_1', 's1_2')):
    couple += [('sender', s1, 'SN', 'in_1'), ('sender', s2, 'SN', 'in_2')]
for P, l, Q, m_ in couple: core.append(IMP(at(P, l), at(Q, m_)))
for Q, m_, opts in (('SN', 'in_1', [('sender', l) for l in ('s0_1', 's0_3', 's0_5', 's1_1')]), ('SN', 'in_2', [('sender', l) for l in ('s0_2', 's0_4', 's0_6', 's1_2')]),
                    ('SN', 'out_1', [('element', 'e0_1')]), ('SN', 'out_2', [('element', 'e0_2')]), ('NR', 'out_1', [('receiver', 'r0_1')]), ('NR', 'out_2', [('receiver', 'r0_2')]),
                    ('NR', 'in_1', [('element', f'e_{e}1') for e in ('odata', 'rdata', 'spm')]), ('NR', 'in_2', [('element', f'e_{e}2') for e in ('odata', 'rdata', 'spm')])):
    core.append(IMP(at(Q, m_), OR(*[at(P, l) for P, l in opts])))
core = [IMP(VALID, p) for p in core]
if __name__ == '__main__':
    import pickle, sys
    pickle.dump(core, open('core.pkl', 'wb')); print(len(core), file=sys.stderr)

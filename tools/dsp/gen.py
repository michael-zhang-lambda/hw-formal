"""Candidate invariants for dspfilters_fastfir_second_p10 from the fastfir pipeline structure."""
idx = {}
for e in open('states.txt').read().split(';'):
    if e.strip():
        k, n, w = e.split(' '); idx[n] = int(k)
S = lambda n: f"S({idx[n]})"
IMP, CSI, CTC = S('_state_0'), S('f_counts_since_impulse'), S('f_counts_to_clear')
tap = lambda j: S(f'FILTER[{j}].tapk.tap')
acc = lambda j: S(f'FILTER[{j}].tapk.o_acc')
prod = lambda j: S(f'FILTER[{j}].tapk.product')
ds = lambda j: S(f'FILTER[{j}].tapk.delayed_sample')
def V(j):  # exact product tap_j * impulse (18 bits), as an ite over the legal impulse values
    t = f"((_ sign_extend 9) {tap(j)})"
    e = "(_ bv0 18)"
    for m in range(9):
        pos, neg = (1 << m), (512 - (1 << m)) % 512
        sh = f"(bvshl {t} (_ bv{m} 18))"
        if m < 8: e = f"(ite (= {IMP} (_ bv{pos} 9)) {sh} {e})"
        e = f"(ite (= {IMP} (_ bv{neg} 9)) (bvneg {sh}) {e})"
    return e
V23 = lambda j: f"((_ sign_extend 5) {V(j)})"
c10 = lambda c: f"(_ bv{c} 10)"
out = [f"(bvule {CSI} {c10(17)})"]
for k in range(16):
    out.append(f"(=> (= {CSI} {c10(1)}) (= {prod(k)} {V(k)}))")
    if k < 15: out.append(f"(=> (= {CSI} {c10(1)}) (= {ds(k)} {IMP}))")
    out.append(f"(=> (bvuge {CSI} {c10(2)}) (= {prod(k)} (_ bv0 18)))")
    if k < 15: out.append(f"(=> (bvuge {CSI} {c10(2)}) (= {ds(k)} (_ bv0 9)))")
    out.append(f"(=> (= {CSI} {c10(1)}) (= {acc(k)} (_ bv0 23)))")
    for c in range(2, 18):
        j = k - (c - 2)
        rhs = V23(j) if j >= 0 else "(_ bv0 23)"
        out.append(f"(=> (= {CSI} {c10(c)}) (= {acc(k)} {rhs}))")
    for g in ["(not (= {C} (_ bv16 10)))", "(bvult {C} (_ bv16 10))"]:
        gg = g.format(C=CTC)
        out.append(f"(=> {gg} (= {prod(k)} (_ bv0 18)))")
        if k < 15: out.append(f"(=> {gg} (= {ds(k)} (_ bv0 9)))")
open('cands.txt', 'w').write("\n".join(out) + "\n")
print(len(out))
extra = []
for j in range(16):
    extra.append(f"(=> (bvuge {CSI} {c10(2)}) (= ((_ extract 8 8) {tap(j)}) #b0))")
open('cands.txt', 'a').write("\n".join(extra) + "\n")
print(len(out) + len(extra))

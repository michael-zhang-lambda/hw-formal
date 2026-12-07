"""Candidate invariants for ILA_Piccolo_BGEU_problem (S(id) = BTOR2 state id)."""
import json
M=json.load(open('map.json'))
ILA={int(k):v for k,v in M['ILA'].items()}; ARR={int(k):v for k,v in M['ARR'].items()}
AUX={k:M['ila2aux'][str(k)] for k in range(1,32)}
def b(x,v=1): return f"(= S({x}) #b{v})"
def imp(a,c): return f"(=> {a} {c})"
def AND(*a): return "(and "+" ".join(a)+")"
START,STD,END,M1,M2,M3='8669','8572','8576','9113','8962','8860'
CM1,CM10,CM34,CM36='8958','8856','9124','9143'
F1,F2,F3='1256','1251','1163'
ST2,ST3='1246','4575'
RGADDR,A1,A34,A36='1296','8828','8816','8817'
PC,LDEN,STEN='8593','8589','8599'
def sel(r, tbl, zero=True):
    """ite chain over 5-bit r."""
    e="#x00000000" if zero else f"S({tbl[0]})"
    for k in range(1,32): e=f"(ite (= {r} (_ bv{k} 5)) S({tbl[k]}) {e})"
    return e
def XR(r): return sel(r, ILA)
def RF(r): return sel(r, ARR)
ins2=f"((_ extract 134 103) S({ST2}))"; ins3=f"((_ extract 71 40) S({ST3}))"
def rs1(i): return f"((_ extract 19 15) {i})"
def rs2(i): return f"((_ extract 24 20) {i})"
def isbgeu(i): return AND(f"(= ((_ extract 6 0) {i}) #b1100011)", f"(= ((_ extract 14 12) {i}) #b111)")
rdv3=f"(= ((_ extract 37 37) S({ST3})) #b1)"; rd3=f"((_ extract 36 32) S({ST3}))"; val3=f"((_ extract 31 0) S({ST3}))"
def F3fwd(r): return f"(ite (and {b(F3)} {rdv3} (= {rd3} {r}) (not (= {r} #b00000))) {val3} {RF(r)})"
def eqs(i, F): return AND(f"(= {XR(rs1(i))} {F(rs1(i))})", f"(= {XR(rs2(i))} {F(rs2(i))})")
C=[]
# structure of monitors
C+= [imp(b(M2),b(F2)), imp(b(M2),isbgeu(ins2)), imp(b(M3),b(F3)), imp(b(M3),isbgeu(ins3))]
# prophecy frozen
C+= [imp(b(STD), f"(= S({ILA[k]}) S({AUX[k]}))") for k in range(1,32)]
C+= [imp(b(STD), f"(= S({ILA[0]}) #x00000000)")]
# the core chain
C+= [imp(AND(b(M2),b(CM1,0)), imp(eqs(ins2,F3fwd), f"(= S({PC}) S({RGADDR}))"))]
C+= [imp(AND(b(M2),b(CM1)), imp(eqs(ins2,F3fwd), f"(= S({PC}) S({A1}))"))]
C+= [imp(AND(b(M3),b(CM10,0)), imp(eqs(ins3,RF), f"(= S({PC}) S({A1}))"))]
C+= [imp(b(CM10), f"(= S({PC}) S({A1}))")]
# load/store enables
C+= [imp(b(M1), f"(= S({LDEN}) (bvand S({A34}) (bvnot S({A36}))))"), imp(b(M1), f"(= S({STEN}) (bvand S({A34}) S({A36})))")]
C+= [imp(b(M1), f"(= S({LDEN}) #b0)"), imp(b(M1), f"(= S({STEN}) #b0)"), imp(b(M1), f"(= S({A34}) #b0)")]
for c in C: print(c)

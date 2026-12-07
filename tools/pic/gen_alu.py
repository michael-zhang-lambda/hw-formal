"""gen_alu.py DIR OP  (OP = add|sub): core candidates for the Piccolo ADD/SUB refinement check."""
import sys,json
d,OP=sys.argv[1],sys.argv[2]
M=json.load(open(d+'/map.json'))
ILA={int(k):v for k,v in M['ILA'].items()}; ARR={int(k):v for k,v in M['ARR'].items()}
REC={int(k):v for k,v in M['REC'].items()}; CM={int(k):v for k,v in M['CM'].items()}
M1,M2,M3,A1,CM1=M['M1'],M['M2'],M['M3'],M['A1'],M['CM1']
START,STD,END,D0,D1,NRST='8669','8572','8576','8566','8568','8579'
F2,F3,ST2,ST3,RGADDR,PC='1251','1163','1246','4575','1296','8593'
def M3q(): return AND(b(M3),b(D0,0))
def b(x,v=1): return f"(= S({x}) #b{v})"
def imp(a,c): return f"(=> {a} {c})"
def AND(*a): return "(and "+" ".join(a)+")"
def sel(r,tbl,zero):
    e="#x00000000" if zero else f"S({tbl[0]})"
    for k in range(1,32): e=f"(ite (= {r} (_ bv{k} 5)) S({tbl[k]}) {e})"
    return e
ins2=f"((_ extract 134 103) S({ST2}))"; ins3=f"((_ extract 71 40) S({ST3}))"
def rs1(i): return f"((_ extract 19 15) {i})"
def rs2(i): return f"((_ extract 24 20) {i})"
def rd(i): return f"((_ extract 11 7) {i})"
F7='#b0000000' if OP=='add' else '#b0100000'
BV='bvadd' if OP=='add' else 'bvsub'
def isop(i): return AND(f"(= ((_ extract 6 0) {i}) #b0110011)", f"(= ((_ extract 14 12) {i}) #b000)", f"(= ((_ extract 31 25) {i}) {F7})")
def RR(r): return sel(r, REC, True)   # recorded (prophecy) values; ILA.x0 = 0 at START
def RF(r): return sel(r, ARR, True)
rdv3=f"(= ((_ extract 37 37) S({ST3})) #b1)"; rd3=f"((_ extract 36 32) S({ST3}))"; val3=f"((_ extract 31 0) S({ST3}))"
def F3fwd(r): return f"(ite (and {b(F3)} {rdv3} (= {rd3} {r}) (not (= {r} #b00000))) {val3} {RF(r)})"
val2=f"((_ extract 63 32) S({ST2}))"; op2=f"((_ extract 102 101) S({ST2}))"; rd2f=f"((_ extract 100 96) S({ST2}))"
def spec(i): return f"({BV} {RR(rs1(i))} {RR(rs2(i))})"
def upd(k,i): return f"(ite (= {rd(i)} (_ bv{k} 5)) {spec(i)} S({REC[k]}))"
C=[]
C+=[imp(b(M2),b(F2)), imp(b(M2),isop(ins2)), imp(M3q(),b(F3)), imp(M3q(),isop(ins3)), imp(b(M3),isop(ins3))]
C+=[imp(b(STD),f"(= S({ILA[0]}) #x00000000)")]
for k in range(1,32):
    C+=[imp(b(M2),f"(= S({ILA[k]}) {upd(k,ins2)})"), imp(M3q(),f"(= S({ILA[k]}) {upd(k,ins3)})"), imp(b(M3),f"(= S({ILA[k]}) {upd(k,ins3)})")]
    C+=[imp(AND(M3q(),b(CM[k])),f"(= S({REC[k]}) S({ARR[k]}))"), imp(b(M2),b(CM[k],0))]
    C+=[imp(AND(b(D0),b(END,0),b(STD)),f"(= S({ILA[k]}) S({ARR[k]}))")]
    C+=[imp(AND(b(D0),b(D1,0),b(STD)),f"(= S({ILA[k]}) S({ARR[k]}))")]
# pipeline datapath
C+=[imp(b(M2),f"(= {op2} #b00)"), imp(b(M2),f"(= {val2} ({BV} {F3fwd(rs1(ins2))} {F3fwd(rs2(ins2))}))"), imp(b(M2),f"(= {rd2f} {rd(ins2)})")]
C+=[imp(M3q(),rdv3), imp(M3q(),f"(= {rd3} {rd(ins3)})"), imp(M3q(),f"(= {val3} ({BV} {RF(rs1(ins3))} {RF(rs2(ins3))}))")]
C+=[imp(AND(M3q(),f"(not (= {rd(ins3)} #b00000))"),f"(= {rd3} {rd(ins3)})")]
# pc
C+=[imp(AND(b(M2),b(CM1,0)),f"(= S({PC}) S({RGADDR}))"), imp(b(CM1),f"(= S({PC}) S({A1}))"), imp(b(M3),b(CM1)), imp(b(D0),b(CM1))]
for c in C: print(c)

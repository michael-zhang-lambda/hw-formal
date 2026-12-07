"""Control candidates for Ridecore: tag holders (RS entries, execution latches) vs the rename window."""
import bt
from gen_rc import S,b,imp,AND,OR,NOT,bit,bv
H=[]  # (busy-literal, tag-term, name)
for rs,n in (('branch',4),('alu1',8),('alu2',8),('ldst',4),('mul',2)):
    for e in range(n):
        H.append((f"(= ((_ extract {e} {e}) {S(f'RTL.reserv_{rs}.busyvec')}) #b1)", S(f'RTL.reserv_{rs}.ent{e}.rrftag'), f'{rs}{e}'))
LAT=[(b(S('RTL.kirin.busy')),S('RTL.buf_rrftag_branch'),'kirin'),(b(S('RTL.byakko.busy')),S('RTL.buf_rrftag_alu1'),'byakko'),
     (b(S('RTL.suzaku.busy')),S('RTL.buf_rrftag_alu2'),'suzaku'),(b(S('RTL.genbu.busy')),S('RTL.buf_rrftag_mul'),'genbu'),
     (b(S('RTL.seiryu.busy')),S('RTL.buf_rrftag_ldst'),'seiryu'),(b(S('RTL.seiryu.insnvalid_latch')),S('RTL.seiryu.rrftag_latch'),'seiryu.latch')]
cm=S('RTL.rob.comptr'); rp=S('RTL.rrf_fl.rrfptr'); fn=S('RTL.rrf_fl.freenum')
def inwin(t): return OR(f"(bvult (bvsub {t} {cm}) (bvsub {rp} {cm}))", f"(= {fn} {bv(0,7)})")
def inwin_s(t): return f"(bvult (bvsub {t} {cm}) (bvsub {rp} {cm}))"
C=[]
FIN=S('RTL.rob.finish'); VAL=S('RTL.rregfile.valid')
for (h,t,n) in H+LAT:
    C+=[imp(h,inwin(t)), imp(h,inwin_s(t)), imp(h,NOT(bit(FIN,t))), imp(h,NOT(bit(VAL,t)))]
ALL=H+LAT
for i in range(len(ALL)):
    for j in range(i+1,len(ALL)):
        C.append(imp(AND(ALL[i][0],ALL[j][0]),NOT(f"(= {ALL[i][1]} {ALL[j][1]})")))
C+=[f"(= ((_ zero_extend 1) (bvsub {rp} {cm})) (bvsub #b1000000 {fn}))",
    OR(f"(= ((_ zero_extend 1) (bvsub {rp} {cm})) (bvsub #b1000000 {fn}))",AND(f"(= {rp} {cm})",f"(= {fn} {bv(0,7)})")),
    f"(bvule {fn} {bv(64,7)})",
    f"(= (bvand {FIN} (bvnot {VAL})) #x0000000000000000)", f"(= (bvand {VAL} (bvnot {FIN})) #x0000000000000000)"]
for c in C: print(c)

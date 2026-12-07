"""Core candidates for ILA_Ridecore_JAL_problem. S(id) = state, B(id) = BTOR2 node (state-only cone)."""
import re,subprocess,bt
NM={t[3]:t[0] for t in bt.L if t[1]=='state' and len(t)>3}
def S(n): return f"S({NM[n] if not n.isdigit() else n})"
def b(x,v=1): return f"(= {x} #b{v})"
def imp(a,c): return f"(=> {a} {c})"
def AND(*a): return "(and "+" ".join(a)+")"
def OR(*a): return "(or "+" ".join(a)+")"
def NOT(a): return f"(not {a})"
def ite(c,a,x): return f"(ite {c} {a} {x})"
def ext(h,l,x): return f"((_ extract {h} {l}) {x})"
def bv(v,w): return f"(_ bv{v} {w})"
START,STD,IF,ID,DISP,TAG,COM,END,NRST,SLOT='2808','2727','3606','3617','3639','3641','2724','2731','2734','3532'
def F(x): return f"S({x})"
T=F(TAG)
def sel64(idx,name):   # name with {k}
    e=S(name.format(k=0))
    for k in range(1,64): e=ite(f"(= {idx} {bv(k,6)})",S(name.format(k=k)),e)
    return e
def bit(vec,idx,w=64): return f"(= ((_ extract 0 0) (bvlshr {vec} ((_ zero_extend {w-6}) {idx}))) #b1)"
def immJ(i): return f"((_ sign_extend 11) (concat {ext(31,31,i)} {ext(19,12,i)} {ext(20,20,i)} {ext(30,21,i)} #b0))"
def isJAL(i): return f"(= {ext(6,0,i)} #b1101111)"
def rd(i): return ext(11,7,i)
# recorders
REC={}; ILA={k:NM[f'ILA.x{k}'] for k in range(32)}
for t_ in bt.L:
    if t_[1]=='output' and len(t_)>3 and re.fullmatch(r'post_value_holder__p\d+__',t_[3]):
        s=subprocess.run(['python3','fold.py','14',t_[2]],capture_output=True,text=True).stdout
        m=re.search(r'\| \(s(\d+) == RTL\.aregfile\.regfile\.mem\[(\d+)\]@\d+\)\)$',s.strip())
        if m: REC[int(m.group(2))]=m.group(1)
P=ite(b(F('2963')),F('2962'),F('2961'))
def ovl1(k): return ite(AND(b(F('2985')),b(F('2986')),f"(= {F('2988')} {bv(k,5)})"),F('2984'),F(REC[k]))
def base(k): return ite(b(F('2963')),ovl1(k),F(REC[k]))
def expct(k): return ite(b(F('2963')),ite(AND(b(F('2971')),b(F('2997')),f"(= {F('2999')} {bv(k,5)})"),F('2996'),ovl1(k)),ovl1(k))
ILAPC=F(NM['ILA.pc'])
def spec_regs(i,pc):   # ILA state after the JAL with instruction i fetched at pc (= P)
    out=[f"(= {F(ILA[k])} {ite(f'(= {rd(i)} {bv(k,5)})',f'(bvadd {pc} #x00000004)',base(k))})" for k in range(1,32)]
    return out+[f"(= {ILAPC} (bvadd {pc} {immJ(i)}))", f"(= {F(ILA[0])} #x00000000)"]
C=[]
def stage(cond,i,extra=()):
    C.extend(imp(cond,x) for x in [isJAL(i)]+spec_regs(i,P)+list(extra))
# IF / ID: slot select
iif=ite(b(F(SLOT)),S('RTL.inst2_if'),S('RTL.inst1_if')); pcif=ite(b(F(SLOT)),f"(bvadd {S('RTL.pc_if')} #x00000004)",S('RTL.pc_if'))
iid=ite(b(F(SLOT)),S('RTL.inst2_id'),S('RTL.inst1_id')); pcid=ite(b(F(SLOT)),f"(bvadd {S('RTL.pc_id')} #x00000004)",S('RTL.pc_id'))
vif=ite(b(F(SLOT)),S('RTL.inv2_if'),S('RTL.inv1_if')); vid=ite(b(F(SLOT)),S('RTL.inv2_id'),S('RTL.inv1_id'))
rsid=ite(b(F(SLOT)),S('RTL.rs_ent_2_id'),S('RTL.rs_ent_1_id')); brid=ite(b(F(SLOT)),S('RTL.isbranch2_id'),S('RTL.isbranch1_id'))
stage(b(F(IF)),iif,[f"(= {vif} #b0)"])
stage(b(F(ID)),iid,[f"(= {vid} #b0)",f"(= {rsid} #b010)",f"(= {brid} #b1)"])
C+= [imp(b(F(IF)),f"(= {pcif} {P})")+" ;prophecy-free?"] if False else []
# dispatched: ROB entry T
ib=sel64(T,'RTL.rob.instructions_buf[{k}]'); ipc=sel64(T,'RTL.rob.inst_pc[{k}]')
D=AND(b(F(DISP)),b(F(COM),0))
stage(b(F(DISP)),ib,[f"(= {sel64(T,'RTL.rob.dst[{k}]')} {rd(ib)})", bit(S('RTL.rob.dstvalid'),T)])
fin=bit(S('RTL.rob.finish'),T)
C+= [imp(AND(b(F(DISP)),fin),f"(= {sel64(T,'RTL.rregfile.datarr[{k}]')} (bvadd {ipc} #x00000004))"),
     imp(AND(b(F(DISP)),fin),f"(= {sel64(T,'RTL.rob.jmpaddr[{k}]')} (bvadd {ipc} {immJ(ib)}))"),
     imp(AND(b(F(DISP)),fin),bit(S('RTL.rregfile.valid'),T))]
# branch RS entries and kirin latch holding tag T
for e in range(4):
    E=f'RTL.reserv_branch.ent{e}.'
    busy=f"(= ((_ extract {e} {e}) {S('RTL.reserv_branch.busyvec')}) #b1)"
    h=AND(b(F(DISP)),busy,f"(= {S(E+'rrftag')} {T})")
    C+=[imp(h,f"(= {S(E+'pc')} {ipc})"), imp(h,f"(= {S(E+'opcode')} #b1101111)"), imp(h,NOT(fin)),
        imp(h,f"(= (bvadd {S(E+'pc')} {S(E+'imm')}) (bvadd {ipc} {immJ(ib)}))"), imp(h,f"(= {S(E+'imm')} {immJ(ib)})"),
        imp(h,f"(= {S(E+'praddr')} (bvadd {ipc} {immJ(ib)}))")]
hk=AND(b(F(DISP)),b(S('RTL.kirin.busy')),f"(= {S('RTL.buf_rrftag_branch')} {T})")
C+=[imp(hk,f"(= {S('RTL.buf_pc_branch')} {ipc})"), imp(hk,f"(= {S('RTL.buf_opcode_branch')} #b1101111)"), imp(hk,NOT(fin)),
    imp(hk,f"(= {S('RTL.buf_imm_branch')} {immJ(ib)})"), imp(hk,f"(= {S('RTL.buf_praddr_branch')} (bvadd {ipc} {immJ(ib)}))")]
anyrs=OR(*[AND(f"(= ((_ extract {e} {e}) {S('RTL.reserv_branch.busyvec')}) #b1)",f"(= {S(f'RTL.reserv_branch.ent{e}.rrftag')} {T})") for e in range(4)])
C+=[imp(AND(b(F(DISP)),NOT(fin)),OR(anyrs,AND(b(S('RTL.kirin.busy')),f"(= {S('RTL.buf_rrftag_branch')} {T})")))]
# nobody else holds tag T
for rs,n in (('alu1',8),('alu2',8),('ldst',4),('mul',2)):
    for e in range(n):
        C+=[imp(AND(b(F(DISP)),f"(= ((_ extract {e} {e}) {S(f'RTL.reserv_{rs}.busyvec')}) #b1)"),NOT(f"(= {S(f'RTL.reserv_{rs}.ent{e}.rrftag')} {T})"))]
for u,tg in (('byakko','RTL.buf_rrftag_alu1'),('suzaku','RTL.buf_rrftag_alu2'),('genbu','RTL.buf_rrftag_mul'),('seiryu','RTL.buf_rrftag_ldst'),('seiryu','RTL.seiryu.rrftag_latch')):
    C+=[imp(AND(b(F(DISP)),b(S(f'RTL.{u}.busy'))),NOT(f"(= {S(tg)} {T})"))]
# tag window: T allocated (between comptr and rrfptr)
cm=S('RTL.rob.comptr'); rp=S('RTL.rrf_fl.rrfptr'); fn=S('RTL.rrf_fl.freenum')
C+=[imp(b(F(DISP)),f"(bvult (bvsub {T} {cm}) (bvsub {rp} {cm}))"), imp(b(F(DISP)),OR(f"(bvult (bvsub {T} {cm}) (bvsub {rp} {cm}))",f"(= {fn} {bv(0,7)})")),
    f"(= ((_ zero_extend 1) (bvsub {rp} {cm})) (bvsub #b1000000 {fn}))" ,
    OR(f"(= ((_ zero_extend 1) (bvsub {rp} {cm})) (bvsub #b1000000 {fn}))",f"(= {fn} {bv(0,7)})")]
# committed: compare frozen values
CMT=AND(b(F(COM)),b(F(END),0))
C+=[imp(CMT,f"(= {F(ILA[k])} {expct(k)})") for k in range(1,32)]
C+=[imp(CMT,f"(= {F(ILA[0])} #x00000000)")]
# wrapper flags
FL=[START,STD,IF,ID,DISP,COM,END,'3704','3708','2963','3532','3534']
for i in range(len(FL)):
    for j in range(i+1,len(FL)):
        for v1 in (0,1):
            for v2 in (0,1): C.append(OR(b(F(FL[i]),v1),b(F(FL[j]),v2)))
C+=[b(F(NRST)), b(F(START),0)+" ", ]
if __name__=="__main__":
  for c in C: print(c.split(' ;')[0].strip())

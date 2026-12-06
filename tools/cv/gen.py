"""Candidates for cv32e40x p530 (a_max_seq_len_pop). Terms over V(id) = visible register value."""
import bt
def bv(v,w): return f"(_ bv{v} {w})"
def V(j): return f"V({j})"
def S(j): return f"S({j})"
def ex(t,h,l): return f"((_ extract {h} {l}) {t})"
def eq(a,b): return f"(= {a} {b})"
def AND(*a): return "(and "+" ".join(a)+" true)" if a else "true"
def OR(*a): return "(or "+" ".join(a)+" false)" if a else "false"
def NOT(a): return f"(not {a})"
def IMP(a,b): return f"(=> {a} {b})"
def ite(c,a,b): return f"(ite {c} {a} {b})"
def ult(a,b): return f"(bvult {a} {b})"
def ule(a,b): return f"(bvule {a} {b})"
def add(a,b): return f"(bvadd {a} {b})"
def sub(a,b): return f"(bvsub {a} {b})"
def zx(a,n): return f"((_ zero_extend {n}) {a})"
def b1(t): return eq(t,"#b1")
# registers
SQ,C,VQ,R,WP,RQ,AQ='108866','401536','107504','107492','493956','107480','15957'
NF,OC,IC,POPQ,AL,CO='108097','16415','16433','16440','493787','493906'
PCLIC,PMRET,PTBL,PFA,MPU,REG,TB,CTRL,FE='107535','107541','107548','16423','16514','16532','859869','13732','16094'
sq=V(SQ); c=V(C); vq=V(VQ); r=V(R); wp=V(WP); rq=V(RQ); aq=V(AQ)
nf=V(NF); oc=V(OC); ic=V(IC); popq=V(POPQ); al=V(AL); co=V(CO); tb=V(TB); reg=V(REG); mpu=V(MPU); ctrl=V(CTRL)
ptr=OR(b1(V(PCLIC)),b1(V(PMRET)),b1(V(PTBL)))
def vbit(k): return ex(vq,k,k)
vr=ite(eq(r,bv(0,2)),vbit(0),ite(eq(r,bv(1,2)),vbit(1),ite(eq(r,bv(2,2)),vbit(2),"#b0")))
def entry(k): return ex(rq,35*k+34,35*k)
rw=ite(eq(r,bv(0,2)),entry(0),ite(eq(r,bv(1,2)),entry(1),entry(2)))   # 35 bits
rd=ex(rw,34,3)
i16=ite(eq(ex(aq,1,1),"#b1"),ex(rd,31,16),ex(rd,15,0))
rl=ex(i16,7,4)
def regs(x): # 4-bit registers_saved
    return ite(ule(x,bv(4,4)),bv(0,4),ite(eq(x,bv(15,4)),bv(12,4),sub(x,bv(4,4))))
rg=regs(rl)
c2=AND(eq(ex(i16,1,0),"#b10"),eq(ex(i16,15,13),"#b101"))
legal=ult(bv(3,4),rl)
f3=ex(i16,12,10); f2=ex(i16,9,8)
isPUSH=AND(c2,eq(f3,"#b110"),eq(f2,"#b00"),legal)
isPOP=AND(c2,eq(f3,"#b110"),eq(f2,"#b10"),legal)
isPRZ=AND(c2,eq(f3,"#b111"),eq(f2,"#b00"),legal)
isPR=AND(c2,eq(f3,"#b111"),eq(f2,"#b10"),legal)
isMV=AND(c2,eq(f3,"#b011"),OR(eq(ex(i16,6,5),"#b11"),eq(ex(i16,6,5),"#b01")))
isLD=OR(isPOP,isPRZ,isPR); isPP=OR(isPUSH,isLD)
def st(k): return eq(sq,bv(k,4))
mid=NOT(st(0))
popcnt=add(add(zx(vbit(0),1),zx(vbit(1),1)),zx(vbit(2),1))  # 2 bits
inc3=lambda x: ite(eq(x,bv(2,2)),bv(0,2),add(x,bv(1,2)))
cands=[]
def A(x,name=None): cands.append(x)
# --- sequencer core
A(IMP(st(0),eq(c,bv(0,4))))
A(ule(sq,bv(7,4)))
A(IMP(mid,b1(vr)))
A(IMP(mid,ule(r,bv(2,2))))
A(IMP(mid,NOT(ptr)))
A(IMP(st(1),AND(isPUSH,ule(bv(1,4),c),ult(c,rg))))
A(IMP(st(2),AND(isLD,ule(bv(1,4),c),ult(c,rg))))
A(IMP(st(3),AND(isMV,eq(c,bv(1,4)))))
A(IMP(st(4),AND(isPP,eq(c,rg))))
A(IMP(st(5),AND(isPP,eq(c,add(rg,bv(1,4))))))
A(IMP(st(6),AND(isPRZ,eq(c,add(rg,bv(2,4))))))
A(IMP(st(7),OR(AND(isPR,eq(c,add(rg,bv(2,4)))),AND(isPRZ,eq(c,add(rg,bv(3,4)))))))
# --- buffer / bus bookkeeping
A(eq(mpu,bv(0,3)))
A(ule(r,bv(2,2))); A(ule(wp,bv(2,2)))
A(eq(zx(oc,2),add(tb,zx(reg,3))))
A(ule(oc,bv(2,2)))
A(ule(nf,oc))
A(ule(add(zx(popcnt,1),zx(sub(oc,nf),1)),bv(3,3)))
# FIFO shape: valid bits = contiguous range from r of length popcnt, wp = r+popcnt mod 3
for rr in range(3):
    for n in range(4):
        bits=0
        for k in range(n): bits|=1<<((rr+k)%3)
        w=(rr+n)%3
        A(IMP(AND(eq(r,bv(rr,2)),eq(popcnt,bv(n,2)) if n<3 else eq(vq,bv(7,3))),AND(eq(vq,bv(bits,3)),eq(wp,bv(w,2)))))
pfa=b1(V(PFA))
A(IMP(NOT(pfa),ule(zx(popq,2),ic)))
A(IMP(NOT(pfa),ule(zx(popcnt,1),add(sub(ic,zx(popq,2)),bv(1,3)))))
A(IMP(NOT(pfa),ule(sub(ic,zx(popq,2)),bv(4,3))))
A(IMP(NOT(pfa),ule(ic,bv(4,3))))
A(IMP(pfa,ule(add(zx(popcnt,1),zx(sub(oc,nf),1)),bv(1,3))))
# --- round 2: testbench counter bound, sleep/clock gating
BUSYQ,FEQ='107359','16094'
A(ule(tb,bv(2,4)))
A(IMP(eq(V(BUSYQ),"#b0"),AND(eq(oc,bv(0,2)),eq(reg,"#b0"))))
A(IMP(eq(V(FEQ),"#b0"),AND(eq(oc,bv(0,2)),eq(reg,"#b0"),eq(tb,bv(0,4)))))
A(ule(zx(reg,1),oc))
A(IMP(AND(eq(V(BUSYQ),"#b0"),eq(V(FEQ),"#b1")),eq(ctrl,bv(2,2))))
A(IMP(eq(V(FEQ),"#b0"),eq(ctrl,bv(0,2))))
A(IMP(eq(ctrl,bv(0,2)),AND(eq(ic,bv(0,3)),eq(vq,bv(0,3)),eq(oc,bv(0,2)),eq(reg,"#b0"),eq(V(PFA),"#b0"),eq(nf,bv(0,2)),eq(popq,"#b0"),eq(tb,bv(0,4)),eq(sq,bv(0,4)),eq(c,bv(0,4)))))

PFST='16119'
bw=b1(V(PFST))
A(IMP(bw,AND(eq(vq,bv(0,3)),eq(ic,bv(0,3)),eq(nf,oc),eq(popq,"#b0"))))
# --- round 3: exact parse of the buffer contents
A(IMP(NOT(eq(nf,bv(0,2))),AND(eq(vq,bv(0,3)),eq(ic,bv(0,3)),eq(popq,"#b0"))))
def wordk(k):  # k-th word from rptr (rdata 32 bits)
    e=[ex(entry(i),34,3) for i in range(3)]
    return ite(eq(r,bv(0,2)),e[k%3],ite(eq(r,bv(1,2)),e[(k+1)%3],e[(k+2)%3]))
HW=[]
for k in range(3):
    w=wordk(k); HW+= [ex(w,15,0), ex(w,31,16)]
def compr(h): return NOT(eq(ex(h,1,0),"#b11"))
def parse(pos,nh,cnt):
    """list of (cond, count, tail) ; tail in {'end','half'}"""
    if pos>=nh: return [("true",cnt,'end')]
    h=HW[pos]; out=[]
    for c,n,t in parse(pos+1,nh,cnt+1): out.append((AND(compr(h),c),n,t))
    if pos+1<nh:
        for c,n,t in parse(pos+2,nh,cnt+1): out.append((AND(NOT(compr(h)),c),n,t))
    else: out.append((NOT(compr(h)),cnt,'half'))
    return out
cstar=sub(ic,zx(popq,2))
p1=eq(ex(aq,1,1),"#b1")
nopfa=AND(NOT(pfa),NOT(eq(ctrl,bv(0,2))))
for W_ in range(4):
    wcond=eq(popcnt,bv(W_,2))
    for p in (0,1):
        pc=p1 if p else NOT(p1)
        if W_==0:
            tail=AND(eq(al,"#b0"),eq(co,"#b1")) if p else eq(al,"#b1")
            A(IMP(AND(nopfa,wcond,pc),AND(eq(cstar,bv(0,3)),tail)))
            continue
        for cnd,n,t in parse(p,2*W_,0):
            tail=eq(al,"#b1") if t=='end' else AND(eq(al,"#b0"),eq(co,"#b0"))
            A(IMP(AND(nopfa,wcond,pc,cnd),AND(eq(cstar,bv(n,3)),tail)))
A(IMP(ptr,OR(pfa,bw)))
A(IMP(nopfa,ule(add(zx(cstar,1),zx(add(zx(sub(oc,nf),1),zx(sub(oc,nf),1)),1)),bv(4,4))))
A(IMP(bw,NOT(pfa)))
A(IMP(AND(ptr,bw),b1(V('494048'))))
A(eq(V('3229'),"#b0"))
open('cands.txt','w').write("\n".join(cands)+"\n")
print(len(cands))

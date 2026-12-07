"""Speculation-order candidates: younger holders are killed by an older branch's mispredict, older ones are not."""
from gen_rc import S,b,imp,AND,OR,NOT,bv
cm=S('RTL.rob.comptr')
def KV(st): return "(concat "+" ".join(f"(ite (= (bvand {S(f'RTL.mpft.value{i}')} {st}) #b00000) #b0 #b1)" for i in (4,3,2,1,0))+")"
def kill(sh,sg): return f"(not (= (bvand {sh} {KV(sg)}) #b00000))"
def bitv(v,e): return f"(= ((_ extract {e} {e}) {S(v)}) #b1)"
H=[]
for rs,n in (('branch',4),('alu1',8),('alu2',8),('ldst',4),('mul',2)):
    for e in range(n): H.append((bitv(f'RTL.reserv_{rs}.busyvec',e),S(f'RTL.reserv_{rs}.ent{e}.rrftag'),S(f'RTL.reserv_{rs}.ent{e}.spectag'),f'{rs}{e}'))
for busy,tg,st,n in (('RTL.kirin.busy','RTL.buf_rrftag_branch','RTL.buf_spectag_branch','kirin'),('RTL.byakko.busy','RTL.buf_rrftag_alu1','RTL.buf_spectag_alu1','byakko'),
                     ('RTL.suzaku.busy','RTL.buf_rrftag_alu2','RTL.buf_spectag_alu2','suzaku'),('RTL.genbu.busy','RTL.buf_rrftag_mul','RTL.buf_spectag_mul','genbu'),
                     ('RTL.seiryu.busy','RTL.buf_rrftag_ldst','RTL.buf_spectag_ldst','seiryu'),('RTL.seiryu.insnvalid_latch','RTL.seiryu.rrftag_latch','RTL.seiryu.spectag_latch','seiryuL')):
    H.append((b(S(busy)),S(tg),S(st),n))
G=[h for h in H if h[3].startswith('branch') or h[3]=='kirin']
C=[]
ONEHOT=lambda st: OR(*[f"(= {st} #b{1<<i:05b})" for i in range(5)]+[f"(= {st} #b00000)"])
for (bh,th,sh,nh) in H:
    C.append(imp(bh,ONEHOT(sh)))
    C.append(imp(bh,f"(not (= (bvand {sh} {S('RTL.mpft.mpft_valid')}) #b00000))"))
    for (bg,tg,sg,ng) in G:
        if nh==ng: continue
        C.append(imp(AND(bh,bg,f"(bvult (bvsub {tg} {cm}) (bvsub {th} {cm}))"),kill(sh,sg)))
        C.append(imp(AND(bh,bg,f"(bvult (bvsub {th} {cm}) (bvsub {tg} {cm}))"),NOT(kill(sh,sg))))
        C.append(imp(AND(bh,bg),NOT(f"(= {th} {tg})")))
for k in (1,2):
    v=NOT(b(S(f'RTL.inv{k}_id'))); st=S(f'RTL.sptag{k}_id')
    C.append(imp(v,ONEHOT(st)))
    for (bg,tg,sg,ng) in G: C.append(imp(AND(v,bg),kill(st,sg)))
for (bg,tg,sg,ng) in G: C.append(imp(bg,kill(sg,sg)))
C.append(ONEHOT(S("RTL.taggen.tagreg")))
if __name__=="__main__":
  for c in C: print(c)

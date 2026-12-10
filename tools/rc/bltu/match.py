import re
ARRS={'RTL.aregfile.regfile.mem','RTL.rregfile.datarr','RTL.rob.dst','RTL.rob.inst_pc','RTL.sb.addr','RTL.sb.data','RTL.rob.jmpaddr','RTL.rob.instructions_buf','RTL.rob.bhr','RTL.sb.spectag'}
def load(f):
    L=[l.split(';')[0].split() for l in open(f) if l.strip() and not l.startswith(';')]
    N={t[0]:t for t in L}
    st=[t[0] for t in L if t[1]=='state']
    al={j:set() for j in st}
    for t in L:
        if t[1]=='state' and len(t)>3: al[t[0]].add(t[3])
        if t[1]=='output' and t[2] in al: al[t[2]].add(t[3])
    return L,N,st,al
def match():
    LA,NA,SA,AA=load('arr.btor2'); LB,NB,SB,AB=load('bv.btor2')
    idx={}
    for j in SB:
        for n in AB[j]: idx.setdefault(n,set()).add(j)
    M={}; un=[]
    for j in SA:
        c=set()
        for n in AA[j]: c|=idx.get(n,set())
        if len(c)==1: M[j]=c.pop()
        else: un.append((j,AA[j],len(c)))
    return M,un,SA,SB,AA,AB,NA,NB
if __name__=='__main__':
    M,un,SA,SB,AA,AB,NA,NB=match()
    print(len(M),len(un)); print(un[:30])
    inv={}
    for a,b in M.items(): inv.setdefault(b,[]).append(a)
    print('dups',[x for x in inv.items() if len(x[1])>1][:10])

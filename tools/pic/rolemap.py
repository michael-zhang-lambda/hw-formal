"""rolemap.py SRC_DIR DST_DIR -> prints json {src_state_id: dst_state_id} for every state of SRC.
Named states map by name; unnamed wrapper states by role (recorder/condmet/holder by the
post_value_holder property name, monitors by trigger, others by identical id if the line is identical)."""
import sys,re,json,subprocess,os
def load(d):
    L=[l.split(';')[0].split() for l in open(d+'/m.btor2') if l.strip() and not l.startswith(';')]
    N={t[0]:t for t in L}
    return L,N
def roles(d):
    L,N=load(d)
    R={}
    for t in L:
        if t[1]=='state' and len(t)>3: R['name:'+t[3]]=t[0]
    outs={t[3]:t[2] for t in L if t[1]=='output' and len(t)>3}
    def fold(i,depth=12):
        r=subprocess.run(['python3',os.path.join(os.path.dirname(os.path.abspath(__file__)),'fold.py'),str(depth),i],capture_output=True,text=True,cwd=d).stdout
        return r.split(':',1)[1].strip()
    mons=set()
    for o,i in outs.items():
        m=re.fullmatch(r'post_value_holder__p(\d+)__',o)
        if m:
            s=fold(i)
            g=re.match(r'\(!\(\(\(s8669 \| s8572\) & !s(\d+)\) & (.*)\) \| \(s(\d+) == ',s)
            assert g,(o,s[:200])
            R['cm:'+o]=g.group(1); R['rec:'+o]=g.group(3)
            trig=g.group(2)
            mm=re.fullmatch(r's(\d+)',trig)
            if mm: mons.add(mm.group(1))
            else:
                mm=re.search(r'& !s(\d+)\) & s8669',trig); R['mon1']=mm.group(1)
        m=re.fullmatch(r'post_value_holder_overly_constrained__p(\d+)__',o)
        if m:
            s=fold(i); g=re.search(r'== s(\d+)\)\)$',s); assert g,(o,s[-200:]); R['vh:'+o]=g.group(1)
    return R,mons
if __name__=='__main__':
    A,ma=roles(sys.argv[1]); B,mb=roles(sys.argv[2])
    print('mons',ma,mb,file=sys.stderr)
    M={}
    for k,v in A.items():
        if k in B: M[v]=B[k]
    LA,NA=load(sys.argv[1]); LB,NB=load(sys.argv[2])
    for t in LA:
        if t[1]=='state' and t[0] not in M:
            u=NB.get(t[0])
            if u and u[1]=='state' and len(u)==len(t) and u[2]==t[2]: M[t[0]]=t[0]; print('same-id',t[0],file=sys.stderr)
            else: print('UNMAPPED',t,file=sys.stderr)
    json.dump(M,sys.stdout)

"""Core-closure minimization: S := core(safety); repeat: for new c in S, S |= core(all & cons -> c').
Every element of the result follows inductively from the result. usage: pmin.py INV -> INV.min"""
import sys,re,subprocess,tempfile,os,pm
inv=[l.strip() for l in open(sys.argv[1]) if l.strip()]
def core(goal):
    q="(set-option :produce-unsat-cores true)\n"+pm.header()+"\n"
    q+="".join(f"(assert (! {pm.inst(c,'pre')} :named a{j}))\n" for j,c in enumerate(inv))
    q+="(assert cons_pre)\n"+f"(assert {goal})\n(check-sat)\n(get-unsat-core)\n"
    fd,fn=tempfile.mkstemp(suffix='.smt2',dir='.'); os.write(fd,q.encode()); os.close(fd)
    r=subprocess.run(["bitwuzla","-m",fn],capture_output=True,text=True); os.unlink(fn)
    assert r.stdout.startswith('unsat'), r.stdout[:300]+r.stderr[:300]
    return {int(x) for x in re.findall(r'\ba(\d+)\b', r.stdout.split('\n',1)[1])}
S=core("bad_pre"); work=list(S); print('safety core',len(S),flush=True)
while work:
    j=work.pop()
    for k in core(f"(not {pm.inst(inv[j],'post')})"):
        if k not in S: S.add(k); work.append(k)
    print(len(S),'pending',len(work),flush=True)
out=[inv[j] for j in sorted(S)]
open(sys.argv[1]+'.min','w').write("\n".join(out)+"\n"); print('kept',len(out))

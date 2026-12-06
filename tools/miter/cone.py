import sys
sys.setrecursionlimit(100000)
L=[l.split(';')[0].split() for l in open('m.btor2') if l.strip() and not l.startswith(';')]
nodes={t[0]:t for t in L}
nxt={t[3]:t[4] for t in L if t[1]=='next'}
name={t[0]:(t[3] if len(t)>3 else 'in'+t[0]) for t in L if t[1] in('state','input')}
byname={v:k for k,v in name.items()}
def supp(i,seen,out):
    j=i.lstrip('-')
    if j in seen: return
    seen.add(j); t=nodes[j]
    if t[1] in('state','input'): out.add(name[j]); return
    if t[1] in ('slice',): supp(t[3],seen,out); return
    if t[1] in ('uext','sext'): supp(t[3],seen,out); return
    if t[1] in('const','constd','consth','zero','one','ones','sort'): return
    for x in t[3:]: supp(x,seen,out)
for a in sys.argv[1:]:
    out=set(); supp(nxt[byname[a]] if a in byname else a,set(),out); print(a,len(out),sorted(out))

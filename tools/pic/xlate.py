"""xlate.py BMAP DSTMAP INV CORE_TO_DROP > out : translate S(id) via role map."""
import sys,re,json
bm=json.load(open(sys.argv[1])); dm=json.load(open(sys.argv[2]))
bm['8860']=dm['M3']; bm['8962']=dm['M2']
drop=set(l.strip() for l in open(sys.argv[4]))
miss=set()
for l in open(sys.argv[3]):
    l=l.strip()
    if not l or l in drop: continue
    def f(g):
        j=g.group(1)
        if j not in bm: miss.add(j); return g.group(0)
        return f"S({bm[j]})"
    print(re.sub(r'S\((\d+)\)',f,l))
print('missing',miss,file=sys.stderr)

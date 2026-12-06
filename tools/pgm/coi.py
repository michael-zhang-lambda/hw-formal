import sys,re
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..'))
from lean2smt import Model
m=Model(sys.argv[1]); names=[n for n,_ in m.states]
decl={fn:body for _,(fn,w,body) in m.decls}
toks=lambda s:set(re.findall(r'[A-Za-z_][\w.$«»\\:]*',s))
memo={}
def deps(expr):
    out=set();stack=[expr];seen=set()
    while stack:
        e=stack.pop()
        for t in toks(e):
            if t in decl and t not in seen: seen.add(t);stack.append(decl[t])
            elif re.fullmatch(r's_\d+',t): out.add(t)
    return out
print(m.bad[:300]); print(list(m.next.items())[0][1][:200])
nxt=[m.next[n] for n in names]
cone={int(x[2:]) for x in deps(m.bad)}; fr=list(cone)
while fr:
    k=fr.pop()
    for x in deps(nxt[k]):
        j=int(x[2:])
        if j not in cone: cone.add(j); fr.append(j)
print(len(cone)); print(sorted(names[k].strip('«»') for k in cone))

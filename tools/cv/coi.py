from bt import *
c=cone(['3237'],True)
st=sorted(c,key=int)
print(len(st), 'inputs:',len([j for j in st if j not in NXT]))
for j in st:
    if j not in NXT: continue
    sup=sorted(cone([NXT[j]]),key=int)
    ini=INIT.get(j); ini=pp(ini,1) if ini else '-'
    print(j,'w=%d'%W(j),'init='+ini,'deps:',' '.join(('' if x in NXT else 'IN')+x for x in sup)[:300])

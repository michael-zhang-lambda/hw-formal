import sys
L=[l.split() for l in open('m.btor2') if l.strip() and not l.startswith(';')]
nodes={t[0]:t for t in L}
nxt={t[3]:t[4] for t in L if t[1]=='next'}
name={t[0]:(t[3] if len(t)>3 else 'in'+t[0]) for t in L if t[1] in('state','input')}
def w(t): s=nodes[t[2]]; return s[3]
def pp(i,d):
    neg=i.startswith('-'); j=i.lstrip('-'); t=nodes[j]; op=t[1]
    if op in('state','input'): r=name[j].replace('instance_','')
    elif op in('const',): r='0b'+t[3] if len(t[3])<=8 else hex(int(t[3],2))
    elif op in ('constd','consth'): r=t[3]
    elif op in('zero','one','ones'): r=op
    elif d==0: r='#'+j
    elif op=='slice': r=f'{pp(t[3],d-1)}[{t[4]}:{t[5]}]'
    elif op in('uext','sext'): r=f'{op}{t[4]}({pp(t[3],d-1)})'
    else: r=op+'('+', '.join(pp(x,d-1) for x in t[3:])+')'
    return ('~' if neg else '')+r
args=sys.argv[1:]
d=int(args[0])
for a in args[1:]:
    if a in [name[k] for k in name]:
        k=[k for k in name if name[k]==a][0]; print(a,':=',pp(nxt[k],d))
    else: print('#'+a,':=',pp(a,d))

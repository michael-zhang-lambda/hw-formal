import pickle, sys
from dsl import *
cs = pickle.load(open(''+__import__('os').environ.get('PK','cands.pruned.pkl')+'', 'rb'))
def pe(e):
    t = e[0]
    if t == 'v': return e[1].replace('v_', '').replace('a_', '@')
    if t == 'c': return str(e[1])
    return f"{pe(e[1])}+{pe(e[2])}"
def pp(p):
    t = p[0]
    if t == 'true': return 'T'
    if t == 'le': return f"{pe(p[1])}<={pe(p[2])}"
    if t == 'eq': return f"{pe(p[1])}={pe(p[2])}"
    if t == 'and': return "(" + " & ".join(pp(x) for x in p[1:]) + ")"
    if t == 'or': return "(" + " | ".join(pp(x) for x in p[1:]) + ")"
    if t == 'not': return "!" + pp(p[1])
    if t == 'imp': return f"[{pp(p[1])} -> {pp(p[2])}]"
for a in sys.argv[1:]:
    print(a, pp(cs[int(a)][2]))

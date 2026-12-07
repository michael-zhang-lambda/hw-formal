"""Evaluate SMT-LIB candidate formulas (S(id) atoms) on concrete states (dict id->int)."""
import re
TOK=re.compile(r"S\(\d+\)|\(|\)|[^\s()]+")
def parse(s):
    toks=TOK.findall(s); pos=[0]
    def go():
        t=toks[pos[0]]; pos[0]+=1
        if t!="(": return t
        out=[]
        while toks[pos[0]]!=")": out.append(go())
        pos[0]+=1; return out
    return go()
def compile_(s,W):
    """returns python lambda source evaluating to (value,width) / bool"""
    t=parse(s)
    def e(t):
        if isinstance(t,str):
            if t.startswith('#b'): return (str(int(t[2:],2)),len(t)-2)
            if t.startswith('#x'): return (str(int(t[2:],16)),4*(len(t)-2))
            if t=='true': return ('True',0)
            if t=='false': return ('False',0)
            m=re.fullmatch(r'S\((\d+)\)',t); return (f"V['{m.group(1)}']",W(m.group(1)))
        h=t[0]
        if isinstance(h,list):
            if h[1]=='extract':
                a,w=e(t[1]); hi,lo=int(h[2]),int(h[3]); return (f"(({a}>>{lo})&{(1<<(hi-lo+1))-1})",hi-lo+1)
            if h[1]=='zero_extend': a,w=e(t[1]); return (a,w+int(h[2]))
            if h[1]=='sign_extend':
                a,w=e(t[1]); k=int(h[2]); return (f"(({a})|({((1<<(w+k))-1)^((1<<w)-1)} if ({a})>>{w-1}&1 else 0))",w+k)
            if h[1]=='rotate_left':
                a,w=e(t[1]); k=int(h[2])%w; return (f"((({a})<<{k}|({a})>>{w-k})&{(1<<w)-1})",w)
            raise ValueError(h)
        if h=='_': return (t[1][2:],int(t[2]))
        args=[e(x) for x in t[1:]]
        A=[a for a,_ in args]; w=args[0][1] if args else 0; m=(1<<w)-1
        if h=='and': return ("("+" and ".join(A)+")",0)
        if h=='or': return ("("+" or ".join(A)+")",0)
        if h=='not': return (f"(not {A[0]})",0)
        if h=='=>': return (f"((not {A[0]}) or {A[1]})",0)
        if h=='=': return (f"({A[0]}=={A[1]})",0)
        if h=='ite': return (f"({A[1]} if {A[0]} else {A[2]})",args[1][1])
        if h=='bvadd': return (f"(({A[0]}+{A[1]})&{m})",w)
        if h=='bvsub': return (f"(({A[0]}-{A[1]})&{m})",w)
        if h=='bvand': return (f"({A[0]}&{A[1]})",w)
        if h=='bvor': return (f"({A[0]}|{A[1]})",w)
        if h=='bvnot': return (f"(~{A[0]}&{m})",w)
        if h=='bvult': return (f"({A[0]}<{A[1]})",0)
        if h=='bvule': return (f"({A[0]}<={A[1]})",0)
        if h=='bvlshr': return (f"({A[0]}>>{A[1]})",w)
        if h=='concat':
            out=A[-1]; ww=args[-1][1]
            for a,wa in reversed(args[:-1]): out=f"(({a}<<{ww})|{out})"; ww+=wa
            return (out,ww)
        raise ValueError(h)
    src,_=e(t)
    return eval("lambda V: bool("+src+")")

"""BTOR2 nodes -> SMT-LIB define-funs over pm's state vars. B(id) in candidates = node value (state-only
cone). defs(ids, phase) returns definitions named b_<id>_<phase> (pre uses s_k, post uses n_k)."""
import bt,pm
def sv(j,ph): return ('s_' if ph=='pre' else 'n_')+str(pm.sidx(j))
def bits(v,w): return f"#b{v:0{w}b}"
def defs(ids,ph):
    order=[]; seen=set()
    def visit(j):
        st=[(j,0)]
        while st:
            x,k=st.pop()
            if k==0:
                if x in seen: continue
                seen.add(x); t=bt.N[x]
                if t[1] in('state','input') or t[1] in bt.LEAF: continue
                st.append((x,1))
                for a in (t[3:4] if t[1] in('slice','uext','sext') else t[3:]):
                    a=a.lstrip('-')
                    if a in bt.N and bt.N[a][1]!='sort' and a not in seen: st.append((a,0))
            else: order.append(x)
    for j in ids: visit(j.lstrip('-'))
    out=[]
    def ref(x):
        neg=x.startswith('-'); j=x.lstrip('-'); t=bt.N[j]; w=bt.W(j)
        if t[1]=='state': e=sv(j,ph)
        elif t[1]=='input': raise ValueError('input in cone '+j)
        elif t[1]=='const': e='#b'+t[3]
        elif t[1]=='constd': e=bits(int(t[3])%(1<<w),w)
        elif t[1]=='consth': e=bits(int(t[3],16),w)
        elif t[1]=='zero': e=bits(0,w)
        elif t[1]=='one': e=bits(1,w)
        elif t[1]=='ones': e=bits((1<<w)-1,w)
        else: e=f"b_{j}_{ph}"
        return f"(bvnot {e})" if neg else e
    B=lambda e:f"(= {e} #b1)"
    for j in order:
        t=bt.N[j]; op=t[1]; w=bt.W(j); a=[ref(x) for x in t[3:]]
        if op=='slice': e=f"((_ extract {t[4]} {t[5]}) {a[0]})"
        elif op=='uext': e=f"((_ zero_extend {t[4]}) {a[0]})" if t[4]!='0' else a[0]
        elif op=='sext': e=f"((_ sign_extend {t[4]}) {a[0]})" if t[4]!='0' else a[0]
        elif op=='not': e=f"(bvnot {a[0]})"
        elif op=='neg': e=f"(bvneg {a[0]})"
        elif op in('and','or','xor','add','sub','mul','udiv','urem','shl','sll','srl','sra','concat','nand','nor','xnor'):
            f={'and':'bvand','or':'bvor','xor':'bvxor','add':'bvadd','sub':'bvsub','mul':'bvmul','udiv':'bvudiv','urem':'bvurem','sll':'bvshl','srl':'bvlshr','sra':'bvashr','concat':'concat','nand':'bvnand','nor':'bvnor','xnor':'bvxnor'}[op]
            e=f"({f} {a[0]} {a[1]})"
        elif op in('eq','neq','ult','ulte','ugt','ugte','slt','slte','sgt','sgte'):
            r={'eq':'=','ult':'bvult','ulte':'bvule','ugt':'bvugt','ugte':'bvuge','slt':'bvslt','slte':'bvsle','sgt':'bvsgt','sgte':'bvsge'}
            c=f"(not (= {a[0]} {a[1]}))" if op=='neq' else f"({r[op]} {a[0]} {a[1]})"
            e=f"(ite {c} #b1 #b0)"
        elif op=='ite': e=f"(ite {B(a[0])} {a[1]} {a[2]})"
        elif op=='redor': e=f"(ite (= {a[0]} #b{'0'*bt.W(t[3])}) #b0 #b1)"
        elif op=='redand': e=f"(ite (= {a[0]} #b{'1'*bt.W(t[3])}) #b1 #b0)"
        elif op=='implies': e=f"(bvor (bvnot {a[0]}) {a[1]})"
        else: raise ValueError(op)
        out.append(f"(define-fun b_{j}_{ph} () (_ BitVec {w}) {e})")
    return out,ref

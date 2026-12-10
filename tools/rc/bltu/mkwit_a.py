import pickle,asim
A=asim.Model('arr.btor2'); d=pickle.load(open('cex_run_arr.pkl','rb'))
with open('arr.wit','w') as f:
    f.write('sat\nb0\n#0\n')
    for k,j in enumerate(A.STATES):
        if j in A.INIT: continue
        if A.isarr(j):
            iw,w=A.IW(j),A.W(j)
            for i,v in enumerate(d['S0'][j]): f.write(f"{k} [{i:0{iw}b}] {v:0{w}b}\n")
        else: f.write(f"{k} {d['S0'][j]:0{A.W(j)}b}\n")
    for t,I in enumerate(d['frames']):
        f.write(f"@{t}\n")
        for k,j in enumerate(A.INPS): f.write(f"{k} {I[j]:0{A.W(j)}b}\n")
    f.write('.\n')

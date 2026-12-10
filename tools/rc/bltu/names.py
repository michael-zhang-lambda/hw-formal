import bt
ON={}
for t in bt.L:
    if t[1]=='output' and bt.N[t[2].lstrip('-')][1]=='state' and not t[2].startswith('-'): ON.setdefault(t[2],t[3])
for t in bt.L:
    if t[1]=='state' and len(t)>3: ON.setdefault(t[0],t[3])
if __name__=='__main__':
    for t in bt.L:
        if t[1]=='state' and int(t[0])>=2940 and not ON.get(t[0],'').startswith('RTL.sb'): print(t[0],bt.W(t[0]),ON.get(t[0],'?'), 'init='+bt.INIT.get(t[0],'-'))

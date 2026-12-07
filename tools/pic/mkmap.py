"""mkmap.py DIR -> DIR/map.json: per-register recorder/condmet, ILA ids, arr ids, wrapper roles."""
import sys,re,json,subprocess,os
d=sys.argv[1]
L=[l.split(';')[0].split() for l in open(d+'/m.btor2') if l.strip() and not l.startswith(';')]
outs={t[3]:t[2] for t in L if t[1]=='output' and len(t)>3}
names={t[3]:t[0] for t in L if t[1]=='state' and len(t)>3}
def fold(i): return subprocess.run(['python3',os.path.join(os.path.dirname(os.path.abspath(__file__)),'fold.py'),'12',i],capture_output=True,text=True,cwd=d).stdout.split(':',1)[1].strip()
M={'ILA':{},'ARR':{},'REC':{},'CM':{}}
for k in range(32):
    M['ILA'][k]=names[f'ILA.x{k}']; M['ARR'][k]=names[f'RTL.gpr_regfile.regfile.arr[{k}]']
for o,i in outs.items():
    if re.fullmatch(r'post_value_holder__p\d+__',o):
        s=fold(i)
        g=re.match(r'\(!\(\(\(s8669 \| s8572\) & !s(\d+)\) & (.*)\) \| \(s(\d+) == (.*)\)\)$',s)
        cm,trig,rec,val=g.groups()
        m=re.fullmatch(r'arr\[(\d+)\]@\d+',val)
        if m: k=int(m.group(1)); M['REC'][k]=rec; M['CM'][k]=cm; M['M3']=trig[1:]
        elif val.startswith('RTL.near_mem.icache.rg_addr'): M['A1']=rec; M['CM1']=cm; M['M2']=trig[1:]
        else:
            mm=re.search(r'& !s(\d+)\) & s8669',trig)
            if mm: M['M1']=mm.group(1)
json.dump(M,open(d+'/map.json','w'),indent=0); print({k:v for k,v in M.items() if not isinstance(v,dict)})

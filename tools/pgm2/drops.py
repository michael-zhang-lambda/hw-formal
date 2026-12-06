import re,sys,pickle,os
base=sys.argv[1]; NN=int(sys.argv[2]) if len(sys.argv)>2 else 30
d=[]
for line in open(base+'.log'):
    r=re.search(r'r(\d+)\]',line)
    for x in re.findall(r'#(\d+)',line): d.append((r.group(1) if r else '?',int(x)))
os.environ['PK']=base+'.pkl'
sys.argv=['show.py']; exec(open('show.py').read().split('for a in sys.argv')[0])
for r,i in d[:NN]: print(r,i,pp(cs[i][2])[:260])

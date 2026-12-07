"""sdrops.py DROPS [N]: first N drops among structural (non-mined) candidates, skipping known-false forms."""
import sys,re
ST=set()
for f in ('ctlS.txt','spec2.txt.sim','spec3.txt.sim','spec4.txt.sim','mpft1.txt.sim','c1.txt','oh1.txt.sim','bid1.txt','ord1.txt.sim','bid2.txt','ring1.txt.sim'):
    ST|=set(l.strip() for l in open(f))
def known_false(c):
    return (c.startswith('(=> (= ((_ extract') and ' (bvult (bvsub' in c and '(or (bvult' not in c and '(and' not in c[:12]) \
        or c.startswith('(= ((_ zero_extend 1)') or c.startswith('(=> (= S(') and ' (bvult (bvsub' in c and '(or (bvult' not in c
n=int(sys.argv[2]) if len(sys.argv)>2 else 15
for l in open(sys.argv[1]):
    r,c=l.rstrip('\n').split('\t',1)
    if '(not (not' in c: continue
    if r.startswith('init') or re.fullmatch(r'\(or \(= S\(\d+\) #b.\) \(= S\(\d+\) #b.\)\)',c): continue
    if c in ST and not known_false(c):
        print(r,'|',c[:230]); n-=1
        if n==0: break

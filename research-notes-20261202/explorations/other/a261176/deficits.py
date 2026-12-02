import sys,json,math,itertools
from pathlib import Path
from functools import lru_cache
B=int(sys.argv[1]);P=json.load(open('min-shapes.json'))
def phi(d):return sum(math.gcd(i,d)==1 for i in range(1,d+1))
def E(x):
 z=[i for i in range(121) if x>>i&1];return len(z)*sum((i//11)**2+(i%11)**2 for i in z)-sum(i//11 for i in z)**2-sum(i%11 for i in z)**2
EE=lru_cache(None)(E)
def masks(sh):
 for a,b,sw in itertools.product((-1,1),(-1,1),(0,1)):
  pts=[(a*y,b*x) if sw else (a*x,b*y) for x,y in sh]
  u=min(x for x,y in pts);v=min(y for x,y in pts)
  m=sum(1<<(11*(x-u)+y-v) for x,y in pts);w=max(x for x,y in pts)-u+1;h=max(y for x,y in pts)-v+1
  for i in range(12-w):
   for j in range(12-h):yield m<<(11*i+j)
@lru_cache(None)
def shapes(d):
 k=121//d;s=json.load(open(f'near-{k}-{B//phi(d)}.json')); groups={}
 for e,p in s:groups.setdefault(phi(d)*(e-P[str(k)][0]),set()).update(masks(p))
 return sorted(groups.items())
ans=[]
for ds,_ in json.load(open('incompatible.json')):
 d,e,f=ds
 if len(sys.argv)>2 and (d,e) not in [(2,3),(2,5)]:continue
 k=121//f;floor=P[str(k)][0];best=B+1
 for cx,X in shapes(d):
  if cx>=best:break
  for cy,Y in shapes(e):
   if cx+cy>=best:break
   for x in X:
    for y in Y:
     z=x&y
     if z.bit_count()==k:best=min(best,cx+cy+phi(f)*(EE(z)-floor))
 print(ds,best,'exact' if best<=B else 'lower',flush=True);ans.append([ds,best])
Path(f'deficits-{B}.json').write_text(json.dumps(ans))

import json, math, itertools
from collections import Counter
from pathlib import Path
grid=[(x,y) for x in range(-7,8) for y in range(-7,8)]
ks=sorted({121//d for d in range(2,61)})
def canonical(s):
 u=min(x for x,y in s);v=min(y for x,y in s)
 return tuple(sorted((x-u,y-v) for x,y in s))
allsh={}
def energy(s):
 return len(s)*sum(x*x+y*y for x,y in s)-sum(x for x,y in s)**2-sum(y for x,y in s)**2
for k in ks:
 best=None; found=set()
 for i in range(k):
  for j in range(i+1):
   # Using fractional parts and reflections/permutations loses no minimizing centroid.
   r=sorted(((k*x-i)**2+(k*y-j)**2,x,y) for x,y in grid)
   v=r[k-1][0];w=sum(s[0] for s in r[:k])
   if best is not None and w>k*best:continue
   fixed=[(x,y) for z,x,y in r if z<v];ties=[(x,y) for z,x,y in r if z==v]
   for chosen in itertools.combinations(ties,k-len(fixed)):
    s=fixed+list(chosen)
    if sum(x for x,y in s)!=i or sum(y for x,y in s)!=j:continue
    e=energy(s)
    if best is None or e<best:found=set();best=e
    if e==best:
     for a,b in itertools.product((-1,1),repeat=2):
      found.add(canonical([(a*x,b*y) for x,y in s]));found.add(canonical([(b*y,a*x) for x,y in s]))
 allsh[k]=(best,sorted(found))
 print(k,best,len(found))
Path('min-shapes.json').write_text(json.dumps(allsh))

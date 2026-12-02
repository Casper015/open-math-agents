"""Check the cell-marginal LP upper witness exactly, using only the Python standard library."""
import json,math,itertools
from collections import defaultdict
from fractions import Fraction as F
data=json.load(open('exact-witness.json'));labels=data['labels'];shapes=data['shapes'];weights=[F(s) for s in data['weights']]
points=[(x,y) for x in range(-5,6) for y in range(-5,6)];reps=sorted({tuple(sorted(map(abs,p))) for p in points})
orb=[reps.index(tuple(sorted(map(abs,p)))) for p in points];O=len(reps);cells=[[i for i in range(121) if orb[i]==o] for o in range(O)]
# For fixed orbit counts the squared radii are fixed. Choose extremes of all
# distinct linear orders induced by a projection in the fundamental octant.
ratios={F(0),F(1)}
for group in cells:
 for i,j in itertools.combinations(group,2):
  x,y=points[i];u,v=points[j]
  if y!=v and 0<F(x-u,v-y)<1:ratios.add(F(x-u,v-y))
r=sorted(ratios);orders=[]
for l,h in zip(r,r[1:]):
 t=(l+h)/2;orders.append([sorted(g,key=lambda i:points[i][0]*t.denominator+points[i][1]*t.numerator,reverse=True) for g in cells])
def energy(sel):
 k=len(sel);return k*sum(x*x+y*y for x,y in sel)-sum(x for x,y in sel)**2-sum(y for x,y in sel)**2
assert all(w>=0 for w in weights) and len(weights)==len(labels)+len(shapes)
b=defaultdict(F);v=F(energy(points))
for (i,o),w in zip(labels,weights):
 assert 1<=i<=121 and 0<=o<O
 b['label',i]+=w;b['cap',o]+=w
 for d in range(2,61):
  if i%d==0:b[d,o]+=w
for (d,h,c),w in zip(shapes,weights[len(labels):]):
 assert len(h)==O and sum(h)==121//d and all(0<=k<=len(g) for k,g in zip(h,cells))
 phi=sum(math.gcd(i,d)==1 for i in range(1,d+1))
 # Explicitly reconstruct an actual subset of the asserted cost for this histogram.
 assert any(phi*energy([points[i] for order,k in zip(z,h) for i in order[:k]])==c for z in orders)
 b['shape',d]+=w;v+=w*c
 for o,t in enumerate(h):b[d,o]-=w*t
assert all(b['label',i]==1 for i in range(1,122))
assert all(b['cap',o]==len(g) for o,g in enumerate(cells))
assert all(b['shape',d]==1 and all(b[d,o]==0 for o in range(O)) for d in range(2,61))
assert v==387700
print('Exact fractional assignment and realizable shapes:',len(labels),'label weights;',len(shapes),'shape weights; objective',v)

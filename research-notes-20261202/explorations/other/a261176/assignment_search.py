"""For each chosen set of pairwise coprime labels, solve its relocation exactly."""
import json,math,random
from pathlib import Path
import numpy as np
from scipy.optimize import linear_sum_assignment
data=json.load(open('inputs.json'))
for n in range(1,24):
 src=np.array(data['grids'][str(n)],dtype=np.int64);L=n*n;xx=np.arange(L,dtype=np.int64)//n;yy=np.arange(L,dtype=np.int64)%n
 D=(xx[:,None]-xx)**2+(yy[:,None]-yy)**2
 G=np.gcd(src[:,None],src)-1;np.fill_diagonal(G,0)
 orig=int((G*D).sum()//2)
 best=orig; tested=set();rng=random.Random(981234+n); xx2=xx*xx+yy*yy
 # Cost of relocating one label against all other fixed labels, minus the constant gcd baseline.
 w=G.sum(axis=1);C=w[:,None]*xx2-2*((G@xx)[:,None]*xx+(G@yy)[:,None]*yy)+(G@xx2)[:,None]
 numbers=list(range(L));primes=[i for i,z in enumerate(src) if z==1 or all(z%d for d in range(2,math.isqrt(z)+1))]
 def group(pref):
  selected=[];b=1
  for i in pref:
   v=int(src[i])
   if math.gcd(b,v)==1:b*=v;selected.append(i)
  return tuple(sorted(selected))
 def run(seq):
  global best
  S=group(seq)
  if S in tested:return
  tested.add(S);ids=np.array(S)
  M=C[np.ix_(ids,ids)];i,j=linear_sum_assignment(M)
  val=orig+int(M[i,j].sum()-np.trace(M))
  if val<best:
   z=src.copy();z[ids[j]]=src[ids[i]];Z=np.gcd(z[:,None],z)-1
   assert int((Z*D).sum()//2)==val;best=val
   Path(f'candidate-assignment-{n}.txt').write_text(' '.join(map(str,z))+'\n')
 run(primes)
 # Force each label into the optimizable set; complete with the prime labels.
 for i in numbers:run([i]+[j for j in primes if j!=i])
 for rep in range(450):
  perm=numbers.copy();rng.shuffle(perm);run(perm)
 print(n,len(tested),best-orig,flush=True)

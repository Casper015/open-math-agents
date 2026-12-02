from fractions import Fraction as Q
from math import prod
from prefix import factors

S={3,7,13,19,31,37,59,61,73,79,103,127,157,313}
T=3200
heads={59,61,73,103,127}
C=Q(626,625)*prod(Q(p+1,p) for p in S)
def prime(n):return n>=2 and all(n%d for d in range(2,int(n**.5)+1))
for U in [10000,100000,1000000,3000000]:
 possible=set(heads); successors={}
 for k in range(T+1,U+1):
  if k%6!=1 or not prime(k):continue
  ds=factors(k+1);del ds[2]
  if all(v==1 and q in possible for q,v in ds.items()):
   successors[k]=list(ds);possible.add(k)
 g=Q(U+1,U-1)
 gain={p:g for p in possible};tc=Q(1)
 for p,ds in reversed(list(successors.items())):
  v=gain[p]*Q(p+1,p)
  if not ds:tc*=v
  else:
   h=min(ds);gain[h]=max(gain[h],v)
 # Mersenne terminal simple >U; odd exponents only. first Mersenne p>U has p+1>=U+2.
 b=C*prod(gain[h] for h in heads)*tc*Q(U-1,U-5)*Q(2**50+1,2**50)
 print(U,len(successors),float(b),[round(float(gain[h]-1),9) for h in sorted(heads)],flush=True)

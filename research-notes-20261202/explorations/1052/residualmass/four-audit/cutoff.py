from collections import defaultdict
from itertools import combinations
from math import isqrt
from fractions import Fraction as Q
rows=defaultdict(list)
for p in range(3,4096,2):
 if all(p%i for i in range(3,isqrt(p)+1,2)):
  v=((p+1)&-(p+1)).bit_length()-1;rows[v].append(p)
# Forward map each of at most four primes of a valuation to the smallest primes of that valuation.
small=sorted((p,v) for v,T in rows.items() for p in T[:4]);cut1=Q(1,17)*(1-Q(7,2**24))
cut2=Q(1,1200)
for stronger in (False,True):
 best=0;ex=None
 if stronger:cut2=Q(32,77)*(1-Q(170698752,2*86515715)*(1+Q(1,2**24)))
 for T in combinations(small,4):
  p,q,r,s=[p for p,v in T]
  if Q(1,q)+Q(1,r)+Q(1,s)<cut1 or Q(1,r)+Q(1,s)<cut2:continue
  val=sum(v for _,v in T)
  if val>best:best=val;ex=T
 print('stronger',stronger,'max cost',best,'witness',ex,'R14 bound',1+3*best,'offseed',1+2*best)

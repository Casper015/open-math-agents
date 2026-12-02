from math import isqrt,log1p,exp
from functools import lru_cache
def prime(n):
 return n>1 and all(n%i for i in range(2,isqrt(n)+1))
@lru_cache(None)
def chain(q,dep):
 if not dep:return log1p(2/(q-1)),[q]
 best=(log1p(2/(80*q-2)),[])
 for m in range(2,80,6):
  r=m*q-1
  if prime(r):best=max(best,chain(r,dep-1))
 return log1p(1/q)+best[0],[q]+best[1]
def run():
 total=log1p(1/3)
 for j in range(0,11):
  for b in range(1,45):
   q=2**b*5**j-1
   if q==3 or q%3!=1 or q>2*10**8 or not prime(q):continue
   v,path=chain(q,3)
   total+=v
   if q<10000:print(q,round(exp(v),9),path)
 print('plain',exp(total))
if __name__=='__main__':run()

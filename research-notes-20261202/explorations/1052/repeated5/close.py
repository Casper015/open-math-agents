from math import isqrt,log1p,exp,prod
from functools import lru_cache
from sys import argv
@lru_cache(None)
def pf(n):
 ans={};d=2
 while d*d<=n:
  if n%d==0:
   j=0
   while n%d==0:
    n//=d;j+=1
   ans[d]=j
  d+=1 if d==2 else 2
 if n>1:ans[n]=1
 return ans
@lru_cache(None)
def prime(n):return len(pf(n))==1 and n in pf(n)
mand=[3,7,13,19,31,37,61,73,79]
@lru_cache(None)
def closure(q):
 if q==5:return frozenset(),frozenset()
 if q!=3 and q%3!=1 or not prime(q):return None
 A={q};D=set()
 for s,e in pf(q+1).items():
  if s in (2,5):continue
  if e>1 or s==3:return None
  z=closure(s)
  if z is None:return None
  a,d=z;A.update(a);D.add((s,q));D.update(d)
 if len(dict(D))!=len(D):return None
 return frozenset(A),frozenset(D)
def merge(A,D,z):
 if z is None:return None
 a,d=z;N=D|d
 if len(dict(N))!=len(N):return None
 return A|a,N
def setup(S):
 a,d=frozenset(),frozenset()
 for q in S:
  w=merge(a,d,closure(q))
  if not w:return None
  a,d=w
 return a,d
def bounds(A,D,ban,C):
 pol=50
 table=dict(D)
 def chain(q):
  if q in ban or q<=C and merge(A,D,closure(q)) is None:return -100
  if q>C:return log1p(2/(q-1))
  if q in table:
   r=table[q]
   return log1p(1/q)+chain(r)
  best=log1p(2/(max(C+1,pol*q-1)-1)) if pol*q-1>C else log1p(2/(pol*q-2))
  # If the multiplier cutoff precedes C, the generic tail must start at pol*q-1.
  best=log1p(2/(pol*q-2))
  for m in range(2,pol,6):
   r=m*q-1
   if r>C: best=max(best,log1p(2/(r-1)));break
   if prime(r):best=max(best,chain(r))
  return log1p(1/q)+best
 total=log1p(1/3)
 # cover j<=16,b<=60 explicitly; raw nonprime tail is negligible
 for j in range(17):
  for b in range(1,61):
   z=2**b*5**j;q=z-1
   if q%3!=1 or q<=3:continue
   if q>C:
    total+=log1p(2/(q-1));continue
   if prime(q):total+=max(0,chain(q))
 return exp(total+3e-10)
if __name__=='__main__':
 C=int(argv[1]);A,D=setup(mand)
 print('bound',bounds(A,D,set(),C))
 for q in [103,157,487,127,199,397,823,313,1021,1279]:
  print(q,'without',bounds(A,D,{q},C), 'with',bounds(*setup(mand+[q]),set(),C) if setup(mand+[q]) else 0)

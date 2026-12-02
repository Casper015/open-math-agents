"""Direct recheck for a<=63; trial division of candidate odd atoms, certified seed factors."""
from functools import cache
from math import prod, gcd,isqrt
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
src=Path(__file__).resolve().parents[2]/'residual-four'
ds=json.loads((src/'seeds.json').read_text());certs=json.loads((src/'prime-certificates.json').read_text())
@cache
def prime(q):
 if q<10000 or certs[str(q)].get('trial'):
  assert q>=2 and all(q%d for d in range(2,isqrt(q)+1))
 else:
  f=certs[str(q)]['n_minus_one']
  assert len({p for p,e in f})==len(f) and all(q>p>=2 and e>=1 and prime(p) for p,e in f)
  assert prod(p**e for p,e in f)==q-1
  for p,e in f:
   w=certs[str(q)]['witnesses'][str(p)]
   assert pow(w,q-1,q)==1 and gcd(pow(w,(q-1)//p,q)-1,q)==1
 return True
@cache
def power(x):
 d=next((j for j in range(3,isqrt(x)+1,2) if x%j==0),x)
 e=0
 while x%d==0:e+=1;x//=d
 return (d,e) if x==1 else (None,None)

def enumerate_atoms(A,B,k,xmin):
 if k==0:
  if A==B:yield ()
  return
 if B<=A:return
 if k==1:
  x,r=divmod(A,B-A)
  if r==0 and x>=xmin and x%2:yield (x,)
  return
 x=max(xmin,A//(B-A)+1)|1
 while B*x**k<=A*(x+1)**k:
  for rest in enumerate_atoms(A*(x+1),B*x,k-1,x+2):yield (x,)+rest
  x+=2

def main():
 c=[0]*5;tuples=[0]*5;found={};reject=Counter()
 for a in range(1,64):
  F=(1<<a)+1;seed=dict(ds[str(a)])
  assert prod(p**e for p,e in seed.items())==F and all(prime(p) and e>0 for p,e in seed.items())
  for k in range(5):
   for w in range(k+1):
    for W in combinations(seed,w):
     A=prod(p**e+(p not in W) for p,e in seed.items());B=2**(a+1);c[k]+=1
     for xs in enumerate_atoms(A,B,k,3):
      tuples[k]+=1;f=dict(seed);res=set()
      if any(power(x)[0] is None for x in xs):reject[k,'composite base']+=1;continue
      for x in xs:
       p,e=power(x)
       if p in res or e<=seed.get(p,0):break
       res.add(p);f[p]=e
      else:
       if res&seed.keys()!=set(W):continue
       n=(1<<a)*prod(p**e for p,e in f.items());assert F*prod(p**e+1 for p,e in f.items())==2*n
       found[n]=k
 assert set(found)=={6,60,90,87360}
 print('through 63',c,tuples,sorted(found.items()))
if __name__=='__main__':main()

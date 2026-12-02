"""Independent finite screen; no imports from the proposed screen. Integer-valued valuation budgets."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod, isqrt
from time import monotonic
import json
from pathlib import Path
L,R,A=3500,4096,24
@cache
def fac(n):
 ans={};i=2
 while i*i<=n:
  while n%i==0:
   n//=i;ans[i]=ans.get(i,0)+1
  i=3 if i==2 else i+2
 if n>1:ans[n]=1
 return ans
primes=[p for p in range(3,R,2) if fac(p)=={p:1}]
@cache
def half(l):
 x=1
 for i in range(1,l):
  x=x*2%l
  if x==l-1:return i
  if x==1:return 0
 raise AssertionError(l)
# Row data indexed by exact odd-prime support of the successor.
by={}
for x in range(3,L+1,2):
 f=fac(x)
 if len(f)!=1:continue
 base,e=next(iter(f.items()));v=fac(x+1)
 by.setdefault(tuple(d for d in v if d!=2),[]).append((base,x,e,v))
@cache
def tail(bound,h):
 # Sum 1/u over h-smooth u>bound, with unique comparison at the FIRST peeled prime.
 if bound==0:return prod(Q(p,p-1) for p in h)
 if not h:return Q(0)
 p,*rest=h;rest=tuple(rest);i=1;sum0=Q(0)
 while i<=bound:
  sum0+=tail(bound//i,rest)/i;i*=p
 return sum0+prod(Q(q,q-1) for q in rest)*Q(p,(p-1)*i)

def list_states(groups,H):
 # Pick zero or one value per prime base. Store (product, cost from successors).
 arr=[(Q(1),(0,0,0))]
 for options in groups.values():
  new=list(arr)
  for v,w in arr:
   for b,x,e,dd in options:
    vv=v*Q(x+1,x)
    if vv<2:new.append((vv,tuple(a+dd.get(p,0) for a,p in zip(w,H))))
  arr=new
 return arr

def screen(h):
 G=prod(Q(p,p-1) for p in h)
 U=tail((L+1)//2,h)/2+tail((L+1)//4,h)/4
 V=Q(3,4)*G/(R-1)
 assert 0<=U<1 and 0<V<1
 M=Q(2**A+1,2**A)*Q(L+1,L)**3*Q(R,R-1)/(1-U)/(1-V)
 residual={l:[] for l in h};classes={}
 for count in range(4):
  for support in combinations(h,count):
   for row in by.get(support,[]):
    l,x,e,dd=row
    if l in h:residual[l].append(row)
    elif dd.get(2) in (1,2) and half(l):
     v=half(l)&-half(l)
     classes.setdefault(v,{}).setdefault(l,[]).append(row)
 best=Q(0); tested=0;opts=[[(0,0,{})]+[(x,e,dd) for _,x,e,dd in residual[l]] for l in h]
 for tt,groups in [*classes.items(),(0,{})]:
  # For tt=0 nothing is forced. For positive tt, it equals 2^v2(actual a).
  es=list_states(groups,h)
  for choice in product(*opts):
   rs=prod((Q(x+1,x) for x,_,_ in choice if x),start=Q(1));caps=[]
   if rs>=2:continue
   for i,(x,e,dd) in enumerate(choice):
    l=h[i]
    if x:
     req_seed=(tt!=0 and half(l)==tt)
     caps.append((i,e-int(req_seed)-sum(v.get(l,0) for _,_,v in choice)))
     if req_seed and e==1:break
   else:
    for m,w in es:
     if any(w[i]>c for i,c in caps):continue
     z=rs*m
     if z<2:
      best=max(best,z);tested+=1
 score=M*best
 assert score<2,(h,score)
 return score,tested

if __name__=='__main__':
 d1=Q(1,17)*(1-Q(7,2**A)); cutoff=Q(1,1200)-Q(1,R)
 # Use derived arithmetic endpoints; there is no 2500 sieve cutoff in this generation.
 qmax=int(2/(d1-Q(1,R)));rmax=int(1/cutoff)
 allh=[(p,q,r) for p,q in combinations([t for t in primes if t<=qmax],2)
       for r in primes if q<r<=rmax and Q(1,r)>cutoff and Q(1,q)+Q(1,r)+Q(1,R)>=d1]
 assert len(allh)==4172
 t0=monotonic();worst=(Q(0),());tests=0
 for h in allh:
  sc,ct=screen(h);worst=max(worst,(sc,h));tests+=ct
 out={'cases':len(allh),'qmax':qmax,'rmax':rmax,'max_upper':str(worst[0]),'triple':worst[1],'feasible_selections':tests}
 Path('independent-ledger.json').write_text(json.dumps(out,indent=2))
 print(out,'elapsed',round(monotonic()-t0,2),flush=True)

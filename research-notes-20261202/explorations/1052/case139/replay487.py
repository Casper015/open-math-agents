"""Exact proof of the additional disjunction 277 | n or 487 | n.

The initial overestimate assumes 20 <= a, 4 <= e. No height cutoff on n.
The proof uses the analytic tail bound in SupplierSplit.lean, upper_tail.
"""
from array import array
from functools import lru_cache
from math import isqrt,prod
from fractions import Fraction
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 15000000
primal=array('I',range(N+2))
for p in range(2,isqrt(N+1)+1):
 if primal[p]==p:
  for i in range(p*p,N+2,p):
   if primal[i]==i:primal[i]=p

def factors(n):
 while n>1:
  p=primal[n]
  yield p
  n//=p

def children(p):return tuple(q for q in factors(p+1) if q not in (2,17))
S=(3,5,7,31,61,67,127,139,271)
owner={q:p for p in S for q in children(p)}
blocked={277,487}
ps=[]; child={}
for p in range(3,N,2):
 if primal[p]!=p or p==17 or p in blocked:continue
 kids=children(p)
 if len(set(kids))<len(kids):continue
 if any(q not in child or owner.get(q,p)!=p for q in kids):continue
 ps.append(p);child[p]=kids
assert set(S)<=set(ps)
seed=(1+Fraction(1,2**20))*(1+Fraction(1,17**4))
tails=[((Fraction(N+1,N-3))**5*Fraction(17**5,17**5-5))*seed]
for _ in ps:tails.append(tails[-1]*Fraction(N+1,N-1))
def supported(ban):
 allowed=set()
 for p in ps:
  if p not in ban and all(q in allowed for q in child[p]):allowed.add(p)
 return allowed
def bound(V):
 return Fraction(prod(p+1 for p in V),prod(V))*tails[len(V)]
record=[];live=[];nodes=0
def check(ban):
 global nodes
 nodes+=1
 V=supported(ban)
 if not set(S)<=V:return
 h=bound(V)
 if h<2:
  record.append(h);return
 # If two candidate successors use the same simple factor, at least one is absent.
 owners={}
 for p in sorted(V):
  for q in child[p]:
   if q in owners:
    r=owners[q];check(ban|{r});check(ban|{p});return
   owners[q]=p
 live.append((V,h))
check(set())
print('cutoff',N,'universe',len(ps),'nodes',nodes,'certified upper leaves',len(record),'unresolved',len(live))
if record:
 h=max(record);print('closest upper bound',f'{float(h):.12f}','exact slack > 1/'+str((2-h).denominator//(2-h).numerator+1))
assert not live, 'cutoff insufficient for the 277/487 split'

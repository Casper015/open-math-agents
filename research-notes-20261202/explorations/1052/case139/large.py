"""Test whether the 277/487 exclusion can be certified at a larger cutoff."""
import math,sys
from array import array
from functools import lru_cache
from fractions import Fraction
N=int(sys.argv[1]) if len(sys.argv)>1 else 2000000
spf=array('I',range(N+2))
for p in range(2,math.isqrt(N+1)+1):
 if spf[p]==p:
  for j in range(p*p,N+2,p):
   if spf[j]==j: spf[j]=p
def fs(x):
 r=[]
 while x>1:
  p=spf[x];x//=p
  if p not in [2,17]:r.append(p)
 return r
base=[3,5,7,31,61,67,127,139,271]
owners={q:p for p in base for q in fs(p+1)}
visible={}; best=(0,[]);nodes=0;maxcert=0
for p in range(3,N):
 if p in [17,277,487] or spf[p]!=p:continue
 f=fs(p+1)
 if all(q in visible and owners.get(q,p)==p for q in f) and len(f)==len(set(f)):
  visible[p]=f
def go(banned):
 global best,nodes,maxcert
 nodes+=1
 V={}
 conflict={}
 pair=None
 for p,f in visible.items():
  if p not in banned and all(q in V for q in f):
   V[p]=f
   for q in f:
    if not pair and q in conflict:pair=q,conflict[q],p
    conflict[q]=p
 value=math.prod(1+1/p for p in V)
 # bound for a>=28 and e>=256 (where available), with desaturated endpoints 
 cap=value*(1+2**-28)*(1+17**-256)*((N+1)/(N-1))**(len(V)-len(owners))*((N+1)/(N-3))**6*(17**6/(17**6-5))
 if cap<2:maxcert=max(maxcert,cap);return
 if value<=best[0]:return
 if pair:
  q,x,y=pair;go(banned|{y});go(banned|{x})
 elif value>best[0]:best=(value,sorted(V))
go(set())
print(N,len(visible),nodes,'best live',best[0], 'maxcert',maxcert)
if best[0]:print(best[1][:40],best[1][-4:])

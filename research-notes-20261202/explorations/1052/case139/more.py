# Exploratory only. Products are rounded; replay any exclusion using exact rational arithmetic.
from array import array
from math import isqrt,prod
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 15000000
spf=array('I',range(N+2))
for p in range(2,isqrt(N)+1):
 if spf[p]==p:
  for i in range(p*p,N+2,p):
   if spf[i]==i:spf[i]=p
def fs(v):
 a=[]
 while v>1:
  p=spf[v];v//=p
  if p not in (2,17):a.append(p)
 return tuple(a)
C={3,5,7,31,61,67,127,139,271}
owner={q:p for p in C for q in fs(p+1)}
U={}
for p in range(3,N,2):
 if spf[p]!=p or p==17:continue
 xs=fs(p+1)
 if len(xs)==len(set(xs)) and all(q in U and owner.get(q,p)==p for q in xs):U[p]=xs
def check(Y,B,depth=14, choose='first'):
 nodes=0
 def go(y,b,level):
  nonlocal nodes
  nodes+=1; who={q:p for p in y for q in U[p]};v=set()
  for p,qs in U.items():
   if p not in b and all(q in v and who.get(q,p)==p for q in qs):v.add(p)
  if not y<=v or prod(1+1/p for p in y)>=2:return False
  if prod(1+1/p for p in v)*(1+2**-20)*(1+17**-4)*((N+1)/(N-1))**len(v)*((N+1)/(N-3))**5*(17**5/(17**5-5))<2:return False
  opts=sorted(v-y)
  if not opts or level==0:return True
  p=opts[0]
  return go(y|{p},b,level-1) or go(y,b|{p},level-1)
 return go(C|Y,B,depth),nodes
if __name__=='__main__':
 for preset,ban in [({487,541,577},{277}),({277},set()),(set(),set())]:
  print('for',preset,ban,flush=True)
  for p in (277,487,541,577,1087,1153,1951,2143,2311,4327,4447,4621,8191,8863):
   if p not in preset and p not in ban:
    print(p,check(preset,ban|{p},20),flush=True)

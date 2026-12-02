from core import *
from collections import Counter
def check(N,yes,no,J=5, tighter=False, cutoff=10000000, depth=70):
 s=Sieve(N); stats=Counter(); first=[]; nodes=0
 bounds=[]
 def walk(y,n,d):
  nonlocal nodes
  nodes+=1
  V=s.allowed(y,n)
  if not y<=V:stats['conflict']+=1;return
  if weight(y)>=2:stats['over']+=1;return
  tail=F(N+1,N-1)**(len(V)-(len(set(q for x in y for q in s.rows[x])) if tighter else 0))*F(N+1,N-3)**J*F(17**J,17**J-5)
  hi=weight(V)*(1+F(1,2**20))*(1+F(1,17**4))*tail
  if hi<2:stats['under']+=1;bounds.append((hi,d));return
  free=sorted(p for p in V-y if p<=cutoff)
  if not free or d>=depth:stats['live']+=1;first.append((sorted(y-core), float(weight(y)),float(hi)));return
  p=free[0];walk(y|{p},n,d+1);walk(y,n|{p},d+1)
 walk(core|set(yes),set(no),0)
 return stats,nodes,first,bounds
if __name__=='__main__':
 for N in (100000,200000,500000):
  for q in (487,541,577):
   st,n,l,b=check(N,[],[277,q],depth=19)
   print(N,q,n,st,('open',l[0]) if l else ('worst hi',float(max(b)[0]) if b else None))

from math import prod
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import sys
sys.dont_write_bytecode=True
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'round2/erdos'))
from tables import pre,oddfactors
core={3,5,7,31,61,67,127,139,271}
def weight(S):return prod((F(p+1,p) for p in S),start=F(1))
class Sieve:
 def __init__(self,N):
  self.N=N
  self.base=pre([],core,N)[0]
  self.rows={p:tuple(oddfactors(p+1)) for p in self.base}
  self.lower=weight(core)
 def allowed(self,yes,no):
  owners={}
  for r in yes:
   for q in self.rows[r]:
    if q in owners:return set()
    owners[q]=r
  V=set()
  for p in self.base:
   if p not in no and all(q in V and owners.get(q,p)==p for q in self.rows[p]):V.add(p)
  return V
 def upper(self,S):
  n=self.N
  return (1+F(1,2**28))*(1+F(1,17**4))*weight(S)*F(n+1,n-1)**len(S)*F(n+1,n-3)**6*F(17**6,17**6-5)
 def classify(self,limit):
  from collections import Counter
  stats=Counter(); live=[]
  def walk(yes,no):
   V=self.allowed(yes,no)
   if not yes<=V or self.upper(V)<2:stats['under']+=1;return
   if weight(yes)>=2:stats['over']+=1;return
   rem=sorted(p for p in V-yes if p<=limit)
   if not rem:live.append(sorted(yes-core));return
   p=rem[0];walk(yes|{p},no);walk(yes,no|{p})
  walk(core,set())
  return stats,live
if __name__=='__main__':
 N=int(sys.argv[1]);T=int(sys.argv[2]);s=Sieve(N);stats,live=s.classify(T)
 print('base',len(s.base),'scope',T,'branches',stats,'survive',len(live))
 if live:print('forced',set.intersection(*map(set,live)))
 ps=sorted(p for p in s.base if p not in core and p<=T)
 print(ps)
 for k in range(1,6):
  best=[]
  for ii in combinations(ps,k):
   if all(set(l)&set(ii) for l in live) and not any(set(j)<set(ii) for j in best):best.append(ii)
  if best:print('covers',k,best[:35]);break
 print('first survivors',live[:15])

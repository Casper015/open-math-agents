from pathlib import Path
from functools import lru_cache
import sys,math
exec(Path(__file__).with_name('replay487.py').read_text().split('record=[]')[0])
logtail0=math.log(float(tails[0]))
# Floating scores select split order. The independent replay uses exact integers at every leaf.
logweights={p:math.log1p(1/p)+math.log1p(2/(N-1)) for p in ps}
def possible(y,b):
 o=owner.copy()
 for r in y:
  for q in child[r]:o[q]=r
 v=set()
 for p,qs in child.items():
  if p not in b and all(q in v and o.get(q,p)==p for q in qs):v.add(p)
 return frozenset(v)
def score(v):return sum(logweights[p] for p in v)
def go(y,b):
 v=possible(y,b)
 cap=bound(v)
 if cap<2:return [('upper',y,b,v,cap)]
 if not y<=v:return [('bad',y,b,v,cap)]
 if Fraction(prod(1+p for p in y),prod(y))>=2:return [('lower',y,b,v,cap)]
 if len(v)==len(y):return [('live',y,b,v,cap)]
 from math import log
 thresh=math.log(2)-logtail0
 def gain(p):
  ys=score(possible(y|{p},b));ns=score(possible(y,b|{p}))
  return (max(ys-thresh,0)+max(ns-thresh,0),max(ys,ns),p)
 x=min(v-y,key=gain)
 return go(y|{x},b)+go(y,b|{x})
if __name__=='__main__':
 res=go(frozenset(S),frozenset())
 from collections import Counter
 print(N,len(res),Counter(x[0] for x in res))
 for r,y,b,v,h in res[:30]:print(r,sorted(y-set(S))[:9],sorted(b)[:9],len(v),float(h))

from pathlib import Path
from math import prod
import sys
t=Path(__file__).with_name('replay487.py').read_text()
exec(t[:t.index('record=[]')])
def children_all(V):return {p:tuple(q for q in child[p] if q in V) for p in V}
def bound_paths(V,par, verbose=False):
 highest={}; weights={}
 for p in sorted(V,reverse=True):
  weights[p]=(1+1/p)*highest.get(p,1)
  if par.get(p) is not None:
   q=par[p];highest[q]=max(highest.get(q,1),weights[p])
 ks=[p for p in V if par.get(p) is None]
 ratio=prod(weights[p] for p in ks)
 if verbose:print('trees',len(ks),[(x,round(weights[x],9)) for x in ks[:10]])
 return ratio
def optimize(V,xs):
 from random import Random
 choices=[p for p in sorted(V) if len(xs[p])>1]
 par={p:(max(xs[p]) if xs[p] else None) for p in V}
 h=bound_paths(V,par)
 for p in choices*2:
  q=par[p]
  for j in xs[p]:
   par[p]=j;g=bound_paths(V,par)
   if g<h:q=j;h=g
  par[p]=q
 return par,h
V=set(ps);x=children_all(V);par,h=optimize(V,x)
print('N',N,'num',len(V),'weighted max',h,'tail',float(tails[len(V)]),'total',h*float(tails[len(V)]))
bound_paths(V,par,True)

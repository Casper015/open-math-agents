"""Compute the ordinary fractional coloring LP for the 29-point seed.

Floating-point simplex only selects a candidate basis. The final primal and
dual certificates are checked with fractions against the exact graph.
"""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
import numpy as np
from snail_check import adj,edges

n=len(adj)
independent=[0]
for v in range(n):
    independent += [s|(1<<v) for s in independent if not s & adj[v]]
assert len(set(independent))==len(independent)
masks=sorted(independent)
columns=np.array([[(s>>v)&1 for s in masks] for v in range(n)],dtype=float)
basis=[masks.index(1<<v) for v in range(n)]
seen=set()
rhs=np.ones(n)+np.random.default_rng(231110069).uniform(0,1e-5,n)
for pivot in range(10000):
    t=tuple(basis)
    assert t not in seen, 'simplex cycled'
    seen.add(t)
    B=columns[:,basis]
    x=np.linalg.solve(B,rhs)
    y=np.linalg.solve(B.T,np.ones(n))
    scores=y@columns
    candidates=np.flatnonzero(scores>1+1e-7)
    if not len(candidates):
        break
    # A perturbed right side separates degenerate pivots during discovery.
    enter=int(np.argmax(scores))
    direction=np.linalg.solve(B,columns[:,enter])
    rows=np.flatnonzero(direction>1e-8)
    ratios=x[rows]/direction[rows]
    eligible=rows[ratios<=min(ratios)+1e-12]
    leave=min(eligible,key=lambda i:basis[i])
    basis[leave]=enter
else:
    raise RuntimeError('iteration cap')

def solve_exact(A):
    rows=[[F(int(u)) for u in row]+[F(1)] for row in A]
    for i in range(n):
        k=next(k for k in range(i,n) if rows[k][i])
        rows[i],rows[k]=rows[k],rows[i]
        v=rows[i][i]
        rows[i]=[u/v for u in rows[i]]
        for j in range(n):
            if i!=j and (v:=rows[j][i]):
                rows[j]=[s-v*t for s,t in zip(rows[j],rows[i])]
    return [r[-1] for r in rows]

x=solve_exact(B);y=solve_exact(B.T)
primal={masks[j]:w for j,w in zip(basis,x) if w}
def vertices(s):
    return [v for v in range(n) if (s>>v)&1]
assert min(x)>=0 and min(y)>=0
assert all(not any(s>>u&1 and s>>v&1 for u,v in edges) for s in primal)
assert all(sum(w for s,w in primal.items() if s>>v&1)>=1 for v in range(n))
assert all(sum(y[v] for v in vertices(s))<=1 for s in masks)
assert sum(x)==sum(y)
cert={'fractional_chromatic_number':str(sum(x)),'number_of_independent_sets':len(masks),
      'primal':[{'I':vertices(s),'weight':str(w)} for s,w in primal.items()],
      'dual':[str(w) for w in y]}
Path(__file__).with_name('G29-ordinary-certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
print('Exact ordinary fractional chromatic number:',sum(x),'independent sets:',len(masks),'nonzero color classes:',len(primal))

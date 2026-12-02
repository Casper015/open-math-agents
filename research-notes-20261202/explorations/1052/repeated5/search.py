from close import *
from collections import Counter
C=200000
cands=[q for q in range(7,20000,6) if prime(q) and closure(q) is not None]
baseline=setup(mand+[103,157,127,199,397,313,499])
nodes=Counter()
def dfs(A,D,ban,depth):
 u=bounds(A,D,ban,C)
 l=prod(1+1/q for q in A)
 if u<2-1e-10: nodes['ub']+=1;return
 if l>2+1e-10: nodes['lb']+=1;return
 if depth==0:
  nodes['surv']+=1
  if nodes['surv']<3: print('surv',l,u,sorted(A),len(ban),flush=True)
  return
 for q in cands:
  if q in A or q in ban:continue
  new=merge(A,D,closure(q))
  if new is None or new[0]&ban:continue
  dfs(*new,ban,depth-1)
  dfs(A,D,ban|{q},depth-1)
  return
dfs(*baseline,set(),int(argv[1]))
print(nodes,flush=True)

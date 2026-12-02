"""Check the chain cost and smooth leaf bounds on the known examples, with integer arithmetic."""
from math import comb, prod
import json

def v2(x):
    return (x&-x).bit_length()-1

def trial(n):
    f={};p=2
    while p*p<=n:
        while n%p==0:
            n//=p
            f[p]=f.get(p,0)+1
        p=3 if p==2 else p+2
    if n>1:f[n]=1
    return f

def check(N):
    f=trial(N);a=f.pop(2);F=2**a+1
    assert F*prod(p**e+1 for p,e in f.items())==2*N
    E={p for p in f if F%p}
    if not E:
        assert N==6
        return {'N':N,'offseed':[]}
    M=max(E);L=M.bit_length()
    # ceil(log2(M+1)) = bit_length(M) for M>=1.
    P={p for p,e in f.items() if e==1 and p<=M}
    R={p for p,e in f.items() if e>=2 and p<=M}
    s=len(R)
    # Select one child per nonleaf; there is at most one incoming edge.
    children={p:[q for q in sorted(P) if (p+1)%q==0] for p in P}
    assert all(sum(q in cs for cs in children.values())<=1 for q in P)
    edges={p:cs[0] for p,cs in children.items() if cs}
    leaves={p for p in P if not children[p]}
    shadow=set();sums=[]
    for root in P-set(edges.values()):
        chain=[root]
        while chain[-1] in edges:chain.append(edges[chain[-1]])
        assert not shadow.intersection(chain)
        shadow.update(chain)
        t=chain[-1]
        assert t in leaves and set(trial(t+1)) <= R|{2}
        cost=sum(v2(p+1) for p in chain)
        assert 2**cost*(t-1) <= (root-1)*(t+1)
        assert cost<=L+1
        sums.append(cost)
    assert shadow==P
    base=sum(v2(p+1) for p in E)
    actual=sum(v2(p**f[p]+1) for p in E)
    cap=(L+1)*comb(L+s,s+1)+s*L
    assert len(leaves)<=comb(L+s,s+1)
    assert a<=2*actual+1 and actual<=base<=cap
    return dict(N=N,a=a,M=M,s=s,L=L,leaves=sorted(leaves),cost_actual=actual,cost_base=base,
                sum_simple_chain_costs=sum(sums),capacity=cap)
if __name__=='__main__':
    print(json.dumps([check(N) for N in [6,60,90,87360,146361946186458562560000]],indent=2))

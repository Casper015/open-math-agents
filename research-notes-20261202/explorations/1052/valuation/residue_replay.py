"""Exact residue-tier bounds and adjacent-cut discrepancy witnesses."""
from fractions import Fraction
from math import prod
import json
from cut_replay import factor, valuation, logrows

def low(m,M):
    return prod(p**e for p,e in factor(m).items() if p%M != 1)

def rowsummary(N):
    rows=factor(N);a=rows.pop(2);F=2**a+1;m=prod(p**e for p,e in rows.items())
    U=logrows(rows)
    assert F*prod(U.values())==m
    table=[]
    for s in range(2,10):
        M=2**s
        cap=prod(p**e for p,e in rows.items() if p%M!=1)//low(F,M)
        modular=prod(u%M for u in U.values())
        descent=1
        for p,e in rows.items():
            j=valuation(p**e-1,2)
            if 2<=j<=s:
                assert U[p]%(2**j)==1+2**(j-1)
                descent*=1+2**(j-1)
        assert descent<=modular<=cap
        table.append([s,cap,modular,descent])
    return dict(N=N,a=a,columns=['dyadic_level','capacity_after_seed','modular_lower','descent_lower'],tiers=table)

def jump_test(rows,a):
    u=logrows(rows)
    m=prod(p**e for p,e in rows.items());V=(2**a+1)*prod(u.values())
    supply=factor(V);ps=sorted(rows.keys()|supply.keys())
    R=Fraction(m,V);P=Fraction(1);H=max(P,R);jumps=[]
    for p in ps:
        k=rows.get(p,0)-supply.get(p,0)
        j=Fraction(p)**k
        if k:jumps.append((p,k))
        P*=j;H=max(H,P,R/P)
    assert P==R and H**2>=R*max(p**abs(k) for p,k in jumps)
    return dict(a=a,ratio=str(R),max_cut=str(H),largest_jump=max(p**abs(k) for p,k in jumps))
if __name__=='__main__':
    out={'known':[rowsummary(n) for n in [6,60,90,87360,146361946186458562560000]],
         'two_sided':jump_test({17:2,307:1,52189:1,15252861517:1},4)}
    print(json.dumps(out,indent=2))

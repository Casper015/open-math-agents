"""Exact arithmetic checks of all numerical threshold cuts, including an unpaid closed ledger.

The named closed countermodels live on the high-order Fermat seeds, not on all
odd primes simultaneously. No local Lean or Lake invocation.
"""
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

@cache
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def valuation(n,p):
    assert n>0 and p>=2
    e=0
    while n%p==0:
        e+=1
        n//=p
    return e
def floor_log(n,base):
    assert n>0 and base>1
    count=0
    while n>=base:
        n//=base
        count+=1
    return count
def factor(n):
    f={}
    i=2
    while i*i<=n:
        while n%i==0:
            f[i]=f.get(i,0)+1
            n//=i
        i+=1
    if n>1:f[n]=1
    return f
def crt(r,m,s,n):
    assert gcd(m,n)==1
    return r+m*(((s-r)*pow(m,-1,n))%n),m*n
def logrows(rows):
    return {p:(p**e+1)>>valuation(p**e+1,2) for p,e in rows.items()}
def profile(a,rows):
    f=2**a+1
    u=logrows(rows)
    # For each nonempty tail it suffices to test at its smallest member:
    # the tail is constant on the preceding gap and the capacity decreases.
    return {L:sum(rows[p]-valuation(f,p)-sum(valuation(u[q],p)
        for q,e in rows.items() if e==1) for p in rows if p>=L)
        -sum(floor_log(u[q],L) for q,e in rows.items() if e>=2)
        for L in sorted(rows)}

def fully_balanced_seed():
    a=4;F=17
    y2=15252861517
    rows={17:2,307:1,52189:1,y2:1}
    assert all(prime(q) for q in rows)
    u=logrows(rows)
    D={p:rows[p]-valuation(F,p)-sum(valuation(x,p) for x in u.values()) for p in rows}
    assert list(D.values())==[0,0,0,1]
    assert sum(valuation(p**e+1,2) for p,e in rows.items())==a+1
    m=prod(p**e for p,e in rows.items());U=F*prod(u.values())
    assert m%F==0 and (U-m)%6==0
    return {'a':a,'F':F,'rows':rows,'seed_order':8,'exact_deficits':D,'nested_profile':profile(a,rows)}
def nested_cut_countermodel():
    a=4;B=3;W=6
    F=17
    p=13
    z,m=crt(F*pow(4-F,-1,4*W)%(4*W),4*W,1,F*p)
    while not prime(z):z+=m
    y,m=crt(1,12* p * z,-1,F**3)
    while not (prime(y) and valuation(y+1,F)==3): y+=m
    rows={F:4,p:40,z:1,y:1}
    assert all(prime(k) for k in rows)
    u=logrows(rows)
    odd=prod(k**e for k,e in rows.items());left=F*prod(u.values())
    assert (odd-left)%W==0 and gcd(odd*left,B)==1 and odd%F==0
    assert sum(valuation(k**e+1,2) for k,e in rows.items())==a+1
    deficits={k:rows[k]-valuation(F,k)-sum(valuation(v,k) for v in u.values()) for k in rows}
    assert deficits[F]==0
    assert all(v>=0 for v in deficits.values()) and any(deficits.values())
    cuts=profile(a,rows)
    assert max(cuts.values())<=0
    return {'a':a,'F':F,'seed_order':8,'rows':rows,'exact_deficits':deficits,'nested_profile':cuts}
if __name__=='__main__':
    known=[]
    for n in (6,60,90,87360,146361946186458562560000):
        rows=factor(n);a=rows.pop(2)
        assert (2**a+1)*prod(p**e+1 for p,e in rows.items())==2*n
        data=profile(a,rows);assert max(data.values())<=0
        known.append({'N':n,'a':a,'cut_profile':data,'max_deficit':max(data.values())})
    out={'known':known,'prior_seed_closed_example':fully_balanced_seed(),'passes_all_nested_cuts':nested_cut_countermodel()}
    print(json.dumps(out,indent=2))

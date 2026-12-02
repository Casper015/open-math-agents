"""Independent rational replay, with direct modular orbits and divisor identities."""
from fractions import Fraction as Q
from math import isqrt,gcd,prod
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
import json

@lru_cache(None)
def primes_of(n):
    r={}; j=2
    while j*j<=n:
        if n%j==0:
            c=0
            while n%j==0:n//=j;c+=1
            r[j]=c
        j=3 if j==2 else j+2
    if n>1:r[n]=1
    return r

@lru_cache(None)
def minus_classes(l):
    # If 2^s=-1 mod l for the first time then all solutions are odd multiples of s.
    x=1
    for s in range(1,l):
        x=x*2%l
        if x==l-1:return s&-s
        if x==1:return None
    raise AssertionError(l)
def envelope():
    primes=[p for p in range(3,32) if primes_of(p)=={p:1}]
    worst=Q(0); cases=0
    fact=[primes_of(n) for n in range(2049)]
    for p,q in combinations(primes,2):
        rows={};g=Q(p*q,(p-1)*(q-1))
        for u in range(1,2049):
            f=fact[u]
            if f.keys()-{p,q}:continue
            g-=Q(1,u)
            for h in (2*u,4*u):
                ff=primes_of(h-1)
                if len(ff)!=1:continue
                l,=ff
                if l in (p,q):continue
                c=minus_classes(l)
                if c is not None:rows.setdefault(c,[]).append((l,h))
        tail=Q(1)/(1-Q(3,4)*g)
        for ps,qs in product((0,1),repeat=2): # 1 = exponent one
            if 3 not in (p,q) and (p%3==2 and ps or q%3==2 and qs):continue
            local=tail*(1+Q(1,p**(2-ps)))*(1+Q(1,q**(2-qs)))
            for choices in [[],*rows.values()]:
                mx=Q(1)
                for k in range(1,len(choices)+1):
                    for sub in combinations(choices,k):
                        if len({v[0] for v in sub})<k:continue
                        total=prod(h//(h&-h) for l,h in sub)
                        if (ps and total%(p*p)==0) or (qs and total%(q*q)==0):continue
                        mx=max(mx,prod(Q(h,h-1) for l,h in sub))
                cases+=1;worst=max(worst,mx*local)
    assert worst==Q(170698752,86515715)
    final=worst*Q(257,256)*Q(252,251)/(1-Q(45,32*250));assert final<2
    return str(worst),str(final),cases

def ab(a,seed,W):
    known={p:e for p,e in seed.items() if p not in W};A=prod(p**seed[p] for p in W)*prod(p**e+1 for p,e in known.items());B=2**(a+1)
    g=gcd(A,B)
    return A//g,B//g
def divisors_pairs(A,B,lo):
    # For two residual rows, (c*x-A)*(c*y-A)=A*B, c=B-A.
    if A>=B:return
    c=B-A;lo=max(lo,A//c+1)
    # The smaller factor is positive, and is at most sqrt(A*B).
    for x in range(lo|1,(A+isqrt(A*B))//c+1,2):
        d=c*x-A
        t,r=divmod(A*B,d)
        if r:continue
        y,r=divmod(A+t,c)
        if r==0 and y>x and y%2:yield x,y
def three(a,W,seed):
    A,B=ab(a,seed,W)
    if A>=B:return
    # For x>3, ratio <= (1-3/x)^-1, so x <= 3B/(B-A).
    # Exact inequality test below is optional and checks the bound direction.
    for x in range(3,3*B//(B-A)+1,2):
        if B*x**3>A*(x+1)**3:continue
        for y,z in divisors_pairs(A*(x+1),B*x,x+2):
            assert A*(x+1)*(y+1)*(z+1)==B*x*y*z
            yield x,y,z
def rank3():
    count=0;integer=0;winners=[];candidates=[]
    for a in range(1,47):
        seed=primes_of(2**a+1)
        for k in range(4):
            for W in combinations(seed,k):
                count+=1
                for xyz in three(a,W,seed):
                    integer+=1;candidates.append((a,W,xyz));fs=[primes_of(x) for x in xyz]
                    if any(len(f)!=1 for f in fs):continue
                    bases=[next(iter(f)) for f in fs]
                    if len(set(bases))!=3 or set(bases)&seed.keys()!=set(W):continue
                    if any(f[p]<=seed.get(p,0) for p,f in zip(bases,fs)):continue
                    winners.append((a,W,xyz))
    assert winners==[]
    return count,integer,winners,candidates
if __name__=='__main__':
    v=envelope();s=rank3()
    print('head, full bound, configurations',v)
    print('rank-three partitions, integer triples, verified solutions',s[:3])
    Path('rank3-replay.json').write_text(json.dumps({'head':v,'exact_rank3':s},indent=2))

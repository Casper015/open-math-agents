"""Exact classification with at most two residual primes, using a proved preliminary bound a<=43."""
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
import json

@cache
def factor(n):
    assert n>0
    answer={}
    p=2
    while p*p<=n:
        while n%p==0:
            answer[p]=answer.get(p,0)+1
            n//=p
        p = 3 if p==2 else p+2
    if n>1:answer[n]=answer.get(n,0)+1
    return answer

def combined(f,g):
    out=dict(f)
    for p,e in g.items():out[p]=out.get(p,0)+e
    return out

def divisors_up_to(f,limit):
    ds=[1]
    for p,e in f.items():
        old=ds;ds=[]
        for m in old:
            for _ in range(e+1):
                if m>limit:break
                ds.append(m);m*=p
    return ds

def sigma(f):
    return prod(p**e+1 for p,e in f.items())

def run(max_a=43):
    verified=set();stats=dict(partitions=0,divisors=0,integral_pairs=0,largest_tested_power=0,max_smaller_limit=0,odd_X_tried=0)
    # Envelope for p=3, and for p>=5 (after reserving a possible 3 row).
    c3=Fraction(4,3)/(Fraction(5,6)*Fraction(11,12)*Fraction(7,8))
    c5=Fraction(4,3)*Fraction(6,5)/(1-Fraction(3,16))
    assert c3==Fraction(768,385) and c5==Fraction(128,65) and c5<c3
    cap=c3*(1+Fraction(1,2**12))*(1+Fraction(1,1024))/(1-Fraction(9,8*1023))
    assert cap<2
    def accept(a,seed,base,W,atoms):
        f=dict(base)
        R=set()
        for x in atoms:
            if x<3 or x%2==0:return
            stats['largest_tested_power']=max(x,stats['largest_tested_power'])
            fs=factor(x)
            if len(fs)!=1:return
            p,e=next(iter(fs.items()))
            if p in f or e<=seed.get(p,0):return
            f[p]=e;R.add(p)
        if R.intersection(seed)!=set(W):return
        N=2**a*prod(p**e for p,e in f.items())
        assert (2**a+1)*sigma(f)==2*N
        assert set(factor(N//(2**a*(2**a+1))))==R
        verified.add(N)
    for a in range(1,max_a+1):
        F=2**a+1
        seed=factor(F)
        for w in range(3):
            for W in combinations(seed,w):
                stats['partitions']+=1
                base={p:e for p,e in seed.items() if p not in W}
                C=prod(p**seed[p] for p in W)
                A=C*sigma(base);B=2**(a+1)
                g=gcd(A,B);A//=g;B//=g
                if w==0 and A==B:accept(a,seed,base,W,[])
                c=B-A
                if c<=0:continue
                if w<=1 and A%c==0:accept(a,seed,base,W,[A//c])
                # Build the factorization without trial dividing A*B.
                fAB={p:seed[p] for p in W}
                for p,e in base.items():fAB=combined(fAB,factor(1+p**e))
                fAB[2]=fAB.get(2,0)+(a+1)-2*(g.bit_length()-1)
                assert min(fAB.values())>=0 and prod(p**e for p,e in fAB.items())==A*B
                via_divisors=set()
                for d in divisors_up_to(fAB,isqrt(A*B)):
                    stats['divisors']+=1
                    X,r=divmod(A+d,c)
                    if r or X<3 or X%2==0:continue
                    Y,r=divmod(A+A*B//d,c)
                    if r or Y<3 or Y%2==0 or gcd(X,Y)!=1:continue
                    stats['integral_pairs']+=1
                    via_divisors.add((X,Y))
                # Independent enumeration:  A/c < X <= (A+sqrt(A*B))/c for X<=Y.
                limit=(A+isqrt(A*B))//c
                stats['max_smaller_limit']=max(stats['max_smaller_limit'],limit)
                via_small_X=set()
                for X in range(3,limit+1,2):
                    stats['odd_X_tried']+=1
                    if c*X<=A:continue
                    Y,rem=divmod(A*(X+1),c*X-A)
                    if rem==0 and Y>=X and Y%2==1 and gcd(X,Y)==1:
                        via_small_X.add((X,Y))
                assert via_small_X==via_divisors
                for X,Y in via_small_X:accept(a,seed,base,W,[X,Y])
    if max_a==43: assert verified=={6,60,90,87360}
    return dict(max_a=max_a,envelope=str(cap),solutions=sorted(verified),**stats)

if __name__=='__main__':
    print(json.dumps(run(),indent=2))

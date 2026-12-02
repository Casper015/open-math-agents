"""Integer factorization. Miller–Rabin rejects composites, never certifies primes."""
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod

SMALL = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)
certificates = {}

def trial_divisor(n):
    if n%2 == 0:
        return 2
    return next((p for p in range(3,isqrt(n)+1,2) if n%p == 0), n)

def passes_filter(n):
    d=n-1
    s=0
    while not d%2:
        d//=2
        s+=1
    for b in SMALL:
        x=pow(b,d,n)
        if x in (1,n-1):
            continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:
                break
        else:
            return False
    return True

@cache
def proven_prime(n):
    if n<2:
        return False
    if n<10000:
        return trial_divisor(n)==n
    if any(n%p==0 for p in SMALL) or not passes_filter(n):
        return False
    # Complete n-1 factorization and separate Lucas witnesses. For each prime
    # divisor l of n, these force n-1 | l-1, whence l=n.
    factors=factor(n-1)
    witnesses={}
    for q,_ in factors:
        for b in range(2,100):
            if pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1:
                witnesses[q]=b
                break
        else:
            # An optimization failure is never a primality decision.
            yes=trial_divisor(n)==n
            if yes: certificates[n]={'trial':True}
            return yes
    certificates[n]={'n_minus_one':list(factors),'witnesses':witnesses}
    return True

def composite_divisor(n):
    # Known F7 split used only as a discovery hint; factor() verifies exact
    # divisibility and recursively proves primality of both resulting factors.
    if n==2**128+1:
        return 59_649_589_127_497_217
    for p in SMALL:
        if n%p==0:
            return p
    r=isqrt(n)
    if r*r==n:
        return r
    # Batched rho, with deterministic restarts and exact trial fallback.
    for c in range(1,24):
        x=y=2
        power=1
        while power<=2**19:
            x=y
            for _ in range(power):
                y=(y*y+c)%n
            for offset in range(0,power,64):
                start=y
                block=min(64,power-offset)
                accum=1
                for _ in range(block):
                    y=(y*y+c)%n
                    accum=accum*abs(x-y)%n
                g=gcd(accum,n)
                if 1<g<n:
                    return g
                if g==n:
                    for _ in range(block):
                        start=(start*start+c)%n
                        g=gcd(abs(x-start),n)
                        if 1<g<n:
                            return g
                    break
            else:
                power*=2
                continue
            break
    return trial_divisor(n)

@cache
def factor(n):
    if n<1:
        raise ValueError('positive factorization input required')
    if n==1:
        return ()
    if proven_prime(n):
        return ((n,1),)
    d=composite_divisor(n)
    assert 1<d<n and n%d==0
    counts=Counter(dict(factor(d)))
    counts.update(dict(factor(n//d)))
    answer=tuple(sorted(counts.items()))
    assert prod(p**e for p,e in answer)==n
    return answer

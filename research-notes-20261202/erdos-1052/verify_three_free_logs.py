"""Independent integer-log verification of the two finite certificates.

Compute upper/lower enclosures for natural logarithms. Uses trial division
for primes, and collects the top gains per bucket independently.
"""
from itertools import product
from math import isqrt
from heapq import nlargest

D = 10**18
M = 400_000
small_primes = []
for k in range(2, isqrt(M)+1):
    if all(k%p for p in small_primes if p*p <= k):
        small_primes.append(k)

def prime(k):
    for p in small_primes:
        if p*p > k:
            break
        if k%p == 0:
            return False
    return True

def ceil_div(x,y):
    return -((-x)//y)

def log_ratio(n,d):
    # z=(n-d)/(n+d). Sum positive terms through z^15, and control the
    # remaining geometric tail by 2*z^17/(17*(1-z*z)).
    a,b=n-d,n+d
    assert 0 <= a < b
    l=h=0
    v,w=a,b
    for j in range(1,17,2):
        l+=(2*D*v)//(j*w)
        h+=ceil_div(2*D*v,j*w)
        v*=a*a
        w*=b*b
    h+=ceil_div(2*D*v*b*b,17*w*(b*b-a*a))
    return l,h

P=[p for p in range(5,M+1,2) if prime(p)]
eligible=[p for p in P if p%3==1]
lo2,_=log_ratio(2,1)
base=log_ratio(M+1,M)[1]+sum(log_ratio(p*p+1,p*p)[1] for p in P)
upgrade={p:log_ratio(p*(p+1),p*p+1)[1] for p in eligible}
assert all(base+log_ratio(2**a+1,2**a)[1]+sum(upgrade[p] for p in eligible[:a+1])<lo2
           for a in range(2,32,2))
base+=log_ratio(2**32+1,2**32)[1]

def audit(H,B,weighted):
    tl,th=log_ratio(H+1,H)
    Q=(7,13,19,31,37,43,61)
    E=(5,11)
    gains=[]
    for p in eligible:
        if p>=H:
            break
        w=((p+1)&-(p+1)).bit_length()-1 if weighted else 1
        gain=upgrade[p]-w*tl
        if gain>0:
            gains.append((p,gain))
    cases=0
    maximum=0
    for e in product((2,4,6),repeat=2):
        start=base+B*th
        for q,t in zip(E,e):
            start+=log_ratio(q**t+1,q**t)[1]-log_ratio(q*q+1,q*q)[0]
        for mask in range(1<<len(Q)):
            off={q for i,q in enumerate(Q) if not ((mask>>i)&1)}
            caps={q:t for q,t in zip(E,e) if t<6}
            caps.update({q:1 for q in Q if q not in off})
            buckets={q:[] for q in caps}
            total=start
            for p,g in gains:
                if p in off:
                    continue
                for q in caps:
                    if p%q==q-1:
                        buckets[q].append(g)
                        break
                else:
                    total+=g
            total+=sum(sum(nlargest(caps[q],g)) for q,g in buckets.items())
            maximum=max(maximum,total)
            cases+=1
    assert cases==1152 and maximum<lo2
    print('scale',D,'H',H,'budget',B,'max log upper',maximum,'log(2) lower',lo2)
audit(58000,2038,False)
audit(106000,3455,True)

"""Finite arithmetic examples for the proof and separated-simple-prime model."""
from fractions import Fraction as Q
from math import prod, isqrt

def factors(n):
    ans={}
    j=2
    while j*j<=n:
        while n%j==0:
            ans[j]=ans.get(j,0)+1
            n//=j
        j+=1
    if n>1:
        ans[n]=1
    return ans

def H(f):
    return sum((Q(e,p) for p,e in f.items() if p!=2),Q(0))

def main():
    X={2:4,5:4,17:4,19:1,37:3}
    N=prod(p**e for p,e in X.items())
    outputs=[factors(p**e+1) for p,e in X.items()]
    sigma=prod(p**e+1 for p,e in X.items())
    for p in (2,3,19):
        assert sum(o.get(p,0) for o in outputs)==X.get(p,0)+(p==2)
    for p in (5,17,37):
        assert sum(o.get(p,0) for o in outputs)<=X[p]
    assert (sigma-2*N)%3==0 and N==803811950470000
    slack=H(X)-sum(H(o) for o in outputs)
    assert slack==Q(43773814079513,54798166346005)
    print('Valuation slice:',N,'ratio',Q(sigma,N),'H residual',slack)
    B=100_000
    sieve=bytearray([1])*(B+1)
    sieve[:2]=bytes(2)
    for i in range(2,isqrt(B)+1):
        if sieve[i]:
            sieve[i*i::i]=bytes((B-i*i)//i+1)
    colors={}
    for p in range(7,B+1,12):
        if sieve[p]:
            used={colors[q] for q in factors(p+1) if q in colors}
            c=next(c for c in range(len(used)+1) if c not in used)
            colors[p]=c
    for p,c in colors.items():
        assert all(colors[q]!=c for q in factors(p+1) if q in colors)
    totals={}
    for p,c in colors.items():
        totals[c]=totals.get(c,0)+1
    print('Finite illustration only: greedy independent color classes',totals,'primes <=',B)
    # Four disjoint vertex classes via independent retention are justified on paper.
    for p in (7,19,31,43):
        r=next(r for r in range(5,10000) if r!=p and factors(r)=={r:1} and r%6==1 and r%p==p-1)
        print('feeder',p,r,'v=',factors(r+1)[p])
if __name__=='__main__':
    main()

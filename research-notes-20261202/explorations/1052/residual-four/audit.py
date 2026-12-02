#!/usr/bin/env python3
"""Independent replay of classification.json, trusting no search or factorization routine."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import argparse, json

def load(root,name):
    return json.loads((root/(name+'.json')).read_text())

def certificate_checker(data):
    @cache
    def prime(p):
        if p<2:return False
        if p<10000 or data.get(str(p),{}).get('trial'):
            return all(p%d for d in range(2,isqrt(p)+1))
        entry=data[str(p)]
        factors=entry['n_minus_one']; seen=set()
        assert all(2<=q<p and e>0 for q,e in factors)
        assert prod(q**e for q,e in factors)==p-1
        for q,_ in factors:
            assert q not in seen and prime(q)
            seen.add(q)
            b=entry['witnesses'][str(q)]
            assert pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//q,p)-1,p)==1
        return True
    for p in data:assert prime(int(p))
    return prime

def tuples(r,target,lo):
    """target is the missing product prod(1+1/X)."""
    if r==0:
        if target==1:yield ()
        return
    if target<=1:return
    b,a=target.numerator,target.denominator
    if r==1:
        x,rem=divmod(a,b-a)
        if not rem and x>=lo and x%2:yield (x,)
        return
    # Equality gives 1-1/target <= sum(1/(X+1)) <= r/(lo+1).
    # Also, the later multipliers exceed 1, so 1+1/x < target.
    start=max(lo,a//(b-a)+1)
    start+=1-start%2
    for x in range(start,r*b//(b-a),2):
        for rest in tuples(r-1,target*Fraction(x,x+1),x+2):yield (x,)+rest

@cache
def power_base(x):
    p=next((p for p in range(2,isqrt(x)+1) if x%p==0),x)
    e=0
    while x%p==0:
        e+=1;x//=p
    return (p,e) if x==1 else (0,0)

def run(root):
    if not __debug__:raise RuntimeError('enable assertions')
    report=load(root,'classification'); seeds=load(root,'seeds')
    is_prime=certificate_checker(load(root,'prime-certificates'))
    low,high=report['binary_exponent_range']
    assert low==0 and report['rank_range']==[0,4] and set(map(int,seeds))==set(range(1,high+1))
    assert [row['a'] for row in report['per_exponent']]==list(range(1,high+1))
    solutions={}
    checks=0
    for row in report['per_exponent']:
        a=row['a'];F=2**a+1;seed=[tuple(pair) for pair in seeds[str(a)]]
        assert len(dict(seed))==len(seed) and all(e>=1 and is_prime(p) for p,e in seed)
        assert F==prod(p**e for p,e in seed)
        for rank in range(5):
            count=cases=accepted=0
            for size in range(min(len(seed),rank)+1):
                for overlap in combinations(seed,size):
                    cases+=1
                    fixed=[(p,e) for p,e in seed if (p,e) not in overlap]
                    required=Fraction(2**(a+1),F)
                    for p,e in fixed: required*=Fraction(p**e,p**e+1)
                    for xs in tuples(rank,required,3):
                        count+=1
                        atoms=[power_base(x) for x in xs]
                        if any(not p for p,_ in atoms):continue
                        rows=fixed+atoms
                        if len(dict(rows))!=len(rows):continue
                        if not all(dict(rows).get(p,0)>e for p,e in overlap):continue
                        n=2**a*prod(p**e for p,e in rows)
                        T,rem=divmod(n,2**a*F)
                        assert rem==0
                        residual=sorted(p for p,e in rows if e>dict(seed).get(p,0))
                        assert residual==sorted(p for p,_ in atoms)
                        assert T==prod(p**(dict(rows)[p]-dict(seed).get(p,0)) for p in residual)
                        # Direct unitary divisor sum for every survivor, independent of the Euler product.
                        sigma=0
                        for d in range(1,isqrt(n)+1):
                            q,r=divmod(n,d)
                            if not r and gcd(q,d)==1:sigma+=d+(q if d!=q else 0)
                        assert sigma==2*n and n not in solutions
                        solutions[n]={'N':n,'a':a,'T':T,'residual_rank':rank,
                                      'residual_bases':residual,'factorization':sorted([[2,a]]+[[p,e] for p,e in rows])}
                        accepted+=1
            assert (cases,count)==(row['cases_by_rank'][rank],row['odd_tuples_by_rank'][rank]), (a,rank,cases,count,row['cases_by_rank'][rank],row['odd_tuples_by_rank'][rank])
            assert accepted==row['solutions_by_rank'][rank]; checks+=cases
    assert [solutions[n] for n in sorted(solutions)]==report['solutions']
    print('Validated seed prime certificates,',checks,'partition/rank cases, and exact unitary-divisor sums for',sorted(solutions))
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('directory',nargs='?',type=Path,default=Path(__file__).resolve().parent)
    run(args.parse_args().directory)

#!/usr/bin/env python3
"""Exhaust all unitary perfect N with v2(N) <= 35 and omega(T) <= 3.

T=N/(2^a*(2^a+1)), a=v2(N). No upper bound on N, on an unknown prime,
or on the last unknown prime power is an input. Python standard library only.

For a positive even solution let F=2^a+1 and let W be the intersection
of the seed support with supp(T). Outside W every seed exponent is fixed.
Write C for the product of the full seed powers on W, and G=F/C.
If X_i are the FULL odd components at residual bases, the exact equation is
    A prod(X_i+1) = B prod(X_i),  A=C*sigma_star(G), B=2^(a+1).
For r>0 components A<B. With X the smallest component,
A*(X+1)^r >= B*X^r. The left-to-right ratio strictly decreases to A/B.
We double then bisect to obtain the exact upper bound from this inequality.
Once only one component remains, it must equal A/(B-A).

Independent check: 1-A/B <= r/(X+1), since
1-prod(1-1/(X_i+1)) <= sum(1/(X_i+1)). This gives the alternative first
bound X <= floor(r*B/(B-A))-1. For pairs put c=B-A and use
    (c*Y-A)*(c*Z-A)=A*B,   0 < c*Y-A <= sqrt(A*B)   (Y<=Z).
We enumerate divisors from the known factorization of the input products.
Both algorithms enumerate all strictly increasing odd tuples BEFORE any
prime-power or seed-overlap filter; their outputs are compared per partition.

a=0 cannot yield a unitary perfect number: N=1 fails, and for odd N>1,
v2(sigma_star(N))=1 would force N to have only one prime-power component.
Then N+1=2*N also fails. Thus the positive-a enumeration is complete.
"""
import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod


@cache
def factor(n):
    """Certified trial division; the final remainder is 1 or prime."""
    if n < 1:
        raise ValueError("positive integers required")
    factors = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append((p,e))
        p = 3 if p == 2 else p+2
    if n > 1:
        factors.append((n,1))
    return tuple(factors)


def smallest_bound(A, B, r):
    """Greatest integer x>=0 with A(x+1)^r >= B*x^r, for 0<A<B."""
    assert 0 < A < B and r > 0
    def possible(x):
        return A*(x+1)**r >= B*x**r
    lo,hi = 0,1
    while possible(hi):
        lo,hi = hi,2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if possible(mid):
            lo = mid
        else:
            hi = mid
    assert possible(lo) and not possible(lo+1)
    return lo


def via_smallest(A, B, r, stats, first=3):
    """Exact monotone bound for each nonfinal coordinate; solve the last."""
    if r == 0:
        return {()} if A == B else set()
    if A >= B:
        return set()
    if r == 1:
        z,rem = divmod(A,B-A)
        if rem == 0 and z >= first and z % 2:
            return {(z,)}
        return set()
    hi = smallest_bound(A,B,r)
    stats[f'max_smallest_bound_at_{r}'] = max(stats[f'max_smallest_bound_at_{r}'],hi)
    out = set()
    for x in range(first,hi+1,2):
        stats[f'odd_trials_at_{r}'] += 1
        for rest in via_smallest(A*(x+1), B*x, r-1, stats, x+2):
            out.add((x,)+rest)
    return out


def divisors_le(factors, bound):
    values = [1]
    for p,e in factors.items():
        if e == 0:
            continue
        next_values = []
        for start in values:
            d = start
            for _ in range(e+1):
                if d > bound:
                    break
                next_values.append(d)
                d *= p
        values = next_values
    return values


def via_hyperbola(A, B, factors, r, stats):
    """'factors' is the factorization of unreduced A*B."""
    if r == 0:
        return {()} if A == B else set()
    if B <= A:
        return set()
    if r == 1:
        z,rem = divmod(A,B-A)
        return {(z,)} if rem == 0 and z >= 3 and z % 2 else set()

    def pairs(A, B, fac, first):
        if B <= A:
            return set()
        g = gcd(A,B)
        A //= g
        B //= g
        reduced = fac.copy()
        for p,e in factor(g):
            reduced[p] -= 2*e
        assert all(e >= 0 for e in reduced.values())
        assert prod(p**e for p,e in reduced.items()) == A*B
        c = B-A
        out = set()
        for d in divisors_le(reduced,isqrt(A*B)):
            stats['positive_divisor_trials'] += 1
            y,rem = divmod(A+d,c)
            if rem or y < first or y%2 == 0:
                continue
            z,rem = divmod(A+A*B//d,c)
            if not rem and z > y and z%2:
                out.add((y,z))
        return out

    if r == 2:
        return pairs(A,B,factors,3)
    assert r == 3
    out = set()
    hi = 3*B//(B-A)-1
    for x in range(3,hi+1,2):
        fac = factors.copy()
        fac.update(dict(factor(x)))
        fac.update(dict(factor(x+1)))
        for y,z in pairs(A*(x+1),B*x,fac,x+2):
            out.add((x,y,z))
    return out


def checked_solution(a, seed, W, fixed, atoms):
    factors = {2:a, **fixed}
    residual = set()
    for x in atoms:
        fs = factor(x)
        if len(fs) != 1:
            return None
        p,e = fs[0]
        if p in factors or e <= seed.get(p,0):
            return None
        factors[p] = e
        residual.add(p)
    if residual.intersection(seed) != set(W):
        return None
    n = prod(p**e for p,e in factors.items())
    F = 2**a+1
    T,rem = divmod(n,2**a*F)
    assert rem == 0 and set(dict(factor(T))) == residual
    assert prod(1+p**e for p,e in factors.items()) == 2*n
    assert (n & -n).bit_length()-1 == a
    return {'N':n,'a':a,'T':T,'rank':len(residual),'residual_bases':sorted(residual),
            'prime_powers':sorted(p**e for p,e in factors.items())}


def run(max_a=35):
    if max_a < 0:
        raise ValueError('max-a must be nonnegative')
    if not __debug__:
        raise RuntimeError('run without -O so all certificate checks execute')
    stats = Counter()
    partitions = Counter()
    integer_tuples = Counter()
    found = {}
    for a in range(1,max_a+1):
        F = 2**a+1
        seed = dict(factor(F))
        assert prod(p**e for p,e in seed.items()) == F
        for size in range(min(3,len(seed))+1):
            for W in combinations(seed,size):
                stats['seed_partitions'] += 1
                fixed = {p:e for p,e in seed.items() if p not in W}
                C = prod(p**seed[p] for p in W)
                A = C*prod(p**e+1 for p,e in fixed.items())
                B = 2**(a+1)
                fac = Counter({p:seed[p] for p in W})
                fac[2] += a+1
                for p,e in fixed.items():
                    fac.update(dict(factor(p**e+1)))
                assert prod(p**e for p,e in fac.items()) == A*B
                for r in range(size,4):
                    partitions[r] += 1
                    candidates = via_smallest(A,B,r,stats)
                    independent = via_hyperbola(A,B,fac,r,stats)
                    assert candidates == independent, (a,W,r,candidates^independent)
                    integer_tuples[r] += len(candidates)
                    for atoms in sorted(candidates):
                        assert A*prod(x+1 for x in atoms) == B*prod(atoms)
                        stats['largest_integral_atom'] = max(stats['largest_integral_atom'],max(atoms,default=0))
                        sol = checked_solution(a,seed,W,fixed,atoms)
                        if sol is not None:
                            assert sol['N'] not in found
                            found[sol['N']] = sol
    return {'max_a':max_a,'max_rank':3,'solutions':[found[n] for n in sorted(found)],
            'solutions_by_rank':[sum(s['rank']==r for s in found.values()) for r in range(4)],
            'partitions_by_rank':[partitions[r] for r in range(4)],
            'odd_tuples_before_prime_power_tests_by_rank':[integer_tuples[r] for r in range(4)],
            'checks':dict(sorted(stats.items()))}

if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--max-a',type=int,default=35)
    args=parser.parse_args()
    print(json.dumps(run(args.max_a),indent=2))

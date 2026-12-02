#!/usr/bin/env python3
"""Exhaust residual ranks 0..4 for every binary exponent up to --max-a.

See RESULT.md for the coverage proof. All bounds, filters and final checks
use exact integers. Run without -O. Standard library + sibling exact_factor.py.
"""
import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
from exact_factor import certificates, factor


def smallest_upper(A,B,r):
    """Largest x>=0 such that A*(x+1)^r >= B*x^r (A<B,r>0)."""
    def permitted(x):
        return A*(x+1)**r >= B*x**r
    lo,hi=0,1
    while permitted(hi):
        lo,hi=hi,2*hi
    while hi-lo>1:
        mid=(lo+hi)//2
        if permitted(mid):
            lo=mid
        else:
            hi=mid
    assert permitted(lo) and not permitted(lo+1)
    return lo


def exact_roots(A,B,r,first,stats):
    if r==0:
        return {()} if A==B else set()
    if A>=B:
        return set()
    if r==1:
        z,rem=divmod(A,B-A)
        return {(z,)} if rem==0 and z>=first and z%2 else set()
    top=smallest_upper(A,B,r)
    key=f'maximum_upper_bound_with_{r}_unknowns'
    stats[key]=max(stats[key],top)
    out=set()
    for x in range(first,top+1,2):
        stats[f'odd_trials_with_{r}_unknowns']+=1
        for tail in exact_roots(A*(x+1),B*x,r-1,x+2,stats):
            out.add((x,)+tail)
    return out


def divisors_le(fs,limit):
    ds=[1]
    for p,e in fs.items():
        if e==0:
            continue
        new=[]
        for d in ds:
            for _ in range(e+1):
                if d>limit:
                    break
                new.append(d)
                d*=p
        ds=new
    return ds


@cache
def reduced_product_factors(numerator_terms,denominator_terms,g):
    # Factor each ORIGINAL small term. The reduced A*B may be much larger.
    fs=Counter()
    for n in numerator_terms+denominator_terms:
        fs.update(dict(factor(n)))
    for p,e in factor(g):
        fs[p]-=2*e
    assert all(e>=0 for e in fs.values())
    return dict(fs)


def final_pairs(A,B,num_terms,den_terms,first,stats):
    g=gcd(A,B)
    A//=g
    B//=g
    c=B-A
    if c<=0:
        return set()
    # d=c*y-A must be positive; d<=sqrt(A*B) when y<=z.
    ab=A*B
    hi=isqrt(ab)
    low_y=max(first,A//c+1)
    low_y += 1-low_y%2
    lo=c*low_y-A
    width=max(0,(hi-lo)//(2*c)+1)
    if width==0:
        return set()
    # Exactly two equivalent ways of searching this divisor window. The
    # crossover changes running time only. Neither branch truncates candidates.
    if width<=128:
        ds=(d for d in range(lo,hi+1,2*c) if ab%d==0)
        stats['divisor_congruences_tested']+=width
    else:
        fs=reduced_product_factors(num_terms,den_terms,g)
        assert prod(p**e for p,e in fs.items())==ab
        ds=divisors_le(fs,hi)
        stats['factored_divisors_tested']+=len(ds)
    out=set()
    for d in ds:
        y,rem=divmod(d+A,c)
        if rem or y<first or y%2==0:
            continue
        z,rem=divmod(ab//d+A,c)
        if rem==0 and y<z and z%2:
            out.add((y,z))
    return out


def divisor_search(A,B,num_terms,den_terms,r,first,stats):
    if r==0:
        return {()} if A==B else set()
    if A>=B:
        return set()
    if r==1:
        d=B-A
        return {(A//d,)} if A%d==0 and A//d>=first and (A//d)%2 else set()
    if r==2:
        return final_pairs(A,B,num_terms,den_terms,first,stats)
    # Complement-product inequality independent of the r-th-root bound.
    top=r*B//(B-A)-1
    out=set()
    for x in range(first,top+1,2):
        tails=divisor_search(A*(x+1),B*x,num_terms+(x+1,),den_terms+(x,),r-1,x+2,stats)
        out.update((x,)+ys for ys in tails)
    return out


def check_atoms(a,seed,W,atoms):
    fixed={p:e for p,e in seed.items() if p not in W}
    residual={}
    for x in atoms:
        fs=factor(x)
        if len(fs)!=1:
            return None,'not_a_prime_power'
        p,e=fs[0]
        if p in residual or p in fixed:
            return None,'base_used_twice'
        if e<=seed.get(p,0):
            return None,'seed_exponent_not_increased'
        residual[p]=e
    if set(residual).intersection(seed)!=set(W):
        return None,'wrong_seed_overlap'
    fs={2:a,**fixed,**residual}
    n=prod(p**e for p,e in fs.items())
    F=2**a+1
    T,rem=divmod(n,2**a*F)
    assert rem==0 and v2(n)==a
    assert T==prod(p**(e-seed.get(p,0)) for p,e in residual.items())
    assert set(dict(factor(T)))==set(residual)
    assert prod(p**e+1 for p,e in fs.items())==2*n
    return {'N':n,'a':a,'T':T,'residual_rank':len(residual),'residual_bases':sorted(residual),
            'factorization':sorted(fs.items())},'accepted'


def v2(n):
    return (n&-n).bit_length()-1


def run(max_a=75):
    if max_a<0:
        raise ValueError('max-a must be nonnegative')
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    stats=Counter()
    reasons=[Counter() for _ in range(5)]
    found={}
    seeds={}
    per_exponent=[]
    for a in range(1,max_a+1):
        F=2**a+1
        seed=dict(factor(F))
        assert prod(p**e for p,e in seed.items())==F
        seeds[a]=list(seed.items())
        row={'a':a,'overlaps':0,'cases_by_rank':[0]*5,'odd_tuples_by_rank':[0]*5,
             'solutions_by_rank':[0]*5}
        for w in range(min(len(seed),4)+1):
            for W in combinations(seed,w):
                row['overlaps']+=1
                # W are exactly the seed primes that receive MORE than their seed exponent.
                num=tuple(p**e if p in W else p**e+1 for p,e in seed.items())
                den=(2**(a+1),)
                A=prod(num);B=den[0]
                for r in range(w,5):
                    row['cases_by_rank'][r]+=1
                    odd=exact_roots(A,B,r,3,stats)
                    alt=divisor_search(A,B,num,den,r,3,stats)
                    assert odd==alt,(a,W,r,odd^alt)
                    row['odd_tuples_by_rank'][r]+=len(odd)
                    for xs in sorted(odd):
                        assert len(xs)==r and list(xs)==sorted(set(xs)) and all(x>=3 and x%2 for x in xs)
                        assert A*prod(x+1 for x in xs)==B*prod(xs)
                        stats['largest_unfiltered_atom']=max(stats['largest_unfiltered_atom'],max(xs,default=0))
                        sol,reason=check_atoms(a,seed,W,xs)
                        reasons[r][reason]+=1
                        if sol:
                            assert sol['N'] not in found
                            found[sol['N']]=sol
                            row['solutions_by_rank'][r]+=1
        per_exponent.append(row)
    def totals(field):
        return [sum(row[field][r] for row in per_exponent) for r in range(5)]
    report={'binary_exponent_range':[0,max_a],'rank_range':[0,4],
            'solutions':[found[n] for n in sorted(found)],
            'solutions_by_rank':totals('solutions_by_rank'),
            'seed_overlap_partitions':sum(row['overlaps'] for row in per_exponent),
            'cases_by_rank':totals('cases_by_rank'),'integral_tuples_by_rank':totals('odd_tuples_by_rank'),
            'outcomes_by_rank':[dict(sorted(c.items())) for c in reasons],
            'search_stats':dict(sorted(stats.items())),'per_exponent':per_exponent}
    return report,seeds


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--max-a',type=int,default=75)
    parser.add_argument('--out-dir',type=Path,default=Path(__file__).resolve().parent)
    args=parser.parse_args()
    report,seeds=run(args.max_a)
    args.out_dir.mkdir(parents=True,exist_ok=True)
    for name,obj in [('classification',report),('seeds',seeds),('prime-certificates',certificates)]:
        (args.out_dir/(name+'.json')).write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('per_exponent','outcomes_by_rank')},indent=2))

"""Independent meet-in-the-middle audit of trimmed reciprocal mass, not N enumeration."""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import isqrt, prod
import json


LIMIT = 3500
PRIMES = [p for p in range(3, LIMIT+1, 2)
          if all(p % d for d in range(2, isqrt(p)+1))]


@cache
def odd_support(n):
    n //= n & -n
    factors = set()
    for p in PRIMES:
        if p*p > n:
            break
        while n % p == 0:
            factors.add(p)
            n //= p
    if n > 1:
        factors.add(n)
    return frozenset(factors)


@cache
def first_minus(p):
    """First h with 2^h = -1 mod p, or zero if the orbit returns to 1 first."""
    value = 1
    for h in range(1, p):
        value = 2*value % p
        if value == p-1:
            return h
        if value == 1:
            return 0
    raise AssertionError(p)


@cache
def short_atoms(L):
    atoms = []
    for p in PRIMES:
        x = p
        while x <= L:
            h = first_minus(p)
            # scale = 2^v2(a), or zero if incompatible with any seed.
            scale = h & -h
            binary = (x+1) & -(x+1)
            atoms.append((x, p, scale, binary, odd_support(x+1)))
            x *= p
    return atoms


def geometric_tail(H, cutoff):
    """Sum 1/u directly over H-smooth u > cutoff by geometric slices."""
    if not H:
        return Q(int(cutoff < 1))
    p, *rest = H
    total = Q(0)
    power = 1
    while power <= cutoff:
        total += geometric_tail(rest, cutoff//power)/power
        power *= p
    rest_sum = prod((Q(q, q-1) for q in rest), start=Q(1))
    return total + Q(p, power*(p-1))*rest_sum


def split_groups(groups):
    sides = [[], []]
    sizes = [1, 1]
    for group in sorted(groups, key=len, reverse=True):
        i = int(sizes[1] < sizes[0])
        sides[i].append(group)
        sizes[i] *= 1+len(group)
    return sides


def selections(groups):
    """A selection stores index, product of successors, and choices of full atoms."""
    for choices in product(*[(0, *group) for group in groups]):
        chosen = tuple(x for x in choices if x)
        numerator = prod(x+1 for x in chosen)
        yield Q(numerator, prod(chosen)), numerator, chosen


def fitting_heads(H, scale, ext, core, M, best, use_caps):
    # Each half is made independently; recover all possible products by ordered joins.
    left_groups, right_groups = split_groups(ext.values())
    left = list(selections(left_groups))
    right = sorted(selections(right_groups))
    right_masses = [m for m, _, _ in right]
    for sel in product(*[(0, *core[p]) for p in H]):
        # Check caps using divisibility of the PRODUCT of selected successors.
        # If p^e is known and the seed is forced, forbid p^e; otherwise forbid p^(e+1).
        forbidden = []
        if use_caps:
            if any(x == p and first_minus(p) == scale != 0 for p,x in zip(H,sel)):
                continue
            for p,x in zip(H, sel):
                if x:
                    forced = first_minus(p) == scale and scale != 0
                    forbidden.append(x if forced else p*x)
        chosen = tuple(x for x in sel if x)
        base_num = prod(x+1 for x in chosen)
        if any(base_num % f == 0 for f in forbidden):
            continue
        base_mass = Q(base_num, prod(chosen))
        for half_mass, half_num, half_rows in left:
            numerator = base_num*half_num
            if any(numerator % f == 0 for f in forbidden):
                continue
            mass = base_mass*half_mass
            # Strict H_total < 2. Inspect the other half in descending mass.
            i = bisect_left(right_masses, 2/mass) - 1
            while i >= 0:
                m2, num2, rows2 = right[i]
                endpoint = mass*m2*M
                if endpoint <= best[0]:
                    break
                if all(numerator*num2 % f != 0 for f in forbidden):
                    best = (endpoint, H, scale, tuple(sorted(chosen+half_rows+rows2)))
                    break
                i -= 1
    return best


def triples(D, a):
    # D1 >= c, D2 > 1/1200. Under D3 <= D they imply q <= 2/(c-D)
    # and r < 1/(1/1200-D), independently of any hard-coded prime list.
    c = (1-Q(7,2**a))/17
    q_bound = 2/(c-D)
    r_bound = 1/(Q(1,1200)-D)
    assert max(q_bound,r_bound) < LIMIT
    for p,q in combinations([l for l in PRIMES if l <= q_bound], 2):
        for r in PRIMES:
            if r >= r_bound:
                break
            if q < r and Q(1,q)+Q(1,r)+D >= c:
                yield (p,q,r)


def run(L, R, a, rank):
    D = Q(1,R)
    c = (1-Q(7,2**a))/17
    assert L+1 < R
    if rank == 2:
        bound = 1/(c-D)
        assert bound < LIMIT
        candidates = combinations([l for l in PRIMES if l <= bound], 2)
    else:
        candidates = triples(D,a)
    count = classes = head_count = 0
    best = (Q(0), (), 0, ())
    for H in candidates:
        count += 1
        keys = set(H)
        core = {p:[] for p in H}
        ext = defaultdict(lambda:defaultdict(list))
        for x,p,s,b,support in short_atoms(L):
            if support <= keys:
                if p in keys:
                    core[p].append(x)
                elif s and b in (2,4):
                    ext[s][p].append(x)
        U = sum((geometric_tail(H,(L+1)//b)/b for b in (2,4)), start=Q(0))
        G = Q(3,4)*prod(Q(p,p-1) for p in H)
        V = G*D/(1-D)
        assert 0 <= U < 1 and 0 < V < 1
        M = (1+Q(1,2**a))*(1+Q(1,L))**rank/((1-D)*(1-U)*(1-V))
        for s,rows in [(0,{}),*ext.items()]:
            classes += 1
            head_count += prod(1+len(choices) for choices in (core|rows).values())
            best = fitting_heads(H,s,rows,core,M,best,rank == 3)
    assert best[0] < 2, best
    return dict(L=L,R=R,a=a,distinguished=rank,candidates=count,cases=classes,
                raw_selections=head_count,largest_endpoint=str(best[0]),bases=best[1],
                binary_exponent_valuation=(best[2].bit_length()-1 if best[2] else None),
                head=best[3],head_mass=str(prod((Q(x+1,x) for x in best[3]),start=Q(1))))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps([run(1000,1200,24,2), run(3500,4096,24,3)], indent=2))

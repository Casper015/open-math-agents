"""Exact upper bounds for the unitary abundancy of an integer prime to 3.

Every operation in an upper bound rounds up. No floating point or
external packages. Run with python3 verify_three_free.py.
"""
from itertools import product
from math import isqrt, prod

SCALE = 10**21
LIMIT = 400_000
EVEN_PRIMES = (5, 11)
SIMPLE_CANDIDATES = (7, 13, 19, 31, 37, 43, 61)


def ceil_div(a, b):
    return (a + b - 1) // b


def multiply(x, y):
    return ceil_div(x * y, SCALE)


def include_ratio(x, num, den):
    return ceil_div(x * num, den)


def primes_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return [i for i in range(5, n + 1) if sieve[i]]


def v2(n):
    return (n & -n).bit_length() - 1


primes = primes_to(LIMIT)
eligible = [p for p in primes if p % 3 == 1]
# All absent or nonsimple primes are allowed their squared-power factor.
# The infinite tail is bounded by the telescoping product over ALL integers.
base = include_ratio(SCALE, LIMIT + 1, LIMIT)
for p in primes:
    base = include_ratio(base, p*p + 1, p*p)

# Establish a >= 32 directly from the 2-adic budget, hence at most a+1
# simple components. The upgrade U(p) = p(p+1)/(p*p+1) decreases for p>=3.
for a in range(2, 32, 2):
    bound = include_ratio(base, (1 << a) + 1, 1 << a)
    for p in eligible[:a+1]:
        bound = include_ratio(bound, p*(p+1), p*p+1)
    assert bound < 2*SCALE, (a, bound)

base = include_ratio(base, 2**32 + 1, 2**32)


def certificate(H, budget, weighted):
    # U(p) <= 1+1/H for p>=H. For p<H, sort each positive residual gain
    # after division by (1+1/H)^weight. Ceiling preserves the upper bound.
    ranked = []
    for p in eligible:
        if p >= H:
            break
        weight = v2(p + 1) if weighted else 1
        num = p*(p+1) * H**weight
        den = (p*p+1) * (H+1)**weight
        if num > den:
            ranked.append((ceil_div(SCALE*num, den), p))
    ranked.sort(reverse=True)
    toll = SCALE
    for _ in range(budget):
        toll = include_ratio(toll, H+1, H)
    worst = 0
    cases = 0
    for even_exp in product((2, 4, 6), repeat=len(EVEN_PRIMES)):
        # Label 2 represents exponent 0 or 2. Label 6 represents >=6.
        start = multiply(base, toll)
        for q, e in zip(EVEN_PRIMES, even_exp):
            start = include_ratio(start, (q**e + 1)*q**2, q**e*(q**2+1))
        for flags in product((False, True), repeat=len(SIMPLE_CANDIDATES)):
            caps = {q:e for q,e in zip(EVEN_PRIMES,even_exp) if e < 6}
            caps.update({q:1 for q,on in zip(SIMPLE_CANDIDATES,flags) if on})
            omit = {q for q,on in zip(SIMPLE_CANDIDATES,flags) if not on}
            bound = start
            for gain, p in ranked:
                if p in omit:
                    continue
                # Partition the eligible primes into disjoint budget buckets.
                # A prime consuming several budgets is charged to its first only.
                q = next((q for q in caps if (p + 1) % q == 0), None)
                if q is not None:
                    if caps[q] == 0:
                        continue
                    caps[q] -= 1
                bound = multiply(bound, gain)
            worst = max(worst, bound)
            cases += 1
    assert cases == 1152
    assert worst < 2*SCALE, (H, budget, worst, SCALE)
    print(f'H={H}, budget={budget}, weighted={weighted}, cases={cases}, '
          f'max upper numerator={worst}, denominator={SCALE}')


if __name__ == '__main__':
    # If t<=2038 or a<=3454, respectively, the corresponding bound is <2.
    certificate(58_000, 2038, False)
    certificate(106_000, 3455, True)
    # With t>=2039, a>=3456, obtain a plain size bound without logarithms.
    nmin = (1 << 3456) * prod(eligible[:2039])
    k = (nmin.bit_length() * 301) // 1000
    while 10**(k+1) <= nmin:
        k += 1
    while 10**k > nmin:
        k -= 1
    print(f'2^3456 times first 2039 eligible primes exceeds 10^{k}')

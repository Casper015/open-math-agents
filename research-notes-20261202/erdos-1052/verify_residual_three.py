"""Replay the residual-support classification in ResidualThree.md with exact integers and rationals."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod


@lru_cache(None)
def factors(n):
    assert n > 0
    answer = {}
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            answer[divisor] = answer.get(divisor, 0) + 1
            n //= divisor
        divisor += 1 if divisor == 2 else 2
    if n > 1:
        answer[n] = 1
    return answer


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def order_class(prime):
    order = prime - 1
    for q in factors(order):
        while order % q == 0 and pow(2, order // q, prime) == 1:
            order //= q
    return v2(order) - 1


def head_envelope(p, q, limit):
    weights = {}
    residual_options = {}
    small_sum = 0
    for component in range(1, limit + 1, 2):
        successor = component + 1
        b = v2(successor)
        smooth = set(factors(successor)) <= {2, p, q}
        if b in (1, 2) and smooth:
            small_sum += Fraction(1, successor)
        fac = factors(component)
        if len(fac) != 1 or not smooth:
            continue
        base = next(iter(fac))
        multiplier = Fraction(successor, component)
        if base in (p, q):
            residual_options.setdefault(base, []).append(multiplier)
        elif b in (1, 2):
            t = order_class(base)
            if t >= 0:
                weights.setdefault(t, {}).setdefault(base, []).append(multiplier)

    tail = Fraction(3, 4) * Fraction(p, p - 1) * Fraction(q, q - 1) - small_sum
    assert 0 <= tail < 1
    delta = Fraction(1, 1200)
    other_tail = Fraction(3, 4) * Fraction(p, p - 1) * Fraction(q, q - 1) * delta / (1 - delta)
    assert other_tail < 1
    multiplier = ((1 + Fraction(1, 2**12)) * (1 + Fraction(1, limit))**2
                  / ((1 - delta) * (1 - tail) * (1 - other_tail)))
    largest = Fraction(0)
    tested = 0
    for groups in [*weights.values(), {}]:
        possible = {Fraction(1)}
        for options in (groups | residual_options).values():
            # The seed condition is common to every external base. Within its
            # group a base can occur with at most one full prime-power exponent.
            possible |= {m * f for m in possible for f in options if m * f < 2}
        tested += len(possible)
        largest = max(largest, max(possible) * multiplier)
    return largest, tested


def check_envelopes():
    small = [p for p in range(3, 35, 2) if factors(p) == {p: 1}]
    assert 17 * 2 * 2**8 < 35 * (2**8 - 7)
    assert Fraction(1, 17) * (1 - Fraction(7, 2**12)) - Fraction(1, 1200) > Fraction(1, 18)
    assert max(Fraction(192, 115), Fraction(4, 3) * Fraction(26, 25) * Fraction(16, 13),
               Fraction(256, 147)) <= Fraction(7, 4)
    largest = Fraction(0)
    states = 0
    for p, q in combinations(small, 2):
        bound, count = head_envelope(p, q, 1000)
        states += count
        largest = max(bound, largest)
        assert bound < 2, (p, q, bound)
    big_cost = max(v2(p + 1) for p in range(3, 1200, 2) if factors(p) == {p: 1})
    small_cost = max(v2(p + 1) + v2(q + 1) for p, q in combinations(small, 2))
    assert (big_cost, small_cost) == (7, 8)
    return states, largest


def odd_components(ratio, count, minimum):
    """Enumerate sorted distinct odd integers with the specified abundancy product."""
    if count == 0:
        if ratio == 1:
            yield ()
        return
    if ratio <= 1:
        return
    if count == 1:
        atom = 1 / (ratio - 1)
        if atom.denominator == 1 and atom >= minimum and atom.numerator % 2:
            yield (atom.numerator,)
        return
    x = minimum
    while ratio.numerator * x**count <= ratio.denominator * (x + 1)**count:
        remaining = ratio * Fraction(x, x + 1)
        for rest in odd_components(remaining, count - 1, x + 2):
            yield (x, *rest)
        x += 2


def classify(maximum_exponent=31, maximum_rank=3):
    hits = {}
    partitions = 0
    tuples = 0
    for a in range(1, maximum_exponent + 1):
        seed = 2**a + 1
        seed_factors = factors(seed)
        for rank in range(maximum_rank + 1):
            for size in range(min(rank, len(seed_factors)) + 1):
                for overlap in combinations(seed_factors, size):
                    partitions += 1
                    fixed = {p: e for p, e in seed_factors.items() if p not in overlap}
                    coeff = prod(p**seed_factors[p] for p in overlap) * prod(p**e + 1 for p, e in fixed.items())
                    ratio = Fraction(2**(a + 1), coeff)
                    for atoms in odd_components(ratio, rank, 3):
                        tuples += 1
                        bases = dict(fixed)
                        residual = set()
                        for atom in atoms:
                            factorization = factors(atom)
                            if len(factorization) != 1:
                                break
                            p, e = next(iter(factorization.items()))
                            if p in bases or e <= seed_factors.get(p, 0):
                                break
                            bases[p] = e
                            residual.add(p)
                        else:
                            if residual.intersection(seed_factors) != set(overlap):
                                continue
                            odd = prod(p**e for p, e in bases.items())
                            n = 2**a * odd
                            assert odd % seed == 0 and set(factors(odd // seed)) == residual
                            assert seed * prod(p**e + 1 for p, e in bases.items()) == 2*n
                            hits[n] = odd // seed
    assert hits == {6: 1, 60: 3, 90: 15, 87360: 21}
    return partitions, tuples, dict(sorted(hits.items()))


if __name__ == "__main__":
    states, ceiling = check_envelopes()
    partitions, tuples, hits = classify()
    print(f"45 prime pairs, {states} head products across all order classes")
    print(f"largest certified abundance ceiling = {ceiling} < 2")
    print(f"{partitions} assignments of residual rank and overlap, {tuples} integral tuples")
    print(f"solutions and residuals: {hits}")

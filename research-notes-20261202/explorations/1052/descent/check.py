"""Exact single-atom contractions and simultaneous contractions of the known examples."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod


SEEDS = [
    {2: 1, 3: 1},
    {2: 2, 3: 1, 5: 1},
    {2: 1, 3: 2, 5: 1},
    {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
    {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1, 79: 1,
     109: 1, 157: 1, 313: 1},
]


def atoms(factors):
    return {p: p**e for p, e in factors.items() if e}


def index(block):
    return Fraction(prod(x+1 for x in block), prod(block))


def single_parents(factors):
    powers = atoms(factors)
    n = prod(powers.values())
    parents = []
    for size in range(2, len(powers)+1):
        for group in combinations(powers, size):
            block = [powers[p] for p in group]
            ratio = index(block)
            old = ratio.denominator
            if old == 1 or ratio.numerator != old+1:
                continue
            if not any(old == p**e for p in group for e in range(1, factors[p])):
                continue
            parents.append((n//prod(block)*old, old, sorted(block)))
    return sorted(parents)


def simultaneous_parents(factors):
    n = prod(atoms(factors).values())
    parents = []
    for exps in product(*(range(e+1) for e in factors.values())):
        powers = atoms(dict(zip(factors, exps)))
        m = prod(powers.values())
        if m < n and index(powers.values()) == 2:
            parents.append(m)
    return sorted(parents)


def check_graph(factors):
    powers = atoms(factors)
    vertices = set(powers)
    odd = vertices - {2}
    exps = {}
    for p, x in powers.items():
        y = x+1
        for q in vertices:
            v = 0
            while y % q == 0:
                y //= q
                v += 1
            exps[p,q] = v
        assert y == 1
    seen = {2}
    while True:
        more = {q for p in seen for q in vertices if exps[p,q]}
        if more <= seen:
            break
        seen |= more
    assert seen == vertices
    for size in range(1,len(odd)+1):
        for vals in combinations(sorted(odd),size):
            block = set(vals)
            incoming = prod(q**exps[p,q] for p in vertices-block for q in block)
            outgoing = prod(q**exps[p,q] for p in block for q in odd-block)
            b = sum(exps[p,2] for p in block)
            assert gcd(incoming, 2*outgoing) == 1
            assert index([powers[p] for p in block]) == Fraction(2**b*outgoing,incoming)
            assert 2**(b-1)*outgoing < incoming < 2**b*outgoing
            if block == {313,157}:
                assert (incoming, outgoing, b) == (313,79,2)


def main():
    values = [prod(atoms(seed).values()) for seed in SEEDS]
    immediate = [[], [6], [6], [6,60], [6]]
    collective = [[], [6], [6], [6,60], [6,60,87360]]
    for seed, n, expected_one, expected_many in zip(SEEDS,values,immediate,collective):
        assert index(atoms(seed).values()) == 2
        check_graph(seed)
        one = single_parents(seed)
        many = simultaneous_parents(seed)
        print(n, "single-atom parents:", one, "all proper unitary-perfect divisors:", many)
        assert [m for m, _, _ in one] == expected_one
        assert many == expected_many
    assert index([25,49,13]) == Fraction(8,7)


if __name__ == "__main__":
    main()

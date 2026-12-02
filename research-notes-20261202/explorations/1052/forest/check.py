"""Exact arithmetic controls for seed support and the simple-prime forest."""

from fractions import Fraction
from math import gcd, prod


def supported_part(n, modulus):
    """Largest divisor of n with all prime factors dividing modulus."""
    left = n
    while (common := gcd(left, modulus)) > 1:
        left //= common
    return n // left


def check_seeds():
    cases = 0
    for h in range(1, 129):
        period = 4**h - 1
        for a in range(1, 513):
            d = gcd(a, h)
            k = a // d
            base = 2**d + 1
            actual = supported_part(2**a + 1, period)
            if k % 2:
                assert actual == base * supported_part(k, base)
                assert (base * k) % actual == 0
            else:
                assert actual == 1
            cases += 1
    print("seed support:", cases, "maximal supported divisors checked")


def check_forest(a, powers):
    simple = {p for p, e in powers.items() if e == 1}
    repeated = set(powers) - simple
    seed = 2**a + 1
    assert seed * prod(p**e + 1 for p, e in powers.items()) == (
        2**(a+1) * prod(p**e for p, e in powers.items()))
    children = {p: {q for q in simple if (p+1) % q == 0} for p in simple}
    roots = {q for q in simple if not any(q in targets for targets in children.values())}
    leaves = {p for p in simple if not children[p]}
    assert all(sum(q in targets for targets in children.values()) <= 1 for q in simple)
    assert all(q < p for p, targets in children.items() for q in targets)
    assert roots == {q for q in simple if seed % q == 0 or
                     any((r**powers[r]+1) % q == 0 for r in repeated)}

    # All antichains in the five small examples.
    desc = {}
    for p in sorted(simple):
        desc[p] = {p}.union(*(desc[q] for q in children[p]))
    ordered = sorted(simple)
    checked = 0
    for mask in range(1 << len(ordered)):
        front = {p for i, p in enumerate(ordered) if mask & (1 << i)}
        if any(len(desc[p] & front) != 1 for p in front):
            continue
        vertices = set().union(*(desc[p] for p in front))
        terminal = leaves & vertices
        rho = prod(Fraction(p+1, p) for p in vertices)
        leaf_factor = prod(Fraction(p+1, p-1) for p in terminal)
        root_factor = prod(Fraction(p-1, p) for p in front)
        branch_factor = prod(Fraction(min(children[p]), min(children[p])+1)
                             for p in vertices if len(children[p]) >= 2)
        assert rho <= leaf_factor * root_factor * branch_factor
        checked += 1
    return checked


if __name__ == "__main__":
    check_seeds()
    cases = [(1, {3: 1}), (2, {3: 1, 5: 1}), (1, {3: 2, 5: 1}),
             (6, {3: 1, 5: 1, 7: 1, 13: 1}),
             (18, {3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1,
                   79: 1, 109: 1, 157: 1, 313: 1})]
    print("simple-prime forest:", [check_forest(*case) for case in cases],
          "antichains checked in the five examples")
    # A branching forest for the local inequality (no unitary-perfection claim).
    assert 41+1 == 2*3*7
    assert Fraction(42, 40) * Fraction(2, 3) <= Fraction(3, 4)

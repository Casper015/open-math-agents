"""Verify the four-residual-prime classification. Place next to verify_residual_three.py."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from verify_residual_three import check_envelopes, classify, factors, order_class, v2


CUTOFF = 3500
TAIL = F(1, 4096)
MIN_EXPONENT = 24


def small_components(triple):
    """Return eligible external and residual components, and the smooth tail bound."""
    allowed = set(triple)
    values = [1]
    for p in triple:
        extended = []
        for u in values:
            while 2 * u <= CUTOFF + 1:
                extended.append(u)
                u *= p
        values = extended

    total = F(3, 4) * prod(F(p, p - 1) for p in triple)
    tail = total
    external = {}
    for u in values:
        for scale in (2, 4):
            x = scale * u - 1
            if x > CUTOFF:
                continue
            tail -= F(1, x + 1)
            fac = factors(x)
            if len(fac) != 1:
                continue
            base = next(iter(fac))
            t = order_class(base)
            if base not in allowed and t >= 0:
                external.setdefault(t, {}).setdefault(base, []).append(x)
    core = {}
    for p in triple:
        choices = [0]
        power = p
        while power <= CUTOFF:
            if set(factors(power + 1)) <= allowed | {2}:
                choices.append(power)
            power *= p
        core[p] = choices
    cross_tail = total * TAIL / (1 - TAIL)
    assert 0 <= tail < 1 and 0 < cross_tail < 1
    bound = ((1 + F(1, 2**MIN_EXPONENT)) * (1 + F(1, CUTOFF))**3
             / ((1 - TAIL) * (1 - tail) * (1 - cross_tail)))
    return core, external, bound


def forced_seed_prime(p, t):
    # If the order is exactly 2^(t+1), its half divides every a with v2(a)=t.
    if t < 0:
        return False
    return pow(2, 2**t, p) == p - 1


def reaches_target(core, groups, t, multiplier):
    choices = sorted(groups.values(), key=min)
    upper = [F(1)] * (len(choices) + 1)
    for i in reversed(range(len(choices))):
        x = min(choices[i])
        upper[i] = upper[i + 1] * F(x + 1, x)

    def debit(budget, x):
        supplied = factors(x + 1)
        return {p: left - supplied.get(p, 0) for p, left in budget.items()}

    def visit(index, head, budget):
        if min(budget.values(), default=0) < 0 or head >= 2:
            return False
        if head * upper[index] * multiplier < 2:
            return False
        if head * multiplier >= 2:
            return True
        if index == len(choices):
            return False
        for x in choices[index]:
            if visit(index + 1, head * F(x + 1, x), debit(budget, x)):
                return True
        return visit(index + 1, head, budget)

    for selected in product(*core.values()):
        budget = {}
        for p, x in zip(core, selected):
            if not x:
                continue
            e = factors(x)[p]
            seed = int(forced_seed_prime(p, t))
            if e <= seed:
                break
            budget[p] = e - seed
        else:
            head = F(1)
            for x in selected:
                if x:
                    head *= F(x + 1, x)
                    budget = debit(budget, x)
            if visit(0, head, budget):
                return True
    return False


def check_three_deleted():
    one_deleted = (1 - F(7, 2**MIN_EXPONENT)) / 17
    # The third prime is below 2500 because its reciprocal plus TAIL must exceed 1/1200.
    assert F(1, 2500) + TAIL < F(1, 1200)
    small_primes = [p for p in range(3, 2500, 2) if p in factors(p)]
    triples = 0
    classes = 0
    for p, q in combinations(small_primes, 2):
        if F(2, q) + TAIL < one_deleted:
            continue
        for r in small_primes:
            if r <= q:
                continue
            if F(1, r) + TAIL <= F(1, 1200):
                break
            if F(1, q) + F(1, r) + TAIL < one_deleted:
                continue
            triple = (p, q, r)
            core, external, bound = small_components(triple)
            triples += 1
            for t, groups in [*external.items(), (-1, {})]:
                classes += 1
                assert not reaches_target(core, groups, t, bound), (triple, t)
    return triples, classes


if __name__ == "__main__":
    check_envelopes()
    triples, classes = check_three_deleted()
    # For rank four, q (the second prime) is at most 51. The two larger primes are <4096.
    assert F(3, 52) < (1 - F(7, 2**MIN_EXPONENT)) / 17
    low = sorted((v2(p + 1) for p in range(3, 52, 2) if p in factors(p)), reverse=True)
    all_costs = sorted((v2(p + 1) for p in range(3, 4096, 2) if p in factors(p)), reverse=True)
    assert low[:2] == [5, 4] and all_costs[:2] == [9, 8]
    cutoff = 2 * (sum(low[:2]) + sum(all_costs[:2])) + 1
    assert cutoff == 53
    partitions, tuples, survivors = classify(cutoff, 4)
    print(f"{triples} residual triples and {classes} order classes checked")
    print(f"a <= {cutoff}, {partitions} rank and overlap assignments, {tuples} integral tuples")
    print(f"solutions and residuals: {survivors}")

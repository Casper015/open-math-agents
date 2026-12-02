"""Cross-check the C++ fibres against direct arithmetic-derivative evaluation."""

from math import gcd, prod
from pathlib import Path
import re

from dense import prime_list


def first_failure(n, t, ps):
    for p in ps:
        if not t:
            return None
        t, b = divmod(t, p)
        if n % p**b:
            return p, b
    assert not t
    return None


def direct_sieve(bound):
    derivative = [0] * (bound + 1)
    for p in range(2, bound + 1):
        if derivative[p]:
            continue
        pk = p
        while pk <= bound:
            for n in range(pk, bound + 1, pk):
                derivative[n] += n // p
            pk *= p
    ps = prime_list(47)
    return [n for n in range(2, bound + 1)
            if first_failure(n, derivative[n], ps) is None]


def trial_factor(n):
    factors = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        factors[n] = 1
    return factors


def positive_controls():
    recorded = []
    for n, d, t, bad in re.findall(r"hit n=(\d+) d=(\d+) T=(\d+) nonsquarefree=(\d+)",
                                   Path("trillion.log").read_text()):
        n, d, t, bad = map(int, (n, d, t, bad))
        factors = trial_factor(n)
        assert t == sum((n // p) * e for p, e in factors.items())
        encoded = 1
        left = t
        for p in prime_list(47):
            left, digit = divmod(left, p)
            encoded *= p**digit
        assert left == 0 and encoded == d and n % d == 0
        assert bad == int(any(e > 1 for e in factors.values()))
        recorded.append(n)
    assert len(recorded) == len(set(recorded)) == 11
    return sorted(recorded)


if __name__ == "__main__":
    winners = positive_controls()
    bound = 1_000_000
    assert direct_sieve(bound) == [n for n in winners if n <= bound]
    print("Direct divisor tests of all 2 <= n <= 1000000 agree.")
    print("Directly refactored all reported n > 1:", winners)
    ps = [p for p in prime_list(997) if p not in (983, 991)]
    n = 2 * prod(ps)
    t = n // 2 + sum(n // p for p in ps)
    failure = first_failure(n, t, ps=prime_list(997))
    assert failure and gcd(n, t) > 1
    print("Two-hole example 2 * 997# / (983*991):", len(str(n)), "digits,",
          "first failing prime and digit", failure)

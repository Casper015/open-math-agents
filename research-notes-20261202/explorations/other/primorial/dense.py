"""Enumerate every exponent vector for prescribed nearly full prime supports."""

import argparse
import itertools
import json
from math import isqrt, prod


def prime_list(n):
    return [p for p in range(2, n + 1)
            if all(p % t for t in range(2, isqrt(p) + 1))]


def small_tables(limit):
    first = [0] * (limit + 1)
    derivative = [0] * (limit + 1)
    largest = [1] * (limit + 1)
    for k in range(2, limit + 1):
        if not first[k]:
            first[k] = k
            for j in range(k*k, limit + 1, k):
                if not first[j]:
                    first[j] = k
        p = first[k]
        m = k // p
        derivative[k] = m + p * derivative[m]
        largest[k] = max(p, largest[m])
    return derivative, largest


def run(h, cutoff):
    ps = prime_list(cutoff)
    # S0 >= 1/p_min and p_min is at most the (h+1)st prime.
    # H < Q^h, where H is the product of the missing primes.
    kt, largest = small_tables((h+1) * ps[h] * cutoff**(h-1))
    # Track possible first four digits using only the support and the small
    # prime exponents of k. k is the excess factor n/rad(n).
    prefix = ps[:4]
    mod = prod(prefix)
    low = []
    for t in range(mod):
        support = excess = 1
        for p in prefix:
            t, digit = divmod(t, p)
            if digit:
                support *= p
                excess *= p ** (digit - 1)
        low.append((support, excess))

    full, full_deriv = 1, 0
    supports = candidates = low_pass = hits = max_n = 0
    for i, q in enumerate(ps):
        W = full
        full_deriv, full = q * full_deriv + full, q * full
        for holes in itertools.combinations(ps[:i], h):
            supports += 1
            H = prod(holes)
            if H <= q:
                continue
            R = full // H
            Hprime = sum(H // p for p in holes)
            Rp, rem = divmod(full_deriv - R * Hprime, H)
            assert not rem and Rp > 0
            bound = min(H-1, ((h+1)*W-1)//Rp)
            assert bound < len(kt)
            r0, rp0 = R % mod, Rp % mod
            allowed = [excess if R % support == 0 else 0 for support, excess in low]
            for k in range(2, bound + 1):
                if largest[k] > q or any(k % p == 0 for p in holes):
                    continue
                candidates += 1
                excess = allowed[(rp0 * k + r0 * kt[k]) % mod]
                if not excess or k % excess:
                    continue
                low_pass += 1
                t = Rp * k + R * kt[k]
                th = t
                for p in ps[:i+1]:
                    t, digit = divmod(t, p)
                    if digit and (p in holes or k % p**(digit-1)):
                        break
                    if not t:
                        hits += 1
                        print("COUNTEREXAMPLE", R*k, "derivative", th, flush=True)
                        break
            if bound >= 2:
                # Upper bound for this support, including possibly nonsmooth k.
                max_n = max(max_n, R*bound)
    return {"holes": h, "largest_prime_cutoff": cutoff, "supports": supports,
            "nonsquarefree_candidates_after_size_and_support": candidates,
            "passed_first_four_digits": low_pass, "counterexamples": hits,
            "max_digits_of_support_search_cap": len(str(max_n))}


if __name__ == "__main__":
    opts = argparse.ArgumentParser()
    opts.add_argument("holes", type=int)
    opts.add_argument("cutoff", type=int)
    args = opts.parse_args()
    print(json.dumps(run(args.holes, args.cutoff), indent=2))

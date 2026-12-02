# Erdős 1052 research notes

The question asks whether only finitely many positive integers equal the sum of their proper unitary divisors. A divisor is unitary if it is coprime to the complementary divisor. The full problem remains open. Subbarao and Warren proved finiteness for each fixed exponent of 2. A uniform upper bound on that exponent would therefore settle the question. [Problem and formal statement](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [Subbarao and Warren, 1966](https://doi.org/10.4153/CMB-1966-018-4)

## Classification with at most four residual primes

The four-prime extension yields the same four solutions and an exponent bound of 53. Its proof uses a separate budget for each selected small residual prime and a finite rational computation. [Written proof](ResidualFour.md) · [Reproducer](verify_residual_four.py)

## Classification with at most three residual primes

Writing \(a=v_2(n)\) and \(T=n/[2^a(2^a+1)]\), the written proof and exact rational computation in [ResidualThree.md](ResidualThree.md) classify all solutions with at most three distinct prime divisors of \(T\). They are 6, 60, 90 and 87360. None has exactly three. The finite computation is reproducible with [verify_residual_three.py](verify_residual_three.py). The general bound is \(a\le31\) in this family. The cloud kernel checked the external-row mass lemma and the implication from \(a\le11\) at residual rank at most two to the same explicit list. A kernel proof of the entire three-prime classification is still outstanding.

## A lower bound when 3 does not divide the number

Write a hypothetical unitary perfect number as \(N=2^a\prod p^{e_p}\), with the product over odd prime divisors. If \(3\nmid N\), two exact-arithmetic calculations give

\[
a\ge3456,\qquad \#\{p:e_p=1\}\ge2039,\qquad N>10^{9404}.
\]

The product equation \((2^a+1)\prod(p^{e_p}+1)=2N\) forces \(a\) even and every odd component \(p^{e_p}\) congruent to 1 modulo 3. Thus every prime occurring once is 1 modulo 3. Their costs \(v_2(p+1)\) sum to at most \(a+1\). For any odd prime \(q\), at most \(v_q(N)\) of those successors can be divisible by \(q\).

Give each prime \(p\ge5\) a background factor \(1+1/p^2\). Allow a prime occurring once to upgrade it by \(p(p+1)/(p^2+1)\). For \(L=400000\), the background product above \(L\) is at most \((L+1)/L\), by telescoping the larger product of \(n^2/(n^2-1)\) over all integers \(n>L\). The largest \(a+1\) allowed upgrades already rule out each even \(a<32\).

For the remaining cases give an upgrade either cost 1 or cost \(v_2(p+1)\). If the total cost is at most \(B\), charge every unit at a factor \(X=1+1/H\). The residual gain of a prime of cost \(w\) is at most the larger of 1 and \(p(p+1)/((p^2+1)X^w)\). Only primes below \(H\) have positive gain on a logarithmic scale. The replay enumerates 1,152 patterns for which small primes can supply this gain. It applies the successor capacity at 5, 11, and seven potential simple prime divisors, assigning each gain to at most one capacity. Dropping the unused simultaneous restrictions can only increase the upper bound.

| Cost | Assumed budget | Upper bound on the unitary divisor sum divided by \(N\) |
|---|---:|---:|
| 1 per prime occurring once | 2,038 | 1.999973608868390013344 |
| \(v_2(p+1)\) per prime occurring once | 3,455 | 1.999997029398548572155 |

Both bounds contradict the required ratio 2. Evenness of \(a\) yields the stated exponent bound. Multiplying \(2^{3456}\) by the first 2,039 primes congruent to 1 modulo 3 yields the size bound. The two accompanying Python files replay these comparisons independently. One rounds rational products upward with integers, and the other encloses logarithms. This part has computational verification. The question of priority beyond the literature reviewed remains open.

## Why fixed residue checks miss candidates

The Lean theorem `UnitaryLocalBalance.unbounded_local_models` constructs a counterexample to a proposed proof method. Fix an odd modulus \(M\), a binary precision \(s\ge1\), and any cutoff \(B\). There is a candidate \(N=2^a q\prod_{p\in S}p\) with \(a>B\) and distinct odd prime factors greater than \(B\). Its unitary divisor sum and \(2N\) have the same exponent of 2. Their odd quotients agree modulo \(2^s M\). Yet \(q\) divides \(N\) and does not divide its unitary divisor sum, so this candidate fails the exact equality.

Choose a prime \(q\equiv1\pmod M\) with \(3q\equiv1\pmod{2^{s+2}}\) using the Chinese remainder theorem and Dirichlet's theorem. Choose \(a\) sufficiently large and divisible by both \(\varphi(M)\) and \(q-1\). Choose \(a-1\) more primes, all greater than \(q\) and congruent to 1 modulo \(2^{s+1}Mq\). Every ordinary prime contributes one factor of 2 to its successor and \(q\) contributes two. The congruence for the odd quotients follows by treating the coprime moduli separately. At the omitted prime \(q\), the seed \(2^a+1\) and all ordinary successors are 2 modulo \(q\), while \(q+1\) is 1. This shows why a proof using congruences needs information that depends on the candidate.

The accompanying Lean file passed Lean 4.33.1. Its axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`.

## An inequality suggested by Gemini 4 Neon

For an odd integer \(x\), define \(H(x)=\sum_{p\mid x}v_p(x)/p\). This weight is completely additive. Let \(u(Q)\) be the odd part of \(Q+1\). Cancelling the factors of two in the unitary product gives the exact identity

\[
H(2^a+1)+\sum_{p\mid N,\ p\text{ odd}} H(u(p^{e_p}))=\sum_{p\mid N,\ p\text{ odd}}e_p/p.
\]

For odd \(u>1\), \(H(u)\ge1/u\), with equality exactly for prime \(u\). Only a simple Mersenne prime can have \(u(p^{e_p})=1\). This gives a lower bound on the contribution of repeated odd primes. The bound below combines Neon's identity with the 3-free estimate and a rational bound on the loss at the simple primes.

If \(3\nmid N\), write \(R=\sum_{e_p\ge2}e_p/p\). Then the written argument gives
\[
R>H(2^a+1)+5/16.
\]
If also \(a\equiv2\pmod4\), the seed has divisor 5, giving \(R>41/80\). The weighted sum can still grow with the exponents, so these estimates do not give an absolute bound on \(a\).

To check the constant, compare the lower bound on \(H(u(Q))\) to \(\log(1+1/Q)\). Repeated components contribute at least their log term because \(1/u(Q)\ge2/(Q+1)>\log(1+1/Q)\). At a simple non-Mersenne prime the net contribution is \(1/u(p)-1/p\). For \(p\equiv3\pmod4\), this is at least \(1/p\). Otherwise \(p\equiv1\pmod{12}\) and its loss is at most \(2/(p(p+1))\). Summing at 13 and then majorizing the remaining terms by the telescoping series \(\sum_{j\ge2}2/((12j-10)(12j+2))\) gives loss at most \(2/(13\cdot14)+1/84\).

For a simple Mersenne prime, the loss is \(1/p+\log(1+1/p)\). Its exponent in \(p=2^j-1\) must be prime. \(j=2\) is excluded by \(3\nmid N\). Retain \(j=3,5,7\), discard \(9,11\) because 511 and 2047 are composite, then bound the remaining reciprocal sum by \(4/(3\cdot8191)\). A cubic Taylor upper bound for the logarithm at \(p=7\) sharpens the total. The odd log-abundancy is at least \(\log 2-2^{-32}\). The arithmetic comparison in the accompanying script has positive margin greater than \(0.00053\) over \(5/16\). These constants were checked with exact rational arithmetic.

The companion Lean file `Potential.lean` verifies the additive-weight inequality for every finite family satisfying the exact odd-product balance. Its axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. The estimates yielding \(5/16\) use the written argument and the exact-rational script.


## Five forced primes in the 139 branch

Suppose \(N\) is unitary perfect, 17 is the only odd prime whose square divides \(N\), both 5 and 139 divide \(N\), the exponent of 17 is divisible by 4, and \(v_2(N)\ge20\). Then each of **31, 61, 67, 127 and 271** divides \(N\). The factorization of 140 and the successor 6 restrict which of the other primes can supply 3, 5 and 7. The proof bounds primes of all sizes using a finite certificate for the small ones and a decreasing-chain bound for the rest.

The project checker accepted the same Lean source on macOS and on a fresh four-core Linux Instabox. The source SHA-256 is `b313606396be205279d8ee62566e19dd332ee51d75532af3e58d87f9d925d91e`. Both runs reported exactly the three allowed axioms. The file is on the [submission branch](https://github.com/Casper015/open-math-agents/tree/proofs/unitary-perfect-139-20261202).


## A finite class with two bounded counts

Let \(a=v_2(n)\) and \(F=2^a+1\). For every fixed pair of bounds \(K,J\), there are finitely many unitary perfect numbers with both properties below.

- At most \(K\) distinct odd prime divisors of \(n\) do not divide \(F\).
- Among the odd primes dividing both \(n\) and \(F\), the multiplicative order of 2 takes at most \(J\) different values. The orders themselves may be arbitrarily large in the hypotheses.

The crucial estimate groups primes by their common order \(2d\). They divide \(2^d+1\) and are 1 modulo \(2d\). A group with \(s\) distinct prime bases satisfies \(s\le d\), and its contribution \(V\) to the odd unitary abundancy satisfies \(V^d\le s+1\). Thus a group of large order contributes uniformly close to 1, while a group of bounded order can be treated as a bounded number of ordinary factors. Inducting on the number of groups yields a positive gap below 2 for the odd product. The binary factor can fill that gap only for bounded \(a\), and the known fixed-exponent finiteness theorem applies.

The cloud Lean checker accepted `OrderLayers.finite_bounded_offseed_and_orders` in `OrderFamilies.lean` and reported only `propext`, `Classical.choice` and `Quot.sound`. A general solution would still require controlling the two counts or treating the cases where at least one grows without bound.

## How much of the exponent of two comes from primes outside the seed

For a unitary perfect number \(n\), put \(a=v_2(n)\), \(F=2^a+1\) and \(e_p=v_p(n)\). Let \(B\) be the sum of \(v_2(p^{e_p}+1)\) over the odd prime divisors of \(n\) that do not divide \(F\). The cloud Lean kernel verified
\[
a\le 2B+1,\qquad B=0\implies n=6.
\]
The seed primes contribute at most two each. In particular, a prime congruent to 7 modulo 8 cannot divide \(F\), by quadratic reciprocity. With the possible exceptions of 3 and 11, every odd seed prime satisfies \(4^{v_2(p^{e_p}+1)}\le p\). The product of the distinct seed primes divides \(F\). Accounting for the two small primes gives the displayed upper bound via the exact valuation of the unitary product.

The seed contribution \(S\) also satisfies \(mS\le a\) whenever \(m\ge1\) and \(a\ge4m\,2^{4m}\). Thus, along any hypothetical sequence with \(a\to\infty\), the fraction \(B/(a+1)\) tends to 1. A uniform bound on \(B\) would suffice for global finiteness. Its size is still unrestricted. The source is `OffseedCost.lean`; the axiom audit of the displayed results lists only `propext`, `Classical.choice` and `Quot.sound`.

## Three exclusions for the exponent of 5

Suppose 5 is the only odd prime whose square divides a unitary perfect number \(n\), and \(e=v_5(n)\) is odd. Then \(907^2\nmid e\), \(937^2\nmid e\) and \(2269\nmid e\). These are restrictions on the exponent itself. The cloud Lean kernel verified all three in `RepeatedFiveFast.lean` with the same three axioms.

## The largest odd prime outside the seed

Let \(P\) be the largest odd prime divisor of \(n\) that does not divide \(2^a+1\), taking \(P=0\) if there is none. For each integer \(m\ge1\), there is a threshold \(A_m\) such that every unitary perfect \(n\) with \(a\ge A_m\) satisfies \(P\ge ma\). In particular, \(P/a\) tends to infinity along every hypothetical sequence for which \(a\) tends to infinity.

The proof gives the finite inequality \(B\le b\pi(P)+\lfloor (P+1)/2^b\rfloor\) for each nonnegative integer \(b\). The first \(b\) units of valuation cost at each prime contribute at most \(b\pi(P)\). Among primes with greater cost, the integers \((p+1)/2^b\) are distinct and at most \((P+1)/2^b\); the valuation of the corresponding factorial bounds their remaining cost. Using \(\pi(P)=o(P)\), then taking \(b\) large, gives \(B=o(P)\). Combined with \(a\le2B+1\), this proves the claim. The pinned cloud Lean kernel verified `SeedCost.offseed_max_growth` in `OffseedMax.lean` with the three standard axioms.

For every fixed \(K\), the set of unitary perfect numbers satisfying \(P\le K a\) is finite. Taking the growth theorem at \(K+1\) bounds \(a\) on this class, then fixed-exponent finiteness applies. The cloud kernel also checked this corollary, `SeedCost.finite_offseed_max_linear`.

For the same family, one can replace the order count by the number of odd divisors of \(a\). If \(p\mid 2^a+1\) is an odd prime of order \(2d\), then \(a=dk\) for some odd divisor \(k\) of \(a\). Thus there are no more distinct half-orders than odd divisors of \(a\). The cloud-checked `OddDivisors.lean` gives finiteness for fixed bounds on the off-seed prime count and on the number of divisors of the odd part of \(a\). The relevant declarations passed the standard axiom audit. This order-count criterion also follows from earlier shared-row reductions.

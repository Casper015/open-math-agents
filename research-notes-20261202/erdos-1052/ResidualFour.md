# Four residual prime factors

Let \(n\) be unitary perfect, \(a=v_2(n)\), and \(R\) the set of prime divisors of \(T=n/[2^a(2^a+1)]\). The only solutions with \(|R|\le4\) are **6, 60, 90 and 87360**. In particular \(|R|=3\) and \(|R|=4\) are both impossible. The argument below extends [the three-prime classification](ResidualThree.md). The four-prime result has a written proof and a rational-arithmetic certificate. Its complete derivation has not been formalized in Lean.

## The mass remaining after deleting three primes

Suppose \(a\ge24\) and \(|R|\ge3\). Fix the three smallest members \(p<q<r\). We show that the reciprocal sum of all remaining members is greater than \(1/4096\). Assume it is at most \(D=1/4096\). Each remaining prime is at least 4096. Set \(c=(1-7/2^{24})/17\). The one- and two-prime deletion bounds proved in [ResidualThree.md](ResidualThree.md) give
\[
 2/q+D\ge c,\qquad 1/r+D>1/1200,\qquad 1/q+1/r+D\ge c.
\]
In particular \(r<2500\). Exactly 4,172 triples satisfy these necessary conditions.

For a given triple take \(L=3500\). The possible external successors supported only on 2 and the triple are \(y=2^b p^i q^j r^k\), where \(b=1,2\) and the other exponents are nonnegative. Their full reciprocal sum is \(G=(3/4)\prod_{s\in\{p,q,r\}}(1-1/s)^{-1}\). Subtract the reciprocal weights of every such \(y\le L+1\) to obtain the upper-tail weight \(U\). External successors containing a further prime have reciprocal sum at most \(V=GD/(1-D)\). This follows by taking the product of the corresponding geometric series and using \(\prod(1-1/s)\ge1-\sum1/s\) on the remaining primes.

Group the small external prime powers \(X=\ell^e\le L\) by base and by the common value \(t=v_2(a)=v_2(\operatorname{ord}_\ell(2))-1\). For the three residual bases allow either omission or any single small power whose successor is supported on 2 and the triple. The largest possible omitted multiplier from each of these bases is \(1+1/L\) when representing an actual selection in which all small components are included. The remaining residual bases together have multiplier at most \(1/(1-D)\). Thus, for the actual small-row product \(h\), the full abundance is at most \(hM\), where
\[
 M=\frac{(1+2^{-24})(1+1/L)^3}{(1-D)(1-U)(1-V)} .
\]

The finite check also uses the prime valuations. If a small residual component \(s^e\) has been selected, the selected successors together consume at most \(e-v_s(2^a+1)\) copies of \(s\). Reserve one copy for the seed whenever \(2^{2^t}\equiv-1\pmod s\); since \(a/2^t\) is odd, this implies \(s\mid 2^a+1\). A selected residual exponent must exceed the reserved seed valuation. In other cases reserving zero is a valid relaxation. For the fallback class with no small external row, reserve zero. These constraints cover the contribution of the selected residual rows' successors as well.

The script explores all allowed choices of small rows. It discards a branch if the valuation budget is negative, its abundance has already reached 2, or even selecting the largest remaining factor per base and then multiplying by \(M\) gives less than 2. Across 17,996 triple and order-class combinations no feasible product has \(h<2\le hM\). This proves the asserted mass bound.

## Finite classification

If \(|R|=4\) and \(a\ge24\), the largest residual prime is therefore below 4096. The second smallest is at most 51, since \(3/q\ge c>3/52\). Among odd primes at most 51, the two greatest values of \(v_2(s+1)\) are 5 and 4, attained at 31 and 47. Among odd primes below 4096 the two greatest values are 9 and 8, attained at 3583 and 1279. Therefore \(a\le2(5+4+9+8)+1=53\) by the off-seed cost bound. The cases \(a<24\) already lie in this range, and rank at most three was bounded by 31.

For each \(1\le a\le53\) enumerate the residual rank and the subset of the seed primes it contains, using the exact decreasing bound on the least remaining component from [ResidualThree.md](ResidualThree.md). There are 1,719 rank and overlap assignments and 157 integral tuples before the prime-power checks. Direct substitution in the original product retains precisely the four solutions in the statement.

Run `python3 verify_residual_four.py` in the directory containing both verification scripts. It uses only the Python standard library and exact fractions and integers. The calculation requires no external data.

A further integer check retains all three reciprocal bounds simultaneously for four sorted primes. Maximizing the sum of the four successor valuations over those tuples gives 22, hence the sharper bound \(a\le45\). The independent enumeration above already covered the larger range through 53. The supplementary computation is saved in the research branch under `explorations/1052/residual-four/from_mass_cutoffs.py`.

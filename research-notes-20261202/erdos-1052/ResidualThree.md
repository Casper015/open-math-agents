# Unitary perfect numbers with at most three residual prime divisors

Let \(n\) be unitary perfect. Put \(a=v_2(n)\), \(F=2^a+1\), \(T=n/(2^a F)\), and let \(R\) be the set of prime divisors of \(T\). Then
\[
 |R|\le3\quad\Longleftrightarrow\quad n\in\{6,60,90,87360\}.
\]
The corresponding values of \(T\) are \(1,3,15,21\). In particular, no unitary perfect number has exactly three distinct prime factors in \(T\). The fifth known unitary perfect number has eight. This result places no initial upper bound on the primes or exponents. The proof combines inequalities with the exact integer and rational computation in `verify_residual_three.py`. The full classification has not been kernel-checked in Lean.

## Product identity

Unitary perfection gives \((2^a+1)\prod_x(Q_x+1)=2n\), where \(x\) ranges over odd prime divisors and \(Q_x=x^{v_x(n)}\). Every unitary perfect number is even. Write \(Q_x+1=2^{b_x}u_x\) with \(u_x\) odd. Taking odd parts gives \(T=\prod_x u_x\), so every prime factor of every \(u_x\) belongs to \(R\). If \(x\notin R\), then \(x\mid F\) and \(v_x(n)=v_x(F)\). Call these rows external. For such a prime \(b_x\le2\). Indeed, an odd prime \(x\equiv7\pmod8\) cannot divide \(F\), since 2 is a quadratic residue and \(-1\) is a nonresidue modulo \(x\); the powers of each of the other three odd residue classes avoid 7 modulo 8. The related bound \(a\le2B+1\), where \(B\) sums \(b_x\) over odd \(x\nmid F\), is proved in `OffseedCost.lean`. Those bases are all in \(R\). For odd \(x\), \(b_x\le v_2(x+1)\), by factoring the odd power plus one or reducing an even power modulo 4. [R14 product and valuations](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R14.lean)

## A lower bound on residual reciprocal mass

Assume \(R\ne\varnothing\). Choose its least member \(p\), put \(H=R\setminus\{p\}\), and let \(D=\sum_{q\in H}1/q\). For \(a\ge3\),
\[
 D\ \ge\ \frac{1-7/2^a}{17}.
\]
For \(D\ge1/17\) this is immediate. Otherwise use \(\prod(1-t_i)\ge1-\sum t_i\) for nonnegative fractions with sum below 1. The total reciprocal weight \(1/(Q_x+1)\) of external rows with some prime of \(H\) in \(u_x\) is at most
\[
 (1/2+1/4)(1-1/p)^{-1}\left(\prod_{q\in H}(1-1/q)^{-1}-1\right)
 \le (9/8)D/(1-D).
\]
Different rows have different successors. Thus the product of their abundance multipliers is at most the reciprocal of one minus this bound. The residual rows with base in \(H\) have multiplier product at most \(1/(1-D)\). The Lean file `ExternalTail.lean` verifies the reciprocal-sum inequality for finite external rows.

The remaining rows, apart from the binary row, have combined multiplier at most \(7/4\). Here an external low successor is \(2^b p^i\) with \(b=1,2\).

* If \(p=3\), its own row contributes at most \(4/3\). At \(i=0\) there is no external row. At \(i=1,2\), the possible components are 5, 11, 17 and 35. The last is not a prime power. For 5, 11 or 17 to divide the seed requires \(v_2(a)\) equal to 1, 0 or 2, respectively, by their orders 4, 10 and 8. At most one occurs. The remaining reciprocals sum to at most \((3/4)\sum_{i\ge3}3^{-i}=1/24\). The bound is \((4/3)(6/5)(24/23)=192/115\).
* If \(p=5\), the exponent of 5 is even. An odd exponent would put 3 in \(T\) through its successor. Allow the external component 3, the residual multiplier \(26/25\), and all \(i\ge1\) with reciprocal sum at most \(3/16\). The bound is \((4/3)(26/25)(16/13)\).
* For \(p\ge7\), the same argument with the residual multiplier \(8/7\) and reciprocal sum at most \(1/8\) gives \(256/147\).

Each bound is below \(7/4\). Multiplication by the binary factor gives \(2\le (1+2^{-a})(7/4)/(1-17D/8)\), which implies the claim. For empty \(R\), every odd row is external with \(u_x=1\), so the only possible odd component is 3. Direct substitution gives \(n=6\).

## Removing two small primes

For \(a\ge12\) and \(|R|\ge2\), write \(p<q\) for the two least members. We prove
\[
 \delta=\sum_{r\in R\setminus\{p,q\}}1/r > 1/1200.
\]
Assume \(\delta\le1/1200\). The preceding bound gives \(1/q\ge(1-7/4096)/17-1/1200>1/18\), so \(q\le17\). The replay covers all 45 pairs of odd primes through 31. Every further residual prime is at least 1200.

Take \(L=1000\). The possible external successors free of further residual primes are the distinct numbers \(2^b p^i q^j\), with \(b=1,2\) and \(i,j\ge0\). Their total reciprocal sum is
\(G=(3/4)(1-1/p)^{-1}(1-1/q)^{-1}\). Let \(U\) be \(G\) minus the reciprocals of all such successors at most \(L+1\). It bounds the reciprocal sum of the rows in this group with component exceeding \(L\). The rows containing a further prime have reciprocal sum at most \(V=G\delta/(1-\delta)\), by the same geometric product as above. Use \(\delta_0=1/1200\) in this upper bound for \(V\).

List the odd prime powers \(X=\ell^e\le L\) whose successor has no prime factors outside \(\{2,p,q\}\). For a residual base \(\ell=p,q\) allow every such power. External rows require \(b=1,2\) and \(\ell\mid F\). Writing \(o=\operatorname{ord}_\ell(2)\), this requires even \(o\) and \(v_2(o)-1=v_2(a)\), since \(o\mid 2a\) and \(o\nmid a\). Group the options by this common value and by base. Allow at most one option per base, including the choice to omit it. This includes every possible small row. A further residual prime cannot divide a small successor because \(L+1<1200\).

For each group enumerate its possible products \(h=\prod(1+1/X)<2\). Products at least 2 already exceed the target after including the binary factor. All remaining multipliers together have upper bound
\[
 M=\frac{(1+2^{-12})(1+1/L)^2}
 {(1-\delta_0)(1-U)(1-V)}.
\]
The squared term covers large components on bases \(p,q\), and \(1/(1-\delta_0)\) covers the other residual rows. Across all pairs and order classes, 2,959 distinct products counted within their respective classes give
\[
 hM\ \le\ \frac{15476347987528428}{7742700022634375}<2.
\]
This contradicts unitary perfection and proves the mass bound. The comparison uses exact fractions.

## Bounding the exponent and exhausting the finite cases

If \(a\ge12\) and \(|R|\le3\), the one-prime estimate rules out \(|R|=1\), and the two-prime estimate rules out \(|R|=2\). For \(R=\{p,q,r\}\) with \(p<q<r\), the two-prime estimate gives \(r<1200\). The one-prime estimate gives \(2/q\ge1/q+1/r\ge(1-7/2^a)/17\), hence \(q<35\). For primes below 1200 the largest value of \(v_2(r+1)\) is 7. For two distinct odd primes below 35 the largest sum of the two valuations is 8. Thus \(a\le2(7+8)+1=31\). This bound also covers \(a<12\).

For each \(1\le a\le31\), choose the residual rank \(k\in\{0,1,2,3\}\) and its overlap \(W\subseteq\operatorname{supp}(F)\), with \(|W|\le k\). Seed bases outside \(W\) have fixed components. Put \(C=\prod_{p\in W}p^{v_p(F)}\), \(A=C\sigma^*(F/C)\) and \(B=2^{a+1}\). The remaining full components \(X_1<\cdots<X_k\) have abundance product \(B/A\). If the remaining target is \(s>1\) with \(j\) components left, the least component \(X\) satisfies \(s X^j\le(X+1)^j\). The test for successive odd \(X\) terminates because the right-to-left ratio decreases to 1. With one component left, it must equal \(1/(s-1)\).

The replay checks 495 rank and overlap assignments, yielding 32 integral tuples before the prime-power and overlap checks. It checks distinct bases, exact seed overlap and exponents, the original Euler product, and the actual quotient \(T\). Only the four numbers in the statement survive. Independent searches used direct modular orbits for the order classes and divisor enumeration for the two remaining components. The unrestricted problem still includes all larger residual ranks. This argument makes no claim of publication priority.

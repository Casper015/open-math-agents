# Complete classification in the two-residual-prime branch

**Theorem (written proof and exact finite certificate).** Let \(N\) be unitary perfect, \(a=v_2(N)\), \(F=2^a+1\), \(m=N/2^a\), and \(T=m/F\). If \(T\) has at most two distinct prime divisors, then \(N\in\{6,60,90,87360\}\). Conversely these four numbers qualify. No a priori bound on the residual primes, their exponents, their successors' binary valuations, or the orders of the seed primes is assumed. This closes the residual-support ranks zero, one and two. R14 as a whole remains open.

## Uniform cutoff

Write \(R=\operatorname{supp}(T)\). For each odd component \(Q_x=x^{v_x(N)}\) put \(b_x=v_2(Q_x+1)\) and \(u_x=(Q_x+1)/2^{b_x}\). Exact odd balance says \(T=\prod_x u_x\). Thus every \(u_x\) has all its prime divisors in \(R\). Every base \(x\notin R\) divides \(F\). By R14's `external_two_valuation`, an external row has \(b_x=1\) or 2. This follows because a seed prime is never 7 modulo 8. If \(u_x=1\), its component value is 3: the only positive odd component greater than one with \(Q_x+1\) equal to 2 or 4 is 3. Distinct odd bases give distinct component values. [Merged R14](https://github.com/lefttosolve2/open-math-agents/blob/7ce5ed01e7b1981f335f00b3f960deda6ea85c23/reductions/Erdos1052.erdos_1052.R14.lean)

Suppose \(a\ge12\) and the largest residual prime \(r\ge1024\). If it exists, denote the other residual prime by \(p\). Each external row has \(Q_x+1=2^b p^i r^j\) with \(b\in\{1,2\}\), \(i,j\ge0\), and no tuple can contribute twice. If \(p\) is absent, only \(i=0\) occurs. Its abundance factor is \((1-(2^b p^i r^j)^{-1})^{-1}\). We use \(\prod_i(1-t_i)\ge1-\sum_i t_i\) for finitely many \(0\le t_i<1\).

- For all external rows with \(j\ge1\), the sum of the corresponding \(t_i\) is at most \((1/2+1/4)(1-1/3)^{-1}/(r-1)=9/[8(r-1)]\). Thus their combined multiplier is at most \((1-9/[8(r-1)])^{-1}\).
- For \(p=3\), the sole 3-component contributes at most \(4/3\); no external row can then have \(u_x=1\). The two potential \(i=1,j=0\) rows cost fractions \(1/6,1/12\). For \(i\ge2,j=0\) the sum costs at most \((3/4)\sum_{i\ge2}3^{-i}=1/8\). The product including the residual 3 row is bounded by \((4/3)/[(5/6)(11/12)(7/8)]=768/385\).
- For \(p\ge5\), allow an external 3-component and the residual \(p\)-component, giving at most \((4/3)(6/5)\). The remaining \(j=0,i\ge1\) fractions sum to at most \((3/4)/(p-1)\le3/16\). Their combined bound including those first two rows is \(128/65<768/385\). The same bound overestimates the case without a second residual prime.

Multiplying by the binary row and the residual \(r\)-row gives
\[
 \frac{\sigma^*(N)}N\le
 \frac{768}{385}(1+2^{-12})(1+1/1024)
 \left(1-\frac9{8\cdot1023}\right)^{-1}
 =\frac{15621861}{7813120}<2.
\]
This contradiction proves that for \(a\ge12\) every residual prime is below 1024. For any such prime \(r\), \(v_2(r+1)\le7\): the only candidates with valuation at least eight are 255, 511, 767, 1023, all composite. Thus \(b_r\le7\) even for unrestricted exponents (it is 1 for even exponent, \(v_2(r+1)\) otherwise). R14's `residual_dyadic_bound` gives \(a+1\le2+3\sum_{r\in R} b_r\le44\). Hence every solution in the stated family has \(a\le43\), including the cases \(a<12\) and \(R=\varnothing\).

The new off-seed cost inequality sharpens 43 to 29: every nonseed odd base lies in R, so its total cost is at most 14 in the small-residual-prime case. The larger cutoff above is independent of the new theorem. Repeating the enumeration with cutoff 29 gives the same four numbers.

## Exhaustion without a cutoff on the unknown prime bases

For each \(1\le a\le43\), factor \(F\), and choose \(W=R\cap\operatorname{supp}(F)\) of size at most two. Every seed base outside \(W\) has its exponent fixed exactly as in \(F\). Set \(C=\prod_{p\in W}p^{v_p(F)}\) and \(G=F/C\). Let the unknown full residual components be \(X_i\) for \(i=1,\ldots,|R|\). Cancelling the known factors in exact balance gives
\[
    A\prod_i(X_i+1)=B\prod_iX_i,\qquad
    A=C\,\sigma^*(G),\quad B=2^{a+1}.
\]
Reduce \(A/B\) to lowest terms. For zero components test \(A=B\). For one component test \(X=A/(B-A)\). For two, write \(c=B-A>0\), \(X\le Y\); then
\[
  (cX-A)(cY-A)=AB,\qquad
  A/c<X\le(A+\sqrt{AB})/c,\qquad
  Y=A(X+1)/(cX-A).
\]
The lower inequality follows directly from \((cX-A)Y=A(X+1)>0\). These are exhaustive integer tests. Check that the components are odd prime powers with distinct bases outside \(G\), that their intersection with the seed support is exactly \(W\), and that each overlapping component has exponent strictly exceeding its exponent in \(F\).

The replay enumerates independently by divisors of \(AB\) and by the bounded first variable \(X\), and asserts identical candidate pairs for every partition. There are 281 partitions. Across all of them, the largest computed upper bound for the smaller unknown component is 6, so the second search tries only 137 odd first values. Before the prime-power/overlap tests there are eight integral coprime odd pairs. Every retained number is rechecked in the original Euler product and the residual definition. The surviving residuals \(T\) are respectively 1, 3, 15, and 21.

Run `python3 residual_two.py` for the full integer and rational replay. `residual-two-certificate.json` records its output. This result has not been Lean-compiled.

# Size of the largest off-seed prime

Let \(N\) be unitary perfect, \(a=v_2(N)\), and \(M\) the largest odd prime dividing \(N\) but not \(2^a+1\). Only \(N=6\) has empty off-seed support. All limiting statements below quantify over any sequence of solutions with \(a\to\infty\); they do not assert such a sequence exists.

## Superlinear growth using only ordinary prime sparsity

Write \(W(x)=\sum_{p\le x}v_2(p+1)\). For integer \(b\ge1\), count the first \(b\) units of each summand at cost at most \(b\pi(x)\). For every \(j>b\), at most \(\lfloor(x+1)/2^j\rfloor\) positive integers \(p\le x\) can satisfy \(2^j\mid p+1\). Thus
\[
             W(x)\le b\pi(x)+(x+1)/2^b .
\]
Since \(\pi(x)=o(x)\), first send \(x\) to infinity, then \(b\) to infinity, to get \(W(x)=o(x)\). For odd primes an odd exponent preserves the valuation of the successor, while an even exponent gives precisely one. The off-seed bound therefore gives \(a\le2W(M)+1\). It follows first that \(M\to\infty\), then that \(M/a\to\infty\).

The cloud handoff `Component.part` gives the componentwise comparison and `upper_from_offseed_bases`. The integer growth corollary `Superlinear.part` uses `SeedCost.base_cost_cutoff` and `SeedCost.prime_count_sparse` from the separately supplied capacity and sparsity files.

## Quantitative analytic refinement (written proof)

In fact \(W(x)\sim2x/\log x\). For each fixed \(j\ge1\), the prime number theorem in fixed arithmetic progressions gives
\(\pi(x;2^j,-1)\sim (x/\log x)/2^{j-1}\). To justify summing these limits, set \(J=\lfloor\tfrac12\log_2 x\rfloor\). For \(B<j\le J\), Brun–Titchmarsh gives \(\pi(x;2^j,-1)\le4x/(2^{j-1}\log x)\). For \(j>J\), the elementary all-integers tail above is \(O(\sqrt{x})\). After dividing by \(x/\log x\), the intermediate tail is \(O(2^{-B})\); send \(B\to\infty\). The coefficients sum to 2. [Fixed-modulus PNT, Theorem 6.1.1, followed by partial summation](https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/corollaries-chapter.html) · [Montgomery and Vaughan, The large sieve](https://doi.org/10.1112/S0025579300004708)

Exact dyadic balance and the previously proved negligible seed cost give \(a+1-o(a)\le W(M)\). Hence
\[
                    \liminf \frac{M}{a\log a}\ge \tfrac12.
\]
Using \(\log M\ge\log a\) eventually suffices. The earlier inequality \(a\le 2W(M)+1\) by itself would give only \(1/4\) in this quantitative statement.

## Bounded repeated rank gives stretched-exponential growth

Let \(s\) count the repeated odd prime bases at most \(M\), and write \(L=\lceil\log_2(M+1)\rceil\). For \(N\ne6\),
\[
 a\le1+2\left[(L+1){L+s\choose s+1}+sL\right].
\]
It suffices to count simple primes at most \(M\), even if this includes some seed primes. Draw a directed edge from each such \(p\) to a simple odd prime \(q\mid p+1\). Every child is smaller and in the chosen vertex set. A simple target has at most one parent, by its exact valuation in \(\sigma^*(N)=2N\). Select one child of each nonleaf. The selected edges form disjoint chains ending at distinct true leaves, including singleton chains.

On an edge, writing \(d=v_2(p+1)\) gives \(p-1\ge2^d(q-1)\). If a chain starts at \(P\) and ends at \(\ell\), multiplying this inequality and then including the leaf's own cost gives \(2^{\sum d}\le(P-1)(\ell+1)/(\ell-1)\le2(M-1)\). Each chain therefore pays at most \(L+1\) binary units. At a leaf, all odd prime factors of \(\ell+1\) are repeated bases and are below \(M\). The integer \((\ell+1)/2\) is supported on those \(s\) bases and 2. Its total prime multiplicity is at most \(L-1\). Distinct leaves yield distinct valuation vectors, so stars and bars gives at most \({L+s\choose s+1}\) leaves. The repeated off-seed rows each cost at most \(v_2(p+1)\le L\). Now apply the dyadic upper bound.

For fixed \(s\) this implies \(M\ge\exp(c_s a^{1/(s+2)})\) for all sufficiently large \(a\), stronger than the analytic bound. This combines the earlier simple-prime forest with total *binary cost per chain* and the new off-seed bound. It leaves unrestricted the number of repeated bases below \(M\). The integer replay `forest_capacity.py` checks its ingredients on all five known solutions; the proof of the uniform statement is written mathematics.

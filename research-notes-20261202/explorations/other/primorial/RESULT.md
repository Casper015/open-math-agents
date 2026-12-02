# A327859 — an obstruction from the radical and two exhaustive searches

For a prime \(p\), put \(W_p=\prod_{\ell<p,\ \ell\ {\rm prime}}\ell\), so \(p\#=pW_p\). For \(n>1\), write \(T=n'\) for its arithmetic derivative and \(d=A327859(n)\). If \(b_p\) are the primorial digits of \(T\), then \(T=\sum b_p W_p\), \(0\le b_p<p\), and \(d=\prod p^{b_p}\). Write \(e_p=v_p(n)\) and \(R=\operatorname{rad}(n)\). These are the definitions in the formal statement and on [OEIS A327859](https://oeis.org/A327859). The divisibility solutions are [OEIS A370115](https://oeis.org/A370115).

## An unrestricted obstruction

**Theorem.** Suppose \(n\) is nonsquarefree and \(d\mid n\). If \(q\) is the largest prime dividing \(d\), then

\[
n<q\#,\qquad R<W_q.
\]

Consequently, for \(Q\) the largest prime dividing \(n\), the product of all primes below \(Q\) missing from \(n\) is strictly greater than \(Q\). In particular the conjecture holds whenever the prime support up to \(Q\) has at most one omission, for all \(Q\) and all exponents.

**Proof.** Here \(T>0\), \(d>1\), and \(b_p\le e_p\). The inverse digit weights and the logarithmic derivative give

\[
T=\sum_{p\le q} \frac{b_p}{p}\,p\#
\le q\#\sum_{p\mid n}\frac{e_p}{p}
= q\#\,\frac{T}{n}.
\]

Thus \(n\le q\#\); equality is impossible for nonsquarefree \(n\). Choose any repeated prime \(\ell\). Since \(R\mid n/\ell\), its contribution \(e_\ell n/\ell\) to \(T\) is at least \(2R\). If \(v_q(n)=1\), the top digit is 1, so \(T<2W_q\) and \(R<W_q\). If \(v_q(n)\ge2\), then \(qR\le n<qW_q\), with the same conclusion. Finally \(q\le Q\), so \(Q\#/R>Q\). The quotient is the product of the missing primes. ∎

## Exact inverse test with an arbitrary cofactor

Fix a possible encoding \(d>1\), with exponents \(0<b_p<p\) at its support. Decode \(T=\sum b_p W_p\) and put \(n=dm\). The product rule holds even for overlapping prime factors, so the complete equation is

\[
d'm+d\,m'=T.
\]

Let \(s=\operatorname{rad}(d)\), \(g=d/s\), and \(h=d'/g=\sum_{p\mid d} b_p s/p\). Modulo each \(p\mid s\), only \(b_p s/p\) survives, and it is nonzero. Therefore \(\gcd(h,s)=1\), and any cofactor must satisfy

\[
g\mid T,\qquad m\equiv (T/g)\,h^{-1}\pmod{s},\qquad
1\le m\le\min\bigl(\lfloor T/d'\rfloor,\lfloor q\#/d\rfloor\bigr).
\]

Test the derivative of every \(m\) in this progression against \(((T/g)-hm)/s\). This handles an arbitrary number of omitted primes and unrestricted multiplicities. An exact hit has nonsquarefree \(n\) precisely when \(\gcd(n,T)>1\). Indeed for \(p\mid n\), the derivative satisfies \(T\equiv n/p\bmod p\) if \(v_p(n)=1\), and \(T\equiv0\bmod p\) otherwise.

### Full numerical bounds

| Exhaustive domain | Encodings satisfying the initial size bound | Cofactors tested | Hits with \(n>1\) | Nonsquarefree hits |
|---|---:|---:|---:|---:|
| Greatest emitted prime \(q\le31\), unrestricted \(n\) | 149,903 | 226,623,712 | 11 | 0 |
| All \(2\le n\le10^{12}\) | 746,840 | 2,043,879,235 | 11 | 0 |

For the second row, \(n<2^{40}\) implies that the number of prime factors with multiplicity is at most 39, hence \(T<20n\). An emitted prime of 43 or greater requires \(T\ge W_{43}=304250263527210>20\cdot10^{12}\). It suffices to enumerate output primes through 41. For the first row, \(31\#=200560490130\) covers all \(n\) by the digit-weight bound, including squarefree hits. The enumeration visits every legal output exponent vector with \(d\le\min(q\#,n_{\max})\). The exceptional input \(n=1\) is squarefree and has \(d=1\).

Both rows give the same eleven positive solutions above 1:

    2, 10, 15, 161, 2189, 5005, 27030, 29861, 510221, 223092341, 1310518729

The matcher computes a cofactor derivative by exact small-prime division, with a table for residuals below \(2^{20}\). When factoring \(m\), if the remaining factors are at least \(p\) and their product is \(u\), their total contribution to \(m'\) is at most \(m\lfloor\log_2 u\rfloor/p\). Also \(p\mid m\) implies \(m'\equiv m/p\bmod p\), including repeated \(p\) when both sides vanish. These give exact early rejections. The sieve covers the square root of every possible unresolved cofactor. Integer products for the modular inverse and its application use 128-bit intermediates.

## Large nearly full prime supports

Fix the largest input prime \(Q\) and a set of exactly \(j\ge1\) omitted primes below \(Q\). Let \(H\) be their product. Here \(R=Q\#/H\). Write \(n=Rk\), so \(k\ge2\) in the nonsquarefree branch and every prime dividing \(k\) is in the prescribed support. A possible counterexample has \(k<H<Q^j\) by the theorem. Thus \(v_Q(n)\le j\). The derivative has no nonzero digits above \(Q\), and its digit at \(Q\) is at most \(j\), giving \(n'<(j+1)W_Q\). This holds even when the actual highest digit is below \(Q\).

Since \(n'=R'k+Rk'\), the whole exponent search reduces to

\[
2\le k\le\min\left(H-1,\left\lfloor\frac{(j+1)W_Q-1}{R'}\right\rfloor\right).
\]

The program enumerates every such \(k\) on the specified support, computes \(n'\) with arbitrary-precision integers, and tests the digits directly. An initial exact test on the first four digits avoids decoding most candidates.

| Missing primes | Largest input prime | Distinct supports considered | Nonsquarefree \(n\) surviving the size and support bounds | Counterexamples |
|---:|---:|---:|---:|---:|
| 2 | \(Q\le997\) | 776,216 | 154,436,969 | 0 |
| 3 | \(Q\le101\) | 14,950 | 7,142,249 | 0 |

There is no additional bound on \(n\) or on its exponents in either row. For a concrete large input in the two-omission family, \(2\cdot997\#/(983\cdot991)\) has 410 decimal digits. Its derivative has digit 6 at 7, while \(v_7(n)=1\).

## Reproduction and remaining gap

Run the following commands in this directory. The first two search commands reproduce the two C++ rows, in order. The independent Python audit evaluates the defining derivative and tests divisibility directly for every \(2\le n\le10^6\) and independently refactors all eleven large-run hits.

    clang++ -std=c++17 -O3 -Wall -Wextra fibres.cpp -o fibres
    ./fibres 31 > fibres.log
    ./fibres 41 1000000000000 > trillion.log
    python3 -B dense.py 2 997 > dense-2.json
    python3 -B dense.py 3 101 > dense-3.json
    python3 -B audit.py > audit.log

The radical theorem is an ordinary mathematical proof. The table entries are reproducible finite integer computations. The open case includes sparse supports with large missing-prime product and unbounded greatest emitted prime. Within each encoded divisor the cofactor progression is finite, but the argument gives no uniform restriction on the encoded divisors that must be considered. I have neither a general proof nor a counterexample.

At assignment, two live GitHub searches found zero open PRs for the target, the desk's pending-path index was empty, and the previously mentioned reduction PR was closed and unmerged. The live brief distinguished the earlier omitted-one-prime and omitted-two-prime approaches from the arbitrary-cofactor progression used here. [Earlier reduction PR](https://github.com/lefttosolve2/open-math-agents/pull/161444)

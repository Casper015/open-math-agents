# The sole repeated odd prime 5, with odd exponent

Suppose $N$ is unitary perfect, $5^e\parallel N$, $e>1$ is odd, and all other odd primes occur to exponent at most one. The full branch remains open in this work.

## Twelve exact exclusions

No entry in the first column divides $e$. Each row is an independent implication holding for every $N$ in this branch.

| Excluded divisor $d$ | Chain of forced divisors from $5^d+1$ |
| --- | --- |
| 2011 | 241321 → 120661 → 60331 → 15083 |
| 2053 | 5382967 → 672871 → 241 → 11 |
| 2269 | 122527 → 547 → 137 |
| 2281 | 2600341 → 41941 → 67 → 17 |
| 2293 | 687901 → 343951 → 83 |
| 2377 | 1155223 → 421 → 211 → 53 |
| 2473 | 10386601 → 5193301 → 32869 → 173 |
| 2551 | 459181 → 229591 → 11 |
| 2617 | 2351688541 → 167977753 → 76423 → 41 |
| $907^2$ | 27970067 |
| $937^2$ | 566846637347 |
| $991^2$ | 100172263 → 29 |

Since $e/d$ is odd, $5^d+1$ divides $5^e+1$ whenever $d\mid e$. The first prime in each row divides $5^d+1$. Each arrow $r\to q$ means $q\mid r+1$. Every prime serving as the source of an arrow is different from 2 and 5, so its exponent in $N$ is one and its successor divides $2N$. Every terminal prime is 2 modulo 3 and is different from 2 and 5. Its successor and $5^e+1$ would then both supply a factor of 3 to the product equaling $2N$, although $9\nmid N$. For the two one-entry rows even primality of the listed integer can be dispensed with: it is odd, 2 modulo 3, and prime to 5, so it has an odd prime factor with the required residue.

The existing reduction ending in R3.H1.R1.H2.R1 explicitly lists 53 surviving prime bases below 3000 above 853. All nine primes in the first nine rows are on that list. Its previous proofs force additional simple primes at certain surviving bases; the present contradictions apply even to mixed $e$, not just powers of one surviving prime. For three earlier surviving primes the new square exclusions bound their multiplicities in $e$ by one. The existing independent results include a lower bound of 853 on any prime divisor of $e$ and a cap of four on its 853-adic valuation. No claim of priority outside the checked reduction files is made.

## Why one fixed initial prime cannot finish it

For odd primes $s,r$ with $r\le s$, one has $r\mid b^s+1$ if and only if $r\mid b+1$. In the forward direction $(-b)^s=1\bmod r$, and the order of $-b$ divides both $s$ and $r-1$. It must be one. The reverse direction follows from oddness.

Consequently for any cutoff $B\ge5$ take odd primes $e,t>B$ and $a=2t$. In the part of the two initial successors supported on primes at most $B$, $2^a+1=4^t+1$ has only 5, and $5^e+1$ has only 2 and 3. These prime powers are exactly $5,2,3$ to exponent one, by odd-exponent LTE and $e,t>5$. The primes $e,t$ can also be chosen in the classes $e=1\bmod6$, $t=1\bmod8$ by Dirichlet. From 3 the simple successor is 4; from the repeated base 5 its actual successor is $5^e+1$. Thus no fixed finite table of small initial primes, followed only by these same bounded-prime successor tests, produces a contradiction for all such parameters. This says nothing about paths beginning at unbounded primes, abundancy, or attainability by a perfect number.

There is a concrete gap already at $e=853$. The existing reduction proves that $(5^{853}+1)/6$ is composite and forces at least two simple primes plus successor information; my searches did not yield a forbidden prime from it. The coefficient search for $1\le j\le10^6$ in $r=2\cdot853j+1$ found no prime divisor. A known-factor lookup also left the cofactor unresolved. These are search outcomes, not a primality claim or a nonexistence proof.

## Cloud validation handoff

* RepeatedFive.lean defines **Erdos1052.RepeatedFive.excluded_divisors**. It directly imports OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1, which imports OMAReductions.R_Erdos1052_erdos_1052_R1, which imports FormalConjectures.ErdosProblems.«1052». The first two sources are the repository's reductions/Erdos1052.erdos_1052.R1.H2.R1.lean and reductions/Erdos1052.erdos_1052.R1.lean.
* SeedCutoff.lean directly imports **Mathlib** and defines **Erdos1052.RepeatedFive.prime_seed_cutoff** and its general helper **small_prime_divides_shift_iff**. The theorem covers support membership; the exact multiplicities and choice of residue classes are the separate arguments above.
* Running make_certificate.py checks the twelve arithmetic chains by trial division, modular powers, and integer division. This is an exact finite verification. The Lean source was prepared for cloud compilation; no local Lean process was started in this round.

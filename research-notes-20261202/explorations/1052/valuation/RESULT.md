# Erdős 1052 — candidate-dependent cuts and seed orders

**Endpoint.** I did not prove that unitary balance puts half the logarithmic mass of \(F=2^a+1\) on primes of any bounded order. There is an obstruction stronger than the fixed-sieve examples from round 2. For \(a=2^t\) arbitrarily large, one can balance the valuations at **every prime of the actual seed**, preserve the exact binary budget and any prescribed finite local tests, bring abundancy arbitrarily close to 2 from above, and satisfy **every upper-tail log-mass inequality at once**. Every seed prime in these examples has order exactly \(2a\). Adding lower-tail cuts as well gives a quantitative detector of a genuine mismatch. What it does not supply is a reason such a mismatch exists for every sufficiently large candidate.

## Ledgers and two kinds of numerical cutoff

For an even candidate write \(N=2^a m\) with \(m\) odd. For each odd prime-power component \(Q_p=p^{e_p}\), put \(b_p=v_2(Q_p+1)\), \(u_p=(Q_p+1)/2^{b_p}\), and \(V=F\prod_p u_p\). Assuming \(\sum b_p=a+1\), the exact unitary equation is \(m=V\), and \(V/m=\sigma^*(N)/(2N)\). Set \(\delta_q=v_q(m)-v_q(V)\) for every odd prime, including primes outside the support of \(N\).

### Count deficit with the seed and all simple rows charged exactly

Fix \(L\ge2\) and a set of target primes \(S\subseteq\{p:p\ge L\}\). Charge \(v_p(F)\) and every simple supplier's \(v_p(u_i)\) exactly at each target. If the row ledger balances, the remaining number of prime copies demanded in \(S\) is at most
\[
               \sum_{j\;\mathrm{repeated}}\lfloor\log_L u_j\rfloor .
\]
Indeed the product of the factors of a single \(u_j\) on \(S\) divides \(u_j\); each factor is at least \(L\). Apply the integer capacity **separately to each row** before adding it. The result also holds with any partition of the rows into exact and estimated classes. For nested tails of the existing bases it suffices to check their distinct minimal elements (the capacity decreases up to the next element). A sharper written variant replaces each row's \(L\) by the smallest member of \(S\) other than its own base, with zero slots when none exists; \(p\nmid u_p\).

The integer replay in `cut_replay.py` visits all those tails on the five known solutions. At the 18-exponent solution the base-cut deficits at 3, 5, 7, 11, 13 are respectively −4, −2, −1, −1, −1; at each larger component base the deficit is zero. The old countermodel with \(a=4\), seed 17, and first supplier 52189 fails the basic test at cut 307. A different exact example \(2^4\cdot13^{40}\cdot17^4\cdot9283\cdot100943156341\) passes **all** basic count tails: at the four ordered bases the deficits are −1, −36, −10, −3. It pays the exact seed valuation at 17. The remaining odd prime valuations fail, notably the 40 required copies of 13. The large row at 13 was incorrectly available to its own target in the numerical capacity relaxation. The self-excluding variant rejects this particular example.

### A two-sided, quantitative defect detector

For a prime cutoff form both the cumulative demand/supply ratio below the cutoff and the ratio on the complementary upper tail. Let \(H\) be the maximum of all those ratios over all cutoffs, with empty products equal to 1. If \(\delta_q\ne0\), then
\[
                       H^2\ \ge\ (m/V)\,q^{|\delta_q|}.
\]
For a positive jump, multiply the lower-tail ratio **through** \(q\) by the upper-tail ratio **from** \(q\); this counts the jump twice. For a negative jump, multiply the lower-tail ratio **before** \(q\) by the upper-tail ratio **after** \(q\); this skips the negative jump. Both products give the stated right side. Only the two adjacent cuts and unique factorization enter.

Consequently, for \(V/m<3\), passing every cut in **both** directions (every ratio at most 1) forces \(m=V\). If all odd primes through \(B\) are paid and \(m\ne V\), then \(H>\sqrt{Bm/V}\). If the whole true seed is paid as well, the prime producing this lower bound lies off-seed. This detector measures the largest hidden error; it does not imply that an error is present in an actual unitary perfect number. It does not prove a bound on \(a\).

### A nested cut by dyadic level, with a shared capacity for all the rows

For \(S\ge2\) let \(M=2^S\) and \(\pi_M(x)=\prod_{q\not\equiv1\pmod M}q^{v_q(x)}\). This projection is multiplicative and preserves residues modulo \(M\). Exact normalized balance yields the candidate-dependent necessary inequality
\[
  \boxed{\quad\prod_p (u_p\bmod 2^S)\ \le\
                 \frac{\pi_{2^S}(m)}{\pi_{2^S}(F)} .\quad}
\]
Indeed \(\pi_M(u_p)\) is a positive representative of \(u_p\pmod M\) and hence is at least its least residue. The right side is the **single common capacity** for all the supplier rows at this cutoff. In a candidate where \(F\mid m\), form the quotient of the left side by this capacity and maximize it over candidate-dependent cutoffs \(S\). A maximum above 1 excludes the candidate. Each level is a separate test; the capacities at different levels overlap.

Within one cutoff, there is a useful charge over *many different levels without reusing any row*. For any row with \(j_p=v_2(Q_p-1)\ge2\), the binary cost is one, and \(u_p=1+(Q_p-1)/2\equiv1+2^{j_p-1}\pmod{2^{j_p}}\). Hence
\[
   \prod_{2\le j_p\le S}\big(1+2^{j_p-1}\big)
   \le \prod_p(u_p\bmod 2^S)\le\pi_{2^S}(m)/\pi_{2^S}(F).
\]
All \(u_p\) are odd, so discarded rows have least residue at least one. In particular each counted row sends some odd factor to a prime \(q\) with \(v_2(q-1)< j_p\). For a seed prime \(p\) of an even exponent \(a\), \(p\equiv1\pmod4\) and \(j_p=v_2(p-1)+v_2(e_p)\) by factoring powers or LTE. Thus an odd seed exponent forces a strict drop below the **base's own** level. Even exponents still impose a charge at the higher level \(j_p\).

For \(a=2^t\), \(t\ge1\), choose \(S=\max_{p\mid F}j_p\). Every seed row is counted and furnishes at least \(1+a2^{v_2(e_p)}\) of residual low-level mass. Therefore
\[
 \frac{\pi_{2^S}(m)}{\pi_{2^S}(F)}
      \ \ge\ \prod_{p\mid F}(1+a2^{v_2(e_p)})
      \ \ge\ (1+a)^{\omega(F)} .
\]
For even \(a\) in general the same argument has \(2^{v_2(a)}\) in place of \(a\). This is an actual consequence of exact balance with the full seed charged. It would constrain the high-order scenario if there were an independent upper bound for this residual low-level mass. Large repeated powers prevent that inference at present. The projected ledger does not prove the seed majority or a uniform exponent bound.

The Python replay `residue_replay.py` checks the full residue and multilevel lower bounds on all five known solutions at levels 2 through 9. For \(N=90\), the level-3 common capacity and both lower bounds are all 15. For the 18-exponent solution the level-3 values are 6,804,595,875 (capacity), 385,875 (full residue lower bound), and 405 (multilevel charge). In this example the inequality leaves a large margin. `ResidueCut.lean` states the exact normalized-product lemma `Unitary1052.ResidueCut.projected_ledger`, with sole dependency `Mathlib`. The dyadic charge and pure-power consequence above are written deductions.

## Countermodel to all upper-tail log cuts

**Proposition (written proof).** Fix an odd modulus \(M\), a finite cutoff \(B\), binary precision \(b\ge1\), an interval \(2<L<U\), and a fixed positive period \(h\). For every sufficiently large \(t\), there is some \(N\) with \(a=v_2(N)=2^t\) such that:

1. \(F\mid m\), each distinct seed prime has order \(2a\), and each is paid **exactly**: \(v_q(V)=v_q(m)\) for every \(q\mid F\). Thus the product of the seed's full prime-power factors with order dividing \(2h\) is 1 for \(a>h\).
2. The binary valuation is exact, and precisely one off-seed simple prime carries the surplus over one unit per odd component. The normalized products agree modulo \(2^b M\). Neither odd ledger has any prime factor through \(B\).
3. \(L<\sigma^*(N)/N<U\). In particular the interval may lie arbitrarily close above 2.
4. For **every real cutoff** \(x\), write \(w_{\ge x}=\prod_{q\ge x}q^{v_q(w)}\). Then \(m_{\ge x}\le V_{\ge x}\). This includes cutoffs chosen after seeing the complete candidate and all the factors of its suppliers.

Here is a construction, specifying the extra degree of freedom relative to round 2. Choose an odd sacrificial prime \(r>B\) outside \(M\) with \(r\equiv1\pmod{2^{b+1}M}\). Fix an odd multiple \(M'\) of \(3M\) and all odd primes **less than** \(r\), coprime to \(r\), and set \(d=\varphi(M')\). Pick a fixed finite set \(P\) of large primes \(p\equiv1\pmod{4M'}\) such that \(\prod_{p\in P}(1+1/p)\in(L,U)\). Existence follows by divergence of the prime reciprocal sum in the reduced residue class and first crossing with each multiplier sufficiently close to 1.

For \(a=2^t\), any prime \(q\mid F\) has order dividing \(2a\) and not dividing \(a\); its order therefore equals \(2a\), so \(q\ge2a+1\). Its support is disjoint from \(M',r,P\) for large \(t\). The number of seed primes is \(o(a)\), since \((2a+1)^{\omega(F)}\le F\). Reserve one slot for \(r\), one for a simple supplier \(y\), and \(d\) binary units for a simple correction prime \(z\). Include every seed \(q\) to a positive even exponent \(E_q>v_q(F)\) divisible by \(\varphi(2^{b+1}M'\prod_{q'\mid F,\ q'\ne q} q')\). Its successor's odd part is 1 modulo \(2^b M'\) and every other seed prime. Each member of \(P\) receives exponent one. Fill the remaining \(a+1-d-2-|P|-\omega(F)\) cost-one slots with arbitrarily large primes congruent to 1 modulo \(2^{b+1}M'\prod_{q\mid F}q\).

Put \(A=F\prod_{p\in P}((p+1)/2)\), \(C=\prod_{p\in P}p\). As in the round-2 correction lemma choose a new arbitrarily large prime \(z\) satisfying
\[
 (2^d C-A)z\equiv A\pmod{2^{b+d}M'},\qquad z\equiv1\pmod q\quad(q\mid F).
\]
Both \(A\) and \(2^d C-A\) are odd and coprime to \(M'\), since modulo \(M'\) their residues are \(F\) and \(-2^a\). CRT and Dirichlet give the prime. Then \(v_2(z+1)=d\); its successor and \(z\) are units at the monitored primes. Choose a large prime \(y\equiv1\pmod{2^{b+1}M'}\) satisfying, for every seed \(q\),
\[
                 y\equiv q^{E_q-v_q(F)}-1\pmod{q^{E_q-v_q(F)+1}}.
\]
This single supplier pays exactly the missing multiplicities at all seed primes. The other fixed rows contribute none there. The cost of \(y\) is one. Take \(z,y\) and the filler primes distinct from all fixed bases. The seed powers, fillers, \(z,y\) can all be chosen so large that their abundancy multipliers together with \(1+2^{-a}\) preserve the strict interval margins.

All rows except \(r\) are now fixed. Let \(D\) be their odd demand product and \(H\) their largest odd base. Choose \(E=2^k\), \(k\ge1\), so large that \(2E+1>H\) and \(u_r=(r^E+1)/2>D\); include \(r^E\) in \(m\). This choice is compatible with arbitrarily small reciprocal mass, and the component has cost one. Every odd prime divisor of \(u_r\) has multiplicative order **exactly** \(2E\) for base \(r\); hence every such prime exceeds \(H\). This preserves all seed valuations. Since \(r\equiv1\pmod{2^{b+1}M}\), this row does not alter the normalized congruence modulo \(2^b M\). It need not be neutral modulo the enlarged \(M'\): it and its odd successor are coprime to all odd primes below \(r\), which suffices here. All other odd ledger entries are also free of such primes by construction.

For \(x\le r\), the tail ratio is \(m/V<1\) by the prescribed abundancy. For \(r<x\le H\), the numerator is at most \(D\) and the denominator contains the **entire** \(u_r>D\). For \(x>H\) the numerator is one. This proves the proposition. In particular, writing an increasing nonnegative weight as a nonnegative combination of upper-tail indicators shows that **every** weighted inequality \(\sum_q w(q)\delta_q\log q\le0\) with nondecreasing \(w\ge0\) also holds. The weights may depend on the candidate.

The small executable instance in `tails.py` has \(a=32\), both true seed primes 641 and 6700417 present and paid exactly, and \(r^E=3^{4194304}\). Every odd divisor prime of its successor exceeds 8,388,608, whereas the largest demand prime is 6,700,417. Its fixed demand takes 136 bits; integer size bounds prove the rough supplier exceeds it without factoring a million-digit integer. This instance demonstrates the one-sided cut property and exact seed ledger. The single-surplus and arbitrarily close abundance statements are proved by the general construction above; this small instance is not used to establish them.

## Consequence for the parent's majority argument

The rough-reservoir model shows why the order of the actual seed, its exact odd-prime payment and monotone upper-cut majorization, even together, cannot force bounded-order seed majority. It gives no counterexample to the **exact** Euler equation; the construction deliberately has \(V>m\). The missing direction is arithmetic control of the complementary lower cuts or actual support of the high transfers: the rough component pays far above its own base and cannot replenish that base. A proof for genuine solutions would need to rule out an exact return of those high-prime factors across that cut, with a loss uniform in the core. Neither the two-sided jump bound nor the parent's separate implication from majority gives that return bound.

Cloud validation handoff: `NestedCut.lean` contains `Unitary1052.NestedCut.copies_le_log`, `residual_cut`, and `cofactor_penalty` (if p and q are 1 modulo L, L+1 ≤ q, 2 ≤ s, 2s < L, and p^e+1 = 2sqr, then L(L+1) ≤ p^e+1). `TwoSidedCut.lean` contains `Unitary1052.TwoSidedCut.jump_bound`. Both import only `Mathlib` and use no local custom dependencies. No Lean or Lake command was run locally. Integer replays use only Python's standard library: `python3 cut_replay.py` and `python3 tails.py`.

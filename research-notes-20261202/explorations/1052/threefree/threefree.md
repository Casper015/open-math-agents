# Erdős 1052: what the primewise budgets cannot exclude

**Outcome.** I have no proof that every unitary perfect number is divisible by 3. I obtain a structural restriction on such a number and an infinite family of genuine integers separating the usual necessary conditions from perfectness. The latter is an existence proof, with no search bounds, using primes in progressions. It concerns one-sided valuation tests. The full system of exact valuations is equivalent to the original product identity.

## A cut in the divisor graph

Write \(2^a\parallel N\), \(e_p=v_p(N)\), and \(m(x)=(x+1)/2^{v_2(x+1)}\). For 3-free unitary perfect \(N\), \(a\) is positive and even, and every odd component \(p^{e_p}\equiv1\pmod3\). Comparing the full balance modulo 3 shows that the number of odd bases is even. Since \(a+1=\sum v_2(p^{e_p}+1)\) is odd, at least one odd base \(p\equiv3\pmod4\) has odd exponent. It is \(7\pmod {12}\).

Let \(B\) be the odd primes \(3\pmod4\), and \(x_B=\prod_{q\in B}q^{v_q(x)}\). No member of \(B\) divides the seed or any output from an even exponent: an odd prime divisor of \(u^2+1\) is 1 modulo 4. Restrict the exact odd-prime balance to \(B\). It gives the following product identity:
\[
\prod_{p\mid N,\ p\in B}\frac{p^{e_p}}{m(p^{e_p})_B}
=\prod_{p\mid N,\ p\equiv1\ (12),\ e_p\text{ odd}}m(p^{e_p})_B .
\]
Each left-hand factor exceeds one, because \(m(p^{e_p})\le(p^{e_p}+1)/2<p^{e_p}\). When \(e_p\) is even, its denominator equals one. When it is odd the factor is at least \(2^{v_2(p+1)}/(1+p^{-e_p})\). Consequently **some odd-exponent prime base \(p\equiv1\pmod {12}\) must have an output containing a prime \(q\equiv3\pmod4\)**. This closes the branch in which every such source has odd part supported entirely on primes 1 modulo 4. The identity gives a quantitative capacity test as well: the right-hand side must fund the full powers of all even-exponent bases in \(B\), plus a factor of at least \(4/(1+p^{-e_p})\) per odd-exponent base in \(B\). This derivation is elementary. I did not establish priority relative to the community proof tree.

## Countermodel theorem for the one-sided budgets

Fix an integer modulus \(D\ge1\), a finite set \(F\) of tested primes, \(\epsilon>0\), and any constant \(C>0\). There exists an actual integer \(N\) with the following properties.

1. \(3\nmid N\), \(2<\sigma^*(N)/N<2+\epsilon\), and \(\sigma^*(N)\equiv2N\pmod D\).
2. The 2-adic equality and every valuation equality in \(F\) hold. Every simple odd base receives **exactly** its required valuation of one. Every repeated odd base receives at most its available exponent.
3. The seed, **every simple output**, and **every output from an odd exponent** have all their prime factors in the support of \(2N\). Any prime leaking outside this support comes from an even-exponent repeated base, and can be forced larger than every base of \(N\) and any preassigned cutoff.
4. For the repeated odd bases \(R\), both \(\sum_{q\in R}1/q>C\) and \(\sum_{q\in R}e_q/q>C\) are possible. The exact potential surplus \(H(2N)-H(\sigma^*(N))\) can exceed \(C\), where \(H(x)=\sum_{q\text{ odd}}v_q(x)/q\). This satisfies the one-sided Neon bound, including the non-discarded seed. Arbitrarily large lower bounds on the number of simple primes and on \(a\) can also be imposed.

More generally, take any finite list of nonnegative prime weights \(w(q)=o(\log q)\). For each weight nonzero somewhere outside the finite set of protected odd primes used below (which includes 3 and the divisors of \(D\)), the surplus for \(H_w(x)=\sum_{q\text{ odd}}v_q(x)w(q)\) can simultaneously exceed \(C\). Weights supported entirely on protected coordinates have exact equality. These statements exclude a contradiction from imposing finitely many one-sided tests of these kinds and arbitrarily tight real abundancy bounds. They do not rule out a separator that uses both signs of an exact weighted identity, a support-dependent choice of tests, or exact outgoing closure. In fact the constructed denominators have substantial unsatisfied repeated-prime demand.

### Independent simple primes with divergent reciprocal sum

Fix any finite restrictions \(p\equiv1\pmod {m}\) for an odd modulus coprime to 3. There is an infinite set of primes \(S\equiv19\pmod {24}\) obeying them, with \(\sum_{p\in S}1/p=\infty\), and with **no distinct members** \(q,p\) satisfying \(q\mid p+1\). The same proof permits \(p\equiv1\) modulo any power of 3 by combining compatible residue classes. Start above every modulus prime. Suppose finitely many blocks have already supplied \(P\). Remove residue \(-1\) at every prime \(q\in P\). By CRT the allowed density among primes is
\[
\delta_P=\delta_0\prod_{q\in P}(1-1/(q-1)).
\]
Choose a new interval \([Y,Y^2/2]\) beyond the previous primes and their successors. For this fixed set of restrictions the reciprocal-prime mass tends to \(\delta_P\log2\) as \(Y\to\infty\), by Mertens' theorem in arithmetic progressions. Inside the block every \(p+1<Y^2\) has at most one prime factor in the block. Edges \(p\to q\) with \(q\mid p+1\) strictly decrease. Greedy coloring in increasing order needs only two colors. Take the heavier class, of reciprocal mass at least \(\delta_P\log2/4\) after choosing \(Y\) sufficiently large. It is independent of the earlier blocks as well. If the accumulated reciprocal mass stayed bounded, the displayed finite products would be bounded away from zero (use convergence of \(\sum 1/(q-1)\)); the uniform positive increment gives a contradiction. No distribution estimate uniform in the growing modulus is required. [K. S. Williams, Theorem 1, J. Number Theory 6 (1974), 353–359, DOI 10.1016/0022-314X(74)90032-8](https://doi.org/10.1016/0022-314X(74)90032-8)

### Realization with genuine prime powers

Put \(d\) equal to the odd part of \(D\). Protect every odd prime in \(F\), every divisor prime of \(d\), and 3. Take a finite set \(Q\) of other odd primes \(\ge5\) whose reciprocal sum exceeds \(C\), adding one positive-weight representative for every applicable \(w\). This selection is possible by Euler's divergence of the prime reciprocals. Require the independent primes of the preceding lemma to be 1 modulo \(d\) and every protected or \(Q\)-prime. Choose their starting point as large as necessary. Stop a finite prefix when \(\prod_{p\in S}(1+1/p)>2\); this occurs by divergence. Add at most \(\mathrm{lcm}(2,\varphi(d))-1\) more primes so \(s=|S|\equiv1\pmod{\mathrm{lcm}(2,\varphi(d))}\). The product can be made arbitrarily close to 2 from above, because its last bounded number of increments are \(O(1/\min S)\).

For each \(p\in S\), choose a distinct, arbitrarily large repeated prime \(r_p\) with exponent 3. Require \(r_p\equiv p-1\pmod {p^2}\), and 1 modulo 12, \(d\), all protected and \(Q\)-primes, other members of \(S\), and previously chosen feeders. The congruences are compatible. Dirichlet supplies such primes. Choose each larger than the prime factors of all earlier feeder outputs and all simple outputs. Only \(r_p^3+1\) among the feeder outputs contributes to \(p\), to exact valuation one since \(p>3\). All feeders contribute exactly one to the 2-adic budget. Make their total abundancy contribution arbitrarily close to one.

Choose a very large even \(a\) divisible by \(\varphi(d)\) and \(q-1\) for all protected odd primes, all \(Q\), all simple primes and all feeders. Then \(2^a+1\equiv2\pmod q\) on these odd coordinates. There are \(k=a+1-3s\) available slots for additional even-exponent odd prime bases, each of 2-adic cost one. Indeed each simple prime has cost two, since \(p\equiv19\pmod {24}\), and each of the \(s\) feeders has cost one.

Fill those slots first with \(Q\) and every odd prime factor of the seed, simple outputs and feeder outputs that is not already a simple base or feeder. None of the newly required primes is protected. There is room: all demands except the seed are fixed before choosing \(a\), and the seed has at most \(\log(2^a+1)/\log5\) distinct factors, so even for arbitrarily large \(a\) fewer than \(k\) slots suffice. Fill spare slots with distinct new odd primes outside the protected and existing bases. Call the set of all these even-exponent bases \(A\).

Give all bases in \(A\) the same arbitrarily large even exponent \(E\). For any cutoff \(Y\) above every base, take \(E\) divisible by \(\varphi(d)\) and by \(q-1\) for every prime \(q\le Y\). For \(t\in A\), \(t^E+1\) is 2 modulo every odd \(q\le Y\) different from \(t\), and 1 modulo \(t\). Thus its only small prime factor is 2, to valuation one. Choose \(E\) larger than the existing incoming valuations at all bases in \(A\). Each feeder has zero incoming valuation by construction, each simple prime receives exactly one, and every other odd base has enough capacity. At 2 the equality holds by the slot count. At protected odds both valuations vanish. The number of odd components is \(2s+k=a+1-s\), a multiple of \(\varphi(d)\). Every component is 1 modulo \(d\), including \(2^a\), so the ordinary congruence follows. Choose \(a\ge v_2(D)\) for its binary part. Since only finitely many bases have been chosen and all \(t^E\) grow, the final abundance can stay within \(\epsilon\) of 2 from above.

For a weight \(w\), its odd output mass from \(t^E+1\) is at most \(\eta\log(t^E+1)\) if \(w(q)\le\eta\log q\) beyond \(Y\). Its input mass from those bases is \(E\sum_{t\in A}w(t)\). After fixing \(A\), choose \(\eta\sum_{t\in A}\log t<\tfrac12\sum_{t\in A}w(t)\) for every applicable weight, and then increase \(Y\) and \(E\). All remaining output contributions, including the seed, are fixed as \(E\) grows. This proves the claimed surpluses.

## Concrete remaining attack

Use the prime valuations of the even-exponent outputs in the *outgoing* direction. For \(t^E\parallel N\) with \(E\) even and \(q\) an odd prime dividing \(t^E+1\), one has \(v_2(\operatorname{ord}_q(t))=v_2(E)+1\). In particular \(q\equiv1\pmod{2^{v_2(E)+1}}\). Establishing, under exact incoming saturation at repeated primes and the residue-class cut above, that one such \(q\) escapes the entire finite support would exclude that candidate. A proof uniform in the support and exponent would settle the branch. The countermodel identifies these outputs as the only place the support test need fail; it does not supply the uniform escape theorem. A naive assertion that even-exponent outputs always have large factors exceeding their base is unjustified (for example \(239^2+1=2\cdot13^4\)).

## Cloud handoff

The standalone source is `work/round3/threefree/FinitePrimeTests.lean`, importing only `Mathlib` from the pinned checkout. The intended theorem is
```lean
ThreeFree.uniform_odd_prime_avoidance (K M : ℕ) :
  ∃ e : ℕ, M < e ∧ Even e ∧
    ∀ b q : ℕ, q.Prime → 2 < q → q ≤ K → ¬ q ∣ b ^ e + 1
```
It covers the shielding step for all bases simultaneously. The companion source `work/round3/threefree/ResidueCut.lean` also imports only `Mathlib`. Its declarations are `ThreeFree.no_even_power_feed` (a prime congruent to 3 modulo 4 never divides a power of even exponent plus one) and `ThreeFree.cut_needs_external_prime` (the displayed divisibility hypothesis in the file forces at least one class prime to divide the external supply). The specialization to the 3-free residue class and the construction above are paper proofs. No Lean or Lake process was started locally. The small integer illustration and rational check are in `multiplier_checks.py`. The printed coloring census is only illustrative and is unnecessary for the divergence proof.

The exact small example checked by `multiplier_checks.py` uses \(N=2^4 5^4 17^4 19\,37^3=803811950470000\). Its 2-, 3- and 19-valuations match those of the unitary divisor sum at \(2N\), the repeated budgets have surplus, and \(H(2N)-H(\sigma^*(N))=43773814079513/54798166346005>0\). Its abundancy is \(34847800538/31107273625<2\). It illustrates a finite slice; the near-2-from-above theorem is proved by the progression construction.

## The forced-5 seed class has the same obstruction

One can also prescribe \(a\equiv2\pmod {20}\) and require **positive exact valuation equality** at 5, 7, 13, 19 and 37. The earlier arbitrary-modulus clause is not needed in this variant. Keep the fixed odd components
\[
5^2,\quad 7,\quad 13,\quad 19,\quad 37^3.
\]
Their successor factors are respectively \(2\cdot13, 2^3, 2\cdot7, 2^2\cdot5, 2\cdot19\cdot31\cdot43\). The seed supplies one further 5 because \(2^a+1\equiv5\pmod{25}\) for \(a\equiv2\pmod{20}\). Add one arbitrarily large prime feeder \(u^3\), with \(u\equiv37^3-1\pmod{37^4}\) and \(u\equiv1\pmod{12\cdot5\cdot7\cdot13\cdot19}\). Then \(v_{37}(u^3+1)=3\) and none of the other fixed odd bases divide that output. Dirichlet applies. The fixed components' abundancy before this feeder is \((128/95)(1+37^{-3})<2\).

Take all additional simple primes 19 modulo 24 as before, but 1 modulo 5, 7, 13, 19, 37 and \(u\); start beyond all the fixed outputs. Select their product to cross \(2\) after including the fixed core and \(u^3\), with arbitrarily small overshoot and an even number \(s\) of new simple primes. Make each new feeder 1 modulo all fixed bases as well as the other required coprime conditions. Fix the seed exponent **after** choosing the new feeders; take \(a\equiv2\) modulo 20 and every relevant odd prime minus one (including all simple and feeder primes and prescribed repeated anchors). At each of those coordinates the seed is 5 modulo the prime, so only 5 receives a seed contribution. The six fixed odd components including \(u^3\) cost nine units of 2-adic valuation. The \(s\) new simple primes and their feeders cost another \(3s\); there are \(k=a-8-3s\) available slots for even-exponent bases. The total odd-base count is \(a-2-s\), even as required. Fill and shield the remaining bases exactly as above, including 31, 43 and every other previously unassigned odd prime in a fixed or simple or feeder output.

This forces exact equality at all simple bases and at the prescribed repeated bases \(5^2\) and \(37^3\). Every repeated input-capacity bound holds, including the forced 5 budget with **no slack**. The abundancy can still be in \((2,2+\epsilon)\), the even-power outputs can have no small odd factors, and the repeated-prime mass and the Neon surplus can be arbitrarily large. The construction pays for 37 using the new prime \(u\), whose own exponent is available capacity. Closing these *incoming* chains at every repeated base remains a genuine global requirement. This example addresses a fixed prime actually present in the seed, whereas the arbitrary finite-modulus construction can keep those prescribed odd primes absent.

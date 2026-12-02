# Erdős 1052, surviving 139 branch

**New obstruction.** Write $a=v_2(n)$ and $e=v_{17}(n)$. Suppose $n$ is unitary perfect, 17 is its only odd prime divisor with multiplicity at least two, $4\mid e$, $a\equiv4\pmod8$, and $5,139,31,61,67,127,271\mid n$. Then $a\ge28$. Exactly one of the following holds.

* $277\mid n$, and at least one of 487, 541, 577 is absent.
* $277\nmid n$, all three of 487, 541, 577 divide $n$, and $a\ge36$.

These hypotheses cover the surviving H2. Its two additional conditions $3,5\nmid 17^e+1$ follow directly from $4\mid e$. They are unnecessary for the obstruction.

## Why the original five primes can coexist

Let $P$ be the simple odd primes other than 17. The unitary-product equation is
$$
(1+2^{-a})(1+17^{-e})\prod_{p\in P}(1+1/p)=2.
$$
Because $5+1=2\cdot3$ and $139+1=2^2\cdot5\cdot7$, both 3 and 7 belong to $P$. The nine forced simple primes $S=\{3,5,7,31,61,67,127,139,271\}$ contribute a product between 1.98387943 and 1.98387944. Its product with the two prime-power factors stays below two. The forced successors have no collision at a simple prime: 5 supplies 3, 61 supplies 31, and 139 supplies 5 and 7. Both 67 and 271 supply 17, whose valuation permits multiple contributions. If $p,q$ are odd primes and $q\mid p+1$, then $2q\le p+1$, so $q<p$. Ordinary successor edges cannot form a directed cycle.

## Proof of the new split

1. If $q\ne2,17$ is prime and divides $p+1$ for $p\in P$, the product equation puts $q\in P$. As $v_q(n)=1$, at most one $p\in P$ supplies $q$, and $q^2\nmid p+1$.
2. For a cutoff $N$, construct a finite superset $V$ of $\{p\in P:1\le p<N\}$ by increasing prime size. Remove candidates that violate closure, consume a simple prime twice, or supply a prime with a known different supplier.
3. The disjoint-chain estimate gives the following bound for **all** larger ordinary primes, where $J=5$:
$$
\prod_{p\in P\setminus V}(1+1/p)\le
\left(\frac{N+1}{N-1}\right)^{|V|}
\left(\frac{N+1}{N-3}\right)^J\frac{17^J}{17^J-5}.
$$
   This is the same analytic bound as in the checked H1 proof. Its domain is unbounded in $n$ and $p$. Combining it with the product over $V$ bounds the full product. Once $a\ge20$, the two seed factors together are at most $(1+2^{-20})(1+17^{-4})$.
4. With 277 absent, assuming 541 is absent gives eight terminal upper bounds below two at $N=200000$; assuming 577 is absent gives two more. The largest is less than 1.999898. For 487, use $N=15000000$ and also use 61 as the unique supplier of 31. Seventeen terminal bounds suffice, each below 1.999999. A separate exact replay uses 806 terminal bounds and a different branching order.
5. Adding **all four** of 277, 487, 541 and 577 to $S$ already gives a simple-prime product greater than 2.00228184; the two seed factors are greater than one. This proves the exclusivity of the split.
6. The sum of $v_2(p+1)$ over $S$ is 27. The unitary component $17^e+1$ contributes another factor of two. The right side of the unnormalized balance has 2-adic valuation $a+1$. Hence $a\ge27$, and the residue condition gives $a\ge28$. The three new primes in the second branch add $3+1+1=5$ more units, giving $a\ge32$ and thus $a\ge36$. The Lean source uses the slightly weaker direct inequalities $a\ge26$ and $a\ge31$, which have the same consequences modulo 8.

## Further ordinary-supplier consequences

These are written deductions, supported by the exact small-integer checks in `verify.py`. They are separate from the two Lean source files. An ordinary supplier of $q$ means a simple odd prime $p\mid n$ with $q\mid p+1$.

* With $277\mid n$, 277 itself requires an ordinary supplier of at least **8863**.
* With $277\nmid n$, **139, 487, 541, 577** all require ordinary suppliers of at least **4447, 15583, 4327, 1153**, respectively. A single larger prime could supply several different children.

Indeed, a fourth power modulo any of 139, 277, 487 and 541 has odd multiplicative order when it is a unit, since the 2-part of each prime minus one divides four. Neither seed can therefore supply these primes. For 577 the orders of 2 and 17 are 144 and 288. The first seed could supply 577 only if $a\equiv72\pmod{144}$, contrary to $a\equiv4\pmod8$. The other could supply it only if $e\equiv144\pmod{288}$, so $e/16$ would be odd. Then $257\mid 17^{16}+1\mid17^e+1$. The ordinary prime 257 would supply 3, already supplied by 5. Each required prime must therefore divide at least one $p+1$.

The short candidate lists for $p$ below the stated thresholds are in `finite-checks.json`. Multiples of 3, 5 or 7 in $p+1$ conflict with their fixed suppliers. A factor of 13 would force 13 into $P$, but 13 would then supply 7 in addition to 139. In the second branch 277 itself is excluded.

## Cloud validation handoff

Compile in the pinned Lean 4.33.1/Formal Conjectures environment used for H1. Exact-target dependencies in order:

1. `SupplierSplit.lean` directly imports `OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R1`. Intended declaration: `OMA.case139_supplier_split`.
2. `Supplier487.lean` imports the first file as module `SupplierSplit`. Intended declarations: `OMA.case139_must_277_or_487`, `OMA.case139_triple_split`, and the final `OMA.ThirdSupplier139.obstruction`.

The certificates and analytic helpers are included. Neither file imports the prior H1 proof. Both accept the five divisibilities as H2 does; the earlier H1 proves when those divisibilities hold.

`verify.py` parsed the actual two source files and checked their tables, witness primality, factorization obstructions and rational comparisons with exact integers. `replay487.py` independently replayed the 487 exclusion at its default cutoff. Hashes and outputs are in `finite-checks.json` and `replay487.log`. No local Lean compilation was performed for round 3. These arithmetic check results are distinct from a cloud Lean verdict.

## Remaining gap

H2 asks for a **uniform upper bound** on $a$ as $n$, $e$, and the other simple primes vary. Both surviving cases still allow new ordinary suppliers and eventual contributions from the two seeds. The forced divisors and new lower bounds do not give that uniform upper bound. Thus the reduction and global finiteness question remain open.

# Erdős 1052 — which unitary perfect numbers descend to 6?

Write $I(n)=\sigma^*(n)/n$ and call each full prime power $p^{v_p(n)}$ an atom. The following results start from the usual product formula $I(n)=\prod(1+1/A)$ over the atoms $A$. They allow arbitrary numbers of repeated odd prime powers. The finiteness question remains open. [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4)

## Exact classification for separate refinements

A move replaces one atom by at least two atoms of distinct bases, coprime to the untouched cofactor and with the same product of abundancy factors. Its reverse is a contraction.

**Theorem.** A unitary perfect number $N$ descends to 6 by single-atom contractions if and only if

$$
v_3(N)=1 \qquad\text{or}\qquad v_3(N)=2\ \text{and}\ v_5(N)=1.
$$

In the first case $N$ requires at most one contraction, in the second at most two. A primitive unitary perfect number (one with no such contraction), other than 6, must therefore have $v_3(N)=0$, $v_3(N)\ge3$, or $v_3(N)=2$ with $v_5(N)\ne1$. The condition for descending to 6 is sufficient as well as necessary. The condition for being primitive is only necessary.

**Flattening proof.** In a chain from an arbitrary seed $M$, label each new atom by the ancestor atom of $M$ that it replaced. At the end, the leaves in each block $B$ have product of abundancies $1+1/A$ for its original atom $A=p^a$. Conversely, such a partition of the final atoms suffices. For every block its denominator identity forces $A\mid\prod B$, so it contains one leaf of base $p$. A nonsingleton block has every leaf strictly larger than $A$, since every other abundancy factor is greater than 1. Its $p$-leaf thus has exponent $>a$. No block contains another seed base, since that base occurs in its own block and the final bases are distinct. Consequently the nontrivial blocks can be expanded directly and in any order. This proves equivalence even if the original history contained very many moves.

For the seed 6, the block descended from 3 is odd. Its index is $4/3$. If its atoms are $x_i$ then $3\prod(x_i+1)=4\prod x_i$. The left side can have at most two even factors because the right side has 2-adic valuation 2. A singleton is 3. For two atoms $x,y$ one obtains $(x-3)(y-3)=12$ with both factors positive even integers, forcing $\{x,y\}=\{5,9\}$. This proves necessity. Conversely take the stated odd block; all remaining atoms have index $2/(4/3)=3/2$ and give the block descended from 2. This is the claimed classification. In particular $3\mid N$ alone does not encode the support restrictions for this type of descent.

**Frozen atoms at other seeds.** For any odd seed atom $A$, its descendants are all odd in an even seed. Hence the number of leaves is at most $v_2(A+1)$. Every $A\equiv1\bmod4$ remains the exact same full prime power in every descendant. Odd atom blocks of index $1+1/A$ also have only finitely many possibilities for each fixed $A$. Sort the leaves; for each remaining target $u>1$ and remaining length $r$ the next leaf $x$ obeys $u\le(1+1/x)^r$, giving a finite first choice, then recurse. Equality with the target before the last leaf precludes any further leaf. The binary atom has no such parity bound. The odd three-leaf identity $I(25\cdot49\cdot13)=8/7$ shows why one must allow interactions among repeated leaves.

## What simultaneous refinements change

If a move may raise several old exponents simultaneously and add fresh primes, with only the combined index required to stay fixed, any two unitary perfect numbers $M\mid N$ give one such move. For a proper pair some fresh prime must be added, since raising exponents without adding support strictly decreases every changed factor. Thus all $3\mid N$ descend to 6 in this broader sense. Global divisibility descent always terminates at a minimal unitary perfect divisor, but a proof that 6 is its sole minimum would be precisely a proof that 3 divides every unitary perfect number. Even that would still leave potentially infinitely many direct successors of 6.

There is an actual distinction within the five known numbers. Wall's fifth number $W$ is a multiple of 87360. In 87360 the full 5-atom is 5, while in $W$ it is 625. The frozen-atom theorem forbids any chain of single-atom refinements from 87360 to $W$. They are related by one simultaneous move. This is a counterexample to factoring every simultaneous move into separate single-atom moves. It can be checked directly from Wall's published factorization. [Wall](https://doi.org/10.4153/CMB-1975-021-9)

## Reachability and boundaries of odd blocks

Use the actual directed graph $p\to q$ if $q\mid p^{v_p(N)}+1$. Fix any nonempty subset $T$ of odd bases. Let $B$ be the product of its full atoms. Let $J$ be the product, **with multiplicities**, of prime powers supplied from outside $T$ to vertices in $T$. Let $O$ be the corresponding odd product supplied from $T$ to outside. Set $h=\sum_{p\in T}v_2(p^{v_p(N)}+1)$.

The exact boundary identity and its strict inequalities are

$$
I(B)=\frac{2^hO}{J},\qquad (J,2O)=1,\qquad 2^{h-1}O<J<2^hO.
$$

Internal odd valuations cancel because incoming valuations at $q$ sum to $v_q(N)$ for each odd $q$. The supports of $J$ and $2O$ are disjoint. Finally $1<I(B)<2$ follows by multiplying a nonempty proper subset of the full index-2 product. In particular $1<J$, so every nonempty odd vertex set has an incoming edge. All primes are reachable from 2, and all odd vertices point back to 2. The full graph is strongly connected. Reachability is a support statement; it supplies no partition into refinement blocks.

For an odd block to contract to an odd atom, its reduced fraction must be $(A+1)/A$. Equivalently,

$$
2^h O=J+1,\qquad J\text{ a prime power}.
$$

This is an exact test. The reduced denominator forces $A=J$, and $J\mid B$ automatically. For a nonsingleton all leaves are larger than $J$. Since $J$ is a prime power, all external odd supply enters the block at one vertex. Its odd outgoing product $O$ is exactly the odd part of $J+1$.

**A uniform classification of odd binary contractions.** If $v_2(J+1)=2$, every nontrivial odd block descended from $J$ has exactly two leaves. More generally, for any odd prime power $J=p^a$, every two-leaf odd expansion raises the $p$-atom to $p^{a+t}$ and has other leaf $Y$ with $(p^t-1)(Y-p^a)=p^a+1$. Thus $p-1\mid2$ and $p=3$. Reducing $3^a+1$ modulo $3^t-1$ gives $3^{a\bmod t}+1$, so $3^t-1\le3^{t-1}+1$ forces $t=1$. Consequently the only possible odd binary parents are $3^a$ with $a$ odd, with children $3^{a+1}$ and $(3^{a+1}+1)/2$ whenever the latter is a prime power on a fresh base. In particular every nontrivial contraction of an odd block in a number coprime to 3 needs **at least three leaves**, and its contracted base power satisfies $J\equiv7\bmod8$. More generally the same holds in any number where 3 has odd exponent, since the retained 3-child of every binary odd contraction has even exponent. This is a restriction on odd contractions at arbitrary repeated atoms, independently of the even block.

The quotient graphs for $W$ and 87360 therefore cannot settle ancestry by reachability alone: both are strongly connected. In $W$ the odd cut $\{313,157\}$ has one external entry and one external odd exit, with $J=313,\ O=79,\ h=2$. Its defect is $316-313=3$, ruling out contraction even though it has the right one-entry graph shape.

## Verification and the missing root bound

The local standard-library Python program enumerates every subset of full atoms for single contractions, every divisor for simultaneous contractions, and every nonempty odd cut for the boundary law. Exact results for the five factorizations are:

| Number | Proper single-contraction parents | All proper unitary-perfect divisors |
|---|---|---|
| 6 | none | none |
| 60 | 6 | 6 |
| 90 | 6 | 6 |
| 87360 | 6, 60 | 6, 60 |
| Wall's $W$ | 6 | 6, 60, 87360 |

Source for the parent's cloud validation: `work/round3/descent/Descent.lean`, importing only `Mathlib`. In namespace `OMA.UnitaryDescent`, `Block A L` is $A\prod_{x\in L}(x+1)=(A+1)\prod_{x\in L}x$. The main list-level theorem is `seed_six_partition`: assuming all entries of $O$ are odd and exceed 1, and the full product for lists $E,O$ has index 2, it proves `(Block 2 E ∧ Block 3 O) ↔ O = [3] ∨ O = [5,9] ∨ O = [9,5]`. The auxiliary `rigid_odd_block` proves `Block (4*k+1) L → L = [4*k+1]` when all entries are odd. The intended bridge to the root uses the full prime-power list and the standard product formula. The supplied file formalizes the block algebra. Graph reachability, flattening, and conclusions about all $N$ are paper proofs. This worker has run only Python for this assignment; cloud compilation is coordinated by the parent.

The three remaining valuation branches may still contain primitive numbers, and there is no uniform bound on the even-root block of descendants of 6. A finite primitive set alone would not bound the number of descendants. No root proof or disproof follows.

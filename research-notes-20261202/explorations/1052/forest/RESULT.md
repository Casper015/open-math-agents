# Erdős 1052 — seed support and simple leaves

## Cloud handoff

The source is SeedSupport.lean in this directory. Its only import is Mathlib. The public theorem is UnitaryForest.seedSupport_parity. The statement uses $d=\gcd(a,h)$ and $k=a/d$. For positive $a,h$, if $D\mid 2^a+1$ and every prime of $D$ divides $2^{2h}-1$, then even $k$ implies $D=1$, and odd $k$ implies $D\mid(2^d+1)k$. Validation of this draft is assigned to the parent's cloud run.

For each prime $p\mid D$, we have $p\mid 2^{2a}-1$ and $p\mid 2^{2h}-1$. The gcd of those two numbers is $2^{2d}-1$. Meanwhile $p\nmid 2^a-1$, since $p$ is odd and divides $2^a+1$. Since $d\mid a$, this excludes $p\mid 2^d-1$, leaving $p\mid 2^d+1$. If $k$ is even, $2d\mid a$, giving a contradiction. If $k$ is odd, odd-prime LTE gives $v_p(2^a+1)=v_p(2^d+1)+v_p(k)$. This proves the divisor statement. The core Mathlib lemmas are Nat.pow_sub_one_gcd_pow_sub_one and padicValNat.pow_add_pow.

For odd $k$ one can also describe the maximal such $D$ exactly. Set $K=2^d+1$. Every prime of $K$ divides both $2^a+1$ and $2^{2h}-1$. Hence the maximal $D$ equals $K$ times the part of $k$ supported on primes of $K$. For even $k$ it is 1. The Python check computes the maximal supported divisor independently by gcds and verifies this formula for $1\le a\le512$, $1\le h\le128$. The large-divisor comparison in the parent argument is separate.

## Keeping the seed roots in the simple-leaf abundance bound

Write $N=2^a\prod_p p^{e_p}$ and let $S$ consist of the odd primes with $e_p=1$. Put an edge $r\to p$ when $r,p\in S$ and $p\mid r+1$. The valuation at a simple target in $\sigma^*(N)=2N$ is exactly one across all suppliers. Each target therefore has at most one simple parent, and $r\ge2p-1$ along an edge. This gives a forest. Its roots receive their single copy from $2^a+1$ or a repeated component's plus-one value.

Take any antichain $R$, let $V$ be its descendants including $R$, and let $L$ be their terminal leaves. At each nonleaf $x$ select its smallest simple child $p_x$. Write $B$ for the vertices with two or more distinct simple children. Then

$$
\prod_{v\in V}(1+1/v)\ \le\
\prod_{\ell\in L}\frac{\ell+1}{\ell-1}
\prod_{r\in R}\frac{r-1}{r}
\prod_{x\in B}\frac{p_x}{p_x+1}.
$$

This retains a discount for each individual root. For seed roots the middle product is $\varphi(\prod r)/\prod r$.

**Proof.** The selected edges partition $V$ into disjoint chains. Their bottoms are exactly $L$, and their tops include every member of $R$. Thus each root can be matched to a distinct terminal leaf along its own chain. Set $A(z)=(z+1)/(z-1)$ and $B_0(z)=(z-1)/z$. Multiplying $1+1/z=A(z)B_0(z)$ gives the exact product of bottom factors $A$, top factors $B_0$, and one factor per selected edge:

$$
A(x)B_0(p_x)=1-\frac{x-2p_x+1}{p_x(x-1)}\le1.
$$

At a branch, $(x+1)/2$ is divisible by two distinct primes at least $p_x$, so $x+1\ge2p_x^2$. Thus $(p_x+1)(x-2p_x+1)-p_x(x-1)=x+1-2p_x^2\ge0$. The edge factor is at most $p_x/(p_x+1)$. Dropping the top factors outside $R$ and the remaining edge factors gives the stated inequality. For $87360$ and both seed roots 5 and 13 there is equality: the paths are $5\to3$ and $13\to7$. This refinement and the next bound are written proofs.

## A scale-by-scale bound independent of the binary and repeated exponents

Let $P$ be the **bases** of the repeated odd components and $s=|P|$. For $m\ge1$, the simple primes in $[2^m+1,2^{m+1}+1)$ form an antichain: parent minus one is at least twice child minus one. Match to distinct descendant leaves as above. For each matched leaf $\ell$, the even integer $\ell+1$ is supported on $\{2\}\cup P$ and is at most $2^{m+1}$. After subtracting one from its 2-adic exponent, its valuation vector has $s+1$ coordinates and total at most $m$. Distinct leaves give distinct vectors. Hence

$$
\#\{p\in S:2^m+1\le p<2^{m+1}+1\}\le {m+s+1\choose s+1}.
$$

This also bounds any antichain with labels less than $2^{m+1}+1$, including the simple seed roots up to that threshold. For the actual set $P$, a sharper bound is the number of primes $\ell<2^{m+1}+1$ with $\ell+1$ supported on $\{2\}\cup P$. The simple-prime tail satisfies

$$
\log\prod_{p\in S,\ p\ge2^m+1}(1+1/p)
\le \sum_{j\ge m}2^{-j}{j+s+1\choose s+1}.
$$

For $m\ge2s+1$, successive terms have ratio $(j+s+2)/(2j+2)\le3/4$. The right side is then at most $4\cdot2^{-m}{m+s+1\choose s+1}$. This is uniform even in the identities of the $s$ repeated primes. It controls the abundance of arbitrarily large simple primes without an upper bound on $a$. It does not bound the largest occupied scale or the depth of every simple chain. The missing ingredient is uniform control of a sufficiently large divisor of $2^a+1$ supported on a bounded period.

## Existing results

The registry marks fixed-$v_2$ finiteness and the classification of the squarefree odd part as proved. Its unrestricted fixed repeated-core step remains open. [Registry](https://lefttosolve.com/p/Erdos1052.erdos_1052)

Graham uses unique parents, Mersenne leaves and an inverse-chain Euler product. Hargrave's general decoupling theorem, Proposition 4 on roots versus leaves, and peeling and compactness results already cover those mechanisms. The fixed-core registry reduction R2.H2.R6 also bounds non-Mersenne paths by using divisors of the core. The explicit root and branch factors and the displayed band and tail bounds are refinements of these arguments; there is no assertion of literature-wide priority. [Graham](https://www.fq.math.ca/Scanned/27-5/graham.pdf) · [Hargrave's deposited statement](https://zenodo.org/api/records/24713536/files/STATEMENT.md/content)

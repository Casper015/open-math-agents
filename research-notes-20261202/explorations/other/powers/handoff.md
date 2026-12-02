# mo-406938 — fixed-base gaps and the scaling of the near miss

The target asks for five pairwise distinct integers greater than one satisfying $a^b+b^c+c^a=d^e$. I did not find a witness or an unrestricted nonexistence proof. I obtained effective finiteness for every fixed pair $a,b$, and an all-exponent exclusion through $s=10^{20}$ on $(a,b,c)=(2s,6s,3s)$. [Original question](https://mathoverflow.net/questions/406938/does-the-equation-abbcca-de-have-solutions-in-mathbb-n)

## A uniform gap above a power of a fixed base

**Theorem.** Fix integers $b,m\ge2$. Put $x=b^c$ and let $G_{b,m}(c)$ be the least *positive* difference $d^e-x$ with $d\ge2$ and $e\ge m$. Then

$$
\lim_{c\to\infty}\frac{\log G_{b,m}(c)}{c\log b}=1-\frac1m.
$$

In particular, for every $\epsilon>0$, all sufficiently large $c$ exclude any perfect power of exponent at least $m$ in $(x,x+x^{1-1/m-\epsilon}]$. The outer exponent may vary independently of $c$. The upper estimate comes from the first $m$-th power strictly above $x$, at distance $O_m(x^{1-1/m})$.

**First bound the exponent.** Suppose $0<R=d^e-x\le x^{1-\delta}$ for fixed $0<\delta<1$. Multiplicatively dependent positive integers $b,d$ are powers of a common integer $t\ge2$, by unique prime factorization. Two distinct powers of $t$ differ by at least the smaller one, so this case is excluded. Otherwise apply Laurent's Corollary 2 with $D=1$, table parameter 10, constant 25.2, and $L_u=\max(1,\log u)$. For $\Lambda=e\log d-c\log b=\log(1+R/x)$ it gives

$$
\log\Lambda\ge -25.2 L_bL_d
\max\{10,\log(c/L_d+e/L_b)+0.38\}^{2}.
$$

Here $\Lambda<x^{-\delta}$, $c/L_d+e/L_b\le2e/\log b$, and $L_d\le\log d/\log2\le2\log x/(e\log2)$ since $x<d^e<2x$. Consequently

$$
e\le\frac{50.4L_b}{\delta\log2}
\max\{10,\log(2e/\log b)+0.38\}^{2}.
$$

This gives an effectively computable bound on $e$ depending only on $b,\delta$, since the right side grows like $(\log e)^2$. The normalization of the two integer coefficients by the opposite logarithmic heights in Laurent's estimate is essential to remove $c$. [Laurent, *Linear forms in two logarithms and interpolation determinants II*, Corollary 2 and Table 1](https://doi.org/10.4064/aa133-4-3)

**Then exclude each fixed exponent.** Write $c=et+r$, $0\le r<e$, $Q=b^t$, and $\alpha=b^{r/e}$. Then $x=(\alpha Q)^e$ and

$$
0<d/Q-\alpha\le \alpha R/(e x).
$$

If $R\le x^{1-1/e-\epsilon}$, the upper bound is $O_{b,e}(Q^{-1-e\epsilon})$. For rational $\alpha$, distinct rationals with denominator dividing $Q$ are at distance at least $1/(\operatorname{den}(\alpha)Q)$ from it. For irrational $\alpha$, apply Ridout's theorem to $d/Q$ in lowest terms. Its reduced denominator $Q'\le Q$ uses only primes dividing $b$. All sufficiently large $Q$ give error $<(Q')^{-1-e\epsilon/2}$, and Ridout allows only finitely many such reduced fractions. A fixed fraction distinct from $\alpha$ cannot give error tending to zero. Both cases exclude all sufficiently large $t$. Taking $\delta=1/m$ in the preceding exponent bound leaves finitely many $e,r$, and $1-1/m\le1-1/e$ for $e\ge m$. This proves the lower estimate. [Ridout, *Rational approximations to algebraic numbers*](https://doi.org/10.1112/S0025579300001182)

**Application to the cyclic sum.** For fixed $b,m$ and $0<\epsilon<1-1/m$, there is no solution with $e\ge m$, $c$ sufficiently large, and

$$
a\log c\le(1-1/m-\epsilon)c\log b.
$$

Indeed $a=O_b(c)$, so $a^b$ grows at most polynomially in $c$, and $a^b+c^a\le x^{1-1/m-\epsilon/2}$ eventually. Set $m=2$ for all exponents. If $b=2$, distinctness gives $e\ge3$ and improves the threshold from $1/2$ to $2/3$. If $\{a,b\}=\{2,3\}$, it gives $e\ge4$. The sharpness of the exponent above concerns arbitrary nearby powers, not the special cyclic remainder.

**Effective fixed-pair corollary.** For every specified $a,b\ge2$ the finite set of $c$ giving a perfect power is effectively computable in principle. The near-sharp threshold above uses Ridout and supplies no numerical cutoff. For the polynomial remainder $R=c^a+a^b$, there is a separate effective argument:

1. For effectively large $c$, $R\le x^{1/2}$ and $R<p^{c v_p(b)}$ for each $p\mid b$. The first part of the proof bounds $e$ effectively with $\delta=1/2$.
2. Let $g$ be the part of $d$ supported on primes of $b$. For every $p\mid b$ one has $e v_p(d)<c v_p(b)$, since otherwise $p^{c v_p(b)}$ would divide $R$. It follows that $g^e\mid x$ and $g^e\mid R$. Put $X=x/g^e$ and $z=d/g$. Then $X\ge x/R$, $X$ is supported on primes dividing $b$, $z$ is coprime to $b$, and $z^e-X=R/g^e>0$. For large $c$ both $X$ and $z$ exceed 1.
3. For each fixed $e$ in the effective finite list, Bugeaud's fixed-exponent estimates give an effective $\kappa>0$ such that $\log|z^e-X|\ge\kappa\log X$ for sufficiently large $X$. Take the minimum over the list. Thus $R\ge(x/R)^\kappa$, impossible for effectively large $c$ because $R$ is polynomial and $x=b^c$. The division by $g^e$ verifies the coprimality hypothesis even when the original $d,b$ have common factors. [Bugeaud, *On the difference between perfect powers and integral S-units*, §2, estimates (2.1) and (2.3) in the published version](https://arxiv.org/abs/2604.27490)

This strengthens the earlier fixed-$a,b,e$ spacing result. No practical cutoff or complete search of an individual fixed pair is claimed.

## An explicit test of the scaling construction

The cyclic triple $(2s,6s,3s)$ produces

$$
S_s=(2s)^{6s}+(6s)^{3s}+(3s)^{2s}.
$$

At $s=1$, $S_1=17^2$ repeats the input 2 as the exponent. For $s\ge2$, thehalvo's earlier square lemma rules out even outer exponents. Its Lean proof is reproduced with attribution in the local verification file.

**Necessary shape.** For $s\ge14$, if $S_s=d^e$, then every prime $q\mid e$ satisfies $q\ge5$, $q\nmid6s$, and

$$
s=t^q\quad(3\nmid s),\qquad\text{or}\qquad 3s=t^q\quad(3\mid s)
$$

for some $t\ge2$. To prove this, set $T=(2s)^{6s}$. The ratios of the two smaller terms to $T^{2/3}$ are $(27/(2s))^s$ and $(9/(16s^2))^s$. For $s\ge14$ the former is at most $(27/28)^{14}<2/3$ and the latter is $<1/3$. If $q\ge3$ divides $6s$, then $T=u^q$ and $(u+1)^q-u^q\ge u^{q-1}\ge T^{2/3}$. Therefore $S_s$ cannot be a $q$-th power. For $p\mid s$ the third summand is uniquely smallest in $p$-adic valuation. Direct comparison of the three valuations gives

$$
v_p(S_s)=2s\big(v_p(s)+\mathbf1_{p=3}\big).
$$

Consequently $q\nmid 6s$ must divide $v_p(s)+\mathbf1_{p=3}$ for every $p\mid s$. Factoring $s$ gives the two stated possibilities.

**Every fixed exceptional $q$ allows only finitely many scales.** Write $s=t^q/h$ with $h=1$ or $3$, and $6s=qk+r$. Here $1\le r<q$ because $q\nmid6s$. Put $Q=t^{6s}(2/h)^k$. This is an integer, since $3\mid t$ when $h=3$ and $k\le6s$. Then $T=(\alpha Q)^q$ with $\alpha=(2/h)^{r/q}$ irrational by its valuation at 2. If $S_s=D^q$, along any fixed $h,r,q$ the error satisfies

$$
0<D/Q-\alpha\ll_q (S_s-T)/T=Q^{-q/2+o(1)}.
$$

Indeed $\log Q=(6/q+o(1))s\log s$, whereas $\log((S_s-T)/T)=(-3+o(1))s\log s$. Since $q\ge5$, the approximation exponent exceeds 2. Roth's theorem, after reducing the fractions as above, rules out all sufficiently large $s$ for each fixed $q$. In particular, for every $\eta>0$ only $O_\eta(X^\eta)$ scales up to $X$ can work. Discard the finite possibilities for $q\le K$ and count at most $O(\log X)(3X)^{1/K}$ pairs for the larger $q$, choosing $K>2/\eta$. This estimate is ineffective. [Roth, *Rational approximations to algebraic numbers*](https://doi.org/10.1112/S0025579300000644)

**Finite computation.** The local script exhausts all necessary $(t,q)$ with $s\le10^{20}$ and also tests $2\le t\le512$ for each prime $5\le q\le131$. These ranges cover 23,275 pairs in total, including 9,443 in the complete scale range. The largest tested scale has 355 digits. For each pair a trial-division-certified prime $P\equiv1\bmod q$ gives nonzero $S_s\bmod P$ with $S_s^{(P-1)/q}\not\equiv1\bmod P$. Each exclusion used one of the first seven eligible primes. Testing the two shapes only requires the $3\mid t$ branch to use $h=3$, and $t^q\le3\cdot10^{20}$ bounds $q$ in the complete range. GMP independently checks all $1\le s<14$ and returns only $s=1$ as a perfect power. These tests prove a bounded exclusion on this ray. They do not sample or certify a general three-dimensional box.

## Remaining gap

The fixed-base theorem allows isolated solutions below its cutoff and does not control simultaneous growth of all three bases. The scaling argument allows very sparse candidates with unbounded exceptional prime exponent. Neither establishes the existential statement or its negation. The two cited approximation theorems and the applications in this note are paper arguments. The local Lean checks cover the square obstruction and an elementary consecutive-power gap.

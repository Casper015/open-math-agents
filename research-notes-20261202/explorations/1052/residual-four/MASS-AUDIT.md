# Independent audit of the three-prime head in the rank-four screen

**Verdict.** Let $N$ be unitary perfect, $a=v_2(N)\ge24$, $F=2^a+1$, and $S=\operatorname{supp}(N/(2^aF))$. Write $p<q<r$ for the first three primes in $S$. Then

$$
D_3=\sum_{s\in S\setminus\{p,q,r\}}\frac1s>\frac1{4096}.
$$

The proof allows arbitrarily many primes after $r$. In particular, at exact rank four the fourth prime is strictly below 4096. Deleting any other three residual primes leaves at least as large a reciprocal sum. This audit concerns the analytical exclusion and its finite head certificate.

## The two prerequisites and the triple list

Write $D_j$ for the reciprocal sum after dropping the first $j$ residual primes. The one-exception bound used here is $D_1\ge(1-7/2^a)/17$. To check it, suppose $D_1<1/17$. For the smallest residual prime $p$, the combined index of the $p$-row and external rows whose odd successor part is a power of $p$ is below $7/4$:

- At $p=3$, no external row has odd part 1. The possible component values at odd parts 3 and 9 are 5, 11, 17 and 35. The last is composite on two bases. The first three require different $v_2(a)$, so together they cost at most $6/5$. The reciprocal-successor sum for higher powers is at most $1/24$. The resulting index including the 3-row is at most $192/115$.
- At $p=5$, 3 is outside the residual support. Thus the exponent at 5 is even, since an odd exponent would send 3 into the residual. The external row with odd part 1 can only be 3. The other external reciprocal-successor sum is at most $3/16$. The index is at most $128/75$.
- At $p\ge7$ the same computation with the $p$-row bounded by $8/7$ gives $256/147$.

All other external rows have reciprocal-successor sum at most $(9/8)D_1/(1-D_1)$, and other residual rows have index at most $1/(1-D_1)$. Including the binary factor gives $2\le(7/4)(1+2^{-a})/(1-17D_1/8)$. This proves the stated bound; when $D_1\ge1/17$ it already holds.

For the second prerequisite the independent implementation **reproves** $D_2>1/1200$ at $a\ge24$. Assuming $D_2\le1/1200$ and putting $c=(1-7/2^{24})/17$, one has $q\le1/(c-1/1200)<18$. It runs the interval argument below with two distinguished primes, $L=1000$, and tail reciprocal budget $1/1200$, without using any residual-capacity cuts. The maximum upper endpoint is strictly below 2, as tabulated below. This step uses a general tail of primes; the bound is not inferred from a result restricted to exact rank three.

Now assume $D_3\le D=1/4096$. Necessarily

$$
\frac1q+\frac1r+D\ge c,\qquad
\frac1r+D>\frac1{1200}.
$$

In particular $q\le2/(c-D)=570425344/16707577<35$ and $r<1/(1/1200-D)=307200/181<1698$. The independent prime enumeration using these bounds gives the same 4,172 triples as the original list ending at 2499. The non-strict first comparison and strict second comparison also cover equality at $D_3=D$.

## Exhaustive factor accounting

Let $H$ be the two or three distinguished primes, $L$ the short-component cutoff, $D$ the assumed upper bound on the remaining reciprocal sum, and $L+1<1/D$. For an odd base $\ell$, put $X=\ell^{v_\ell(N)}$ and $X+1=2^b u$ with $u$ odd. The odd balance is $\prod_\ell u=N/(2^aF)$. In particular every prime factor of $u$ is residual. An external base lies in the seed and has $b=1$ or $2$ by R14. Its Euler factor is $(1-1/(X+1))^{-1}$.

| Rows | Head or upper bound |
|---|---|
| Binary row | $1+2^{-24}$. This row is always omitted from the exact head. |
| Distinguished residual bases | If $X\le L$, its successor $X+1<1/D$ can only use $2$ and $H$. Include this full power as a head option. For an omitted row with $X>L$, use $1+1/L$. Reserving $(1+1/L)^{\#H}$ even for selected rows is conservative. |
| Remaining residual bases | Their combined multiplier is at most $1/(1-D)$ since $\prod_s(1-1/s)\ge1-\sum_s1/s$. |
| External rows with $u$ supported on $H$ and $X\le L$ | Group eligible full prime powers by base and by the required $t=v_2(a)$. The condition $\ell\mid F$ implies $v_2(\operatorname{ord}_\ell(2))=t+1$. At most one power per base is selected. The extra empty external class covers every order class not represented. |
| External rows with $u$ supported on $H$ and $X>L$ | Reciprocal-successor sum at most $U=\sum_{c'=2,4}\sum_{u\ H\text{-smooth},\,c'u>L+1}1/(c'u)$. Subtracting all small values from the full geometric series in the original program is equivalent, including subtraction of ineligible small values. |
| External rows with $u$ divisible by a remaining residual prime | Reciprocal-successor sum at most $V=G D/(1-D)$, where $G=(3/4)\prod_{p\in H}(1-1/p)^{-1}$. Expanding $\sum_{j\ge1}D^j$ dominates the reciprocal sum of all nontrivial tail-prime monomials, independently of their number and exponents. |

Every real external component contributes once: $X+1=c'u$ specifies its full prime power, which is unique among distinct bases. The upper series may include spurious integers. For both external tails, $\prod(1-t_i)\ge1-\sum t_i$ bounds their Euler products by $(1-U)^{-1}$ and $(1-V)^{-1}$. The program checks $U,V<1$ for each case. Thus an actual head of index $h$ must satisfy $h<2\le hM$ with

$$
M=\frac{(1+2^{-24})(1+1/L)^{\#H}}{(1-D)(1-U)(1-V)}.
$$

Strictness on the left follows from the omitted binary row. These bounds also cover overlaps between the distinguished bases and the seed.

## Which capacity cuts are valid

For each selected distinguished row $p^e$, the *total* number of copies of $p$ in all odd successors equals $v_p(T)= e-v_p(F)$. At a represented order class $t=v_2(a)$, if $\operatorname{ord}_p(2)=2^{t+1}$, then $2^{2^t}=-1\bmod p$. Since $a/2^t$ is odd, $p\mid F$. Reserve one copy for the seed. If $e=1$ the selection is impossible, because $p$ is residual and hence $v_p(T)>0$. Otherwise the selected successors collectively use at most $e-1$ copies. In every other case it is safe to allow $e$ copies. The sentinel reserves none, so it works even when its actual $t$ would force a seed.

This test must count successors of the selected distinguished rows as well as the selected external rows. It must apply only when the distinguished full power was selected. The original code does both. Unselected rows can only consume additional nonnegative valuations.

The independent test forms the product of selected successors. Forbid divisibility by $p^e$ when one seed copy was reserved, and by $p^{e+1}$ otherwise. This uses integer divisibility in place of the original recursive budget subtraction.

## Exact replay and margin

| Assumed tail budget | Distinguished sets | Set/order cases | Raw head choices before filtering | Largest feasible $hM$ with $h<2$ |
|---|---:|---:|---:|---|
| $D_2\le1/1200$ | 15 | 62 | 2,356 | $15843913140973744827/7928524823177600000$ |
| $D_3\le1/4096$ | 4,172 | 17,996 | 80,533,832 | $11196505601272658510784/5610455535807255859375$ |

The worst three-prime case has $(p,q,r)=(3,7,127)$, $v_2(a)=1$, and head components $3,5,7,13,127$, with $h=16384/8255$. Its endpoint misses 2 by exactly $24405470341853207966/5610455535807255859375>0.00434999$.

The replay generates all short odd prime powers directly, obtains order classes by visiting the powers of 2 until their first sign $\pm1$, and sums the geometric tails directly **above** the cutoff. It splits the external base groups in half. For each left selection it binary-searches the sorted right products for the largest one strictly below $2/h_{\rm left}$, with the distinguished factors included in $h_{\rm left}$. It then scans downward for a feasible capacity vector. Stopping at a previous global maximum is exact because further endpoints can only decrease. All comparisons use integers or rational numbers.

Run `python3 -B independent_mass.py`. The program imports only the Python standard library. Its output is saved as `independent-mass.json`. I also reran the original `probe_mass.py 3500 4096 24 /dev/null`, which reported `4172 0 []`. Audited SHA-256 for `probe_mass.py` is `d8e9b7df8f4acf0a27100b32b62607af73d7aaef7cc9c3fdc2c5bf501fefa4e9`; for its imported `../residualmass/intervals.py` it is `a2a50fe9a54b60b2aab37d12ad56db1a31aa1bfbaa083d8b0b5874d1e986c04b`. This is an exact finite arithmetic certificate for the stated analytical implication, with no Lean compilation.

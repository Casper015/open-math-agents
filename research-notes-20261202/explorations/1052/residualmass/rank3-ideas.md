# Rank-three residual support — independent analytical audit

**Conclusion.** For a unitary perfect number let $a=v_2(N)$, $F=2^a+1$, $m=N/2^a$ and $T=m/F$. Assume that the distinct prime divisors of $T$ are $p<q<r$. The two runs of the parent's interval screen are valid on their declared small-pair domain. A separate estimate covers all $q\ge37$. Together they imply

$$
a\ge12\ \Longrightarrow\ r<1200,\qquad
a\ge8,\ q\ge37\ \Longrightarrow\ r<82,\qquad
\boxed{a\le31}.
$$

These results prove finiteness at residual rank three, using the classical finiteness theorem at fixed $a$. An exact classification of the survivors is a separate finite computation. This audit does not use that computation or the proposed bound $q<1810$.

## Why every factor is covered

For each odd prime base $\ell\mid N$, write $X=\ell^{v_\ell(N)}$ and $X+1=2^b u$ with $u$ odd. The exact unitary equation gives $T=\prod u$, so $u=p^i q^j r^k$. Every external base $\ell\notin\{p,q,r\}$ divides $F$ and has $b\in\{1,2\}$ by R14. Its entire row contributes $(1-1/(X+1))^{-1}$. No tuple $(b,i,j,k)$ occurs twice, since it specifies $X$ and full prime powers on distinct bases are distinct. All order tests below concern the multiplicative order of **2 modulo the base** $\ell$.

Fix $L,R,A$ with $r\ge R>L+1$ and $a\ge A$. The following partition applies whether or not a residual prime also divides $F$.

| Row | How it is counted |
|---|---|
| Binary row | At most $1+2^{-A}$, reserved in the multiplier. |
| Residual base $r$ | At most $1+1/R$, regardless of its exponent. |
| Residual bases $p,q$ | When $X\le L$, $X+1<r$ and can only have prime divisors $2,p,q$. All these eligible full powers are head options. When $X>L$ the factor is at most $1+1/L$. Reserving $(1+1/L)^2$ even when one or both rows occur in the head enlarges the interval. |
| External row, $k=0$, $X\le L$ | Generate $X=2^b p^i q^j-1$. Keep only odd prime powers on bases outside $p,q$. The base cannot be $r$ since $X<r$. If $\ell\mid2^a+1$, its order is even and $v_2(\operatorname{ord}_\ell 2)-1=v_2(a)$. Thus all external head rows belong to a single order class. The search selects at most one full power per base. |
| External row, $k=0$, $X>L$ | Bound the sum of $1/(X+1)$ by $U$. It is the full geometric sum $(3/4)pq/((p-1)(q-1))$, less the reciprocal weights of **all** generated $X\le L$. Subtracting ineligible small values, including $X=1$, is correct because the sum is only over $X>L$. |
| External row, $k\ge1$ | Bound the sum of $1/(X+1)$ by $V=(3/4)pq/((p-1)(q-1)(R-1))$. This sums every $(b,i,j,k)$ with $k\ge1$. |

The order assertion follows from $\operatorname{ord}_\ell(2)\mid2a$ and $\operatorname{ord}_\ell(2)\nmid a$. The unrepresented order classes all have empty external head and are covered by the sentinel. The residual head groups have disjoint keys from the external groups. Neither primality tests nor the order test impose any restriction on the dyadic cost of a residual row.

For weights $t_i\in[0,1)$, $\prod(1-t_i)\ge1-\sum t_i$. With $U,V<1$, the total multiplier left after the head is bounded by

$$
M=\frac{(1+2^{-A})(1+1/R)(1+1/L)^2}{(1-U)(1-V)}.
$$

If $H$ is the actual head product, $H<2\le HM$. Strictness at the left holds even at an exact endpoint, since the unselected binary row has factor strictly greater than 1. In the parent's depth-first search, skipping all remaining groups gives a permissible head; multiplying the best remaining factor in each group bounds every continuation. Its three pruning/acceptance comparisons have the correct strictness. The independent replay below makes none of those pruning decisions.

## Independent interval replay

Audited file: `intervals.py`, SHA-256 `a2a50fe9a54b60b2aab37d12ad56db1a31aa1bfbaa083d8b0b5874d1e986c04b`. I generated the head by trial-dividing the bases and enumerating their powers, found the order class by waiting for the first sign $\pm1$, summed the beyond-cutoff geometric tail directly, and tested the Cartesian product of all choices without pruning. The two runs gave:

| $(L,R,A)$ | Pairs | Pair/order cases | Heads | Heads $H<2$ | Largest $HM$ over $H<2$ |
|---|---:|---:|---:|---:|---|
| $(1000,1200,12)$ | 45 | 164 | 3130 | 3124 | $619053489602581910877/309708000905375000000$ |
| $(2000,2100,8)$ | 45 | 169 | 6008 | 6002 | $7943016779067298683447/3978015962079554687500$ |

Both maxima are strictly less than 2. Both occur at $(p,q)=(3,7)$, $v_2(a)=1$, with head component values $3,5,7,13,293$. This certifies the small-pair exclusion without assuming any bound on the residual exponents.

## All remaining pairs, without a search

Assume $q\ge37$ and $r\ge82$. First bound the residual $p$-row and all external rows whose odd part is a power of $p$, including $p^0$. Their combined multiplier is at most $64/35$:

- For $p=3$, no such external row has $u=1$. The $u=3$ values are 5 and 11. They cannot both be seed bases since their orders of 2 are 4 and 10, forcing different $v_2(a)$. Pay at most $6/5$ for this choice. For $u=3^i$, $i\ge2$, the reciprocal-weight sum is at most $1/8$. Including the 3-row gives $(4/3)(6/5)/(1-1/8)=64/35$.
- For $p=5$, the $u=1,5$ possibilities are 3, 9 and 19. At most one of 3 and 9 is a full atom, so pay at most $(4/3)(20/19)$. For $i\ge2$ the weight sum is at most $3/80$. With the 5-row the result is $2560/1463<64/35$.
- For $p\ge7$, pay at most $4/3$ for $u=1$ and $8/7$ for the residual $p$-row. For $i\ge1$ the weight sum is at most $(3/4)/(p-1)\le1/8$. The resulting bound is $256/147<64/35$.

All remaining external rows have $j+k\ge1$ in $u=p^i q^j r^k$. Their reciprocal-weight sum is at most

$$
W=\frac98\left(\frac{37}{36}\frac{82}{81}-1\right).
$$

Here $3/2$ bounds the geometric factor at $p$. The two remaining residual rows cost at most $(38/37)(83/82)$. Thus for $a\ge8$ the full product is at most

$$
\frac{64}{35}\frac{257}{256}\frac{38}{37}\frac{83}{82}\frac1{1-W}
=\frac{131313636}{65678515}<2.
$$

This covers every pair outside the screen's ten-prime list as soon as $r\ge82$. It uses the rank-two proof's reciprocal-weight estimate with the extra restriction that 5 and 11 cannot be external together.

## Dyadic cutoff

When $a\ge12$ and $q\le31$, the first screen gives $r<1200$. Distinct odd primes $p,q\le31$ satisfy $v_2(p+1)+v_2(q+1)\le8$: only 31 reaches 5, none reaches 4, and the rest are at most 3. For odd primes $r<1200$, $v_2(r+1)\le7$, since the candidates of valuation at least 8 are $255,511,767,1023$, all composite. The off-seed bases form a subset of $\{p,q,r\}$; even exponents can only reduce their cost. The established off-seed bound $a\le1+2\sum_{\ell\text{ off seed}}v_2(\ell+1)$ now gives $a\le31$.

If $q\ge37$ and $a\ge8$, the preceding estimate gives $r<82$. For distinct odd primes below 82, the three largest possible costs sum to at most $5+4+3=12$. Only 31 has cost at least 5, and only 47 has cost 4. Thus $a\le25$ here. These bounds include every branch with $a\ge12$, and smaller $a$ already satisfy the global cutoff.

## Reproducer for the independent analytical screen

The following standard-library Python does not import either the parent's screen or the finite solution enumerator.

```python
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt, prod

primes = [n for n in range(3, 2001, 2)
          if all(n % d for d in range(2, isqrt(n)+1))]

def order_class(p):
    value, h = 2 % p, 1
    while value not in (1, p-1):
        value, h = 2*value % p, h+1
    return (h & -h).bit_length()-1 if value == p-1 else None

def beyond(c, p, q, L):
    # Direct sum over c*p^i*q^j > L+1.
    a, answer = 1, F(0)
    while c*a <= L+1:
        b = 1
        while c*a*b <= L+1:
            b *= q
        answer += F(q, c*a*b*(q-1))
        a *= p
    return answer + F(p*q, c*a*(p-1)*(q-1))

for L, R, A in ((1000,1200,12), (2000,2100,8)):
    cases = heads = below = 0
    worst = (F(0),)
    for p, q in combinations([x for x in primes if x <= 31], 2):
        external, residual = {}, {}
        for ell in primes:
            if ell > L:
                break
            v, X = order_class(ell), ell
            while X <= L:
                m = X+1
                dyadic = m & -m
                m //= dyadic
                for prime in (p,q):
                    while m % prime == 0:
                        m //= prime
                if m == 1:
                    if ell in (p,q):
                        residual.setdefault(ell, []).append(X)
                    elif v is not None and dyadic in (2,4):
                        external.setdefault(v, {}).setdefault(ell, []).append(X)
                X *= ell
        U = beyond(2,p,q,L) + beyond(4,p,q,L)
        V = F(3*p*q, 4*(p-1)*(q-1)*(R-1))
        assert 0 <= U < 1 and 0 < V < 1
        M = F(2**A+1, 2**A)*F(R+1,R)*F(L+1,L)**2/(1-U)/(1-V)
        for v, rows in [*external.items(), (-1,{})]:
            cases += 1
            groups = residual | rows
            for choice in product(*[[0]+xs for xs in groups.values()]):
                heads += 1
                H = prod((F(x+1,x) for x in choice if x), start=F(1))
                if H < 2:
                    below += 1
                    worst = max(worst, (H*M,p,q,v,tuple(sorted(x for x in choice if x))))
    print((L,R,A), cases, heads, below, worst)
    assert worst[0] < 2
```

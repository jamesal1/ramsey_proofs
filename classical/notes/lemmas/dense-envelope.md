# Eighteen simultaneous bounds for diagonal Ramsey numbers

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Investigation · [Integer checker](../../experiments/dense_ratio/envelope.cpp) · [Last row](../../experiments/dense_ratio/last_row.py) · [Replay](../../experiments/README.md)

**Computer-assisted proof draft.** The graph implication in the [two-plane argument](dense-contraction.md#the-graph-implication) is a paper proof and needs independent review. The checks below are numerical. There is no Lean verification here.

The result, in natural logs, is
$$
 \limsup_{k\to\infty}\frac{\log R(k,k)}k\le1.228635305,\qquad
 R(k,k)\le 3.41657^k\quad\text{eventually}.
$$
The target $3.415$ remains open here. A [sufficient intermediate result](#a-shorter-interval-for-the-open-step) concerns only $2.10\le\ell/k\le2.48$.

## A finite family of estimates

The proof uses the Chen–Fan–Wang score and Gu's weight change and common excess argument, as in the [earlier draft](dense-contraction.md). The [quartic approach](varying-start.md) also varies the input with density. Here each density row chooses from a finite list of global bounds in both color orders. This lets the calculations near equality and away from equality use the same collection, with no order imposed on which starting estimates may be used first.

A plane $(a,b)$ gives $\log R(k,\ell)\le ak+b\ell+o(k+\ell)$ uniformly. The following table specifies all 18 proposed planes, with the first coefficient at least as large as the second.

| Inner $a$ | Inner $b$ | Outer $a$ | Outer $b$ |
|---:|---:|---:|---:|
| .61439 | .61439 | .96 | .366801 |
| .65 | .58030 | 1 | .346568 |
| .68 | .55354 | 1.04 | .327738 |
| .72 | .52048 | 1.06 | .318805 |
| .76 | .48992 | 1.08 | .310182 |
| .8 | .46164 | 1.1 | .301841 |
| .84 | .43538 | 1.14 | .285992 |
| .88 | .41093 | 1.18 | .271157 |
| .92 | .38813 | 1.22 | .257250 |

Take the limsup of the maximum positive excess of $\log(R(k,\ell)-1)$ over any proposed plane, divided by $N$, for $2\le k,\ell\le N$. Call it $\Lambda$. The binomial bound makes it finite. By symmetry the reversed planes have the same allowance $\Lambda N+o(N)$. Any convex combination also has that allowance. In particular a row may choose its first coefficient by interpolation between successive entries in the list sorted by first coefficient. At an extreme it uses the endpoint itself.

Use the [local inequality and density rows](dense-contraction.md#local-certificate-and-density-rows) with this interpolated starting plane. The initial positive weight $w_*$ is obtained with no donor, so it costs no additional excess. A later increment $\Delta$ uses only an earlier row within that density calculation, and costs at most $\Delta\Lambda N$. After a balanced partition, a row ending at weight $w$ has excess coefficient at most $(1-w_* /(1+w))\Lambda$. Take the maximum of these finitely many factors to get a common $\mu<1$. The starting planes can differ from row to row because the excess bound before the initial weight is common.

For each outer $(a,b)$ choose $x$ just above $e^{-a}$, checking $-\log x\le a$. At density $1-x$ run two sets of 2,800 rows with slightly different starting tangents. Interpolate the resulting planes at second coefficient $a$, checking that the first coefficient is at most $b$. The [blue degree step](dense-transfer.md#a-degree-step) removes the density condition at a cost of at most $a$ for every unit decrease in the blue target. It uses the final density estimate once. Exchange colors. This proves the outer estimate with allowance $\mu\Lambda N+o(N)$.

For the inner estimates sort $k\le\ell$ and write $y=(\ell-k)/(\ell+k)$. This is the stronger ordering for all 18 estimates. At $y\ge .33$ the first improved outer plane suffices for every inner estimate, checked by value at $.33$ and slope. At smaller imbalance use complementary density thresholds $.5-t$ in red and $.5+t$ in blue. On each interval the program fixes $t$ and two density estimates. If red density reaches its threshold use the first, otherwise exchange colors and use the second. For **each** of the nine inner targets $(a,b)$ it checks both resulting affine functions against $a(1-y)+b(1+y)$ at **both** ends. The inequalities hold throughout by affinity. There were 532 consecutive intervals reaching $.33$ from zero. The same allowance therefore works for all inner estimates. Taking the limsup now gives $\Lambda\le\mu\Lambda$, hence $\Lambda=0$.

The checker uses the [integer log and relative entropy bounds](dense-contraction.md#integer-audit). The floating-point parameters propose starting coefficients, tangents and thresholds. The tests on integers check each implication, including the interpolation direction, the two density thresholds, progress of the interval endpoints and the sign of each coefficient. The optimization need not be exact. There are no imported Ramsey constants in this calculation.

## Reusing the last starting coefficient

At density $1/2$ run 3,600 rows. Name the more frequent color red. At equal targets the sum of the two rounded coefficients suffices. The result is
$$
 D=.76021454146097+.46842474711573=1.22863928857670,\qquad
 w=.69423847018320.
$$

In the **last** row only, the starting plane $(1.06,b_0)$ has $b_0=.318805$. If a global bound with the same first coefficient and $b'\le b_0$ is available, the log exponent improves to at most
$$
 D-\frac{b_0-b'}{1+w}.
$$
Indeed $b_0$ multiplies the blue target on the column side. Neither vertex choice changes that target. The local tests and the weight increments use the red cost and the blue cost on the row side, never $b_0$. The subtraction therefore persists through each increment. The rounding in $D$ already rounds the old cost up, so the displayed real subtraction is valid. Previous rows may be left unchanged.

The outer interpolation actually returned $b'=.31879825008119$. After contraction has closed, that sharper output is available globally by the same degree step. The resulting exponent is at most $1.228635305<\log(3.41657)$. The last comparison uses the first 23 terms of the positive series for $2\operatorname{atanh}((x-1)/(x+1))$.

## A shorter interval for the open step

It suffices to prove, uniformly for $2.10\le\ell/k\le2.48$,
$$
 \log R(k,\ell)\le 1.06k+.31802\ell+o(k+\ell).
$$
Below that interval use $(1,.346568)$, since $.028548\cdot2.10<.06$. Above it use $(1.1,.301841)$, since $.016179\cdot2.48>.04$. The resulting full plane in the last-row formula would give $1.228175953566<\log(3.415)$.

There is a concrete obstruction to using just the current list for this step. At $\ell/k=2.28$, the minimum over all 18 planes, the nine sharper outer outputs and both color orders exceeds $1.06+.31802\cdot2.28$ by more than $.0017744$ per $k$. A convex combination cannot lower the minimum there. This excludes interpolation from these particular estimates as a way to obtain the proposed input. It gives no lower bound on Ramsey numbers and no obstruction to a different final proof.

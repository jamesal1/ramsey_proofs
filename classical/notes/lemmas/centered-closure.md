# Closing the local independence estimate

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Prior interfaces · Problem

CenteredBase proves `rank_zero` and `polynomial_two_fifths`. For each fixed $\beta<2/5$ and all sufficiently large $t$, simultaneously for every natural $m\le t^\beta$,
$$
 R(m+2,t)\le\lceil t^{102401} e^{b_m}\rceil,\qquad b_0=\log t,\qquad b_{i+1}=b_i+\log t-\log b_i .
$$
The local conclusion holds when $t^{1/5}\le H$ and $H^5(\log t)^{40}\le t^2$. The kernel replay covers the changed modules and the root package.

## Process

The terminal plan uses ten hits. The independence budget can be $e^L$ when the codegree saving is only $e^{L/5}$. Charge the larger parameter explicitly in both tests in the hit window. For $20L\le Y$, $5000\le\log Y\le L/200$ the terminal graph with average degree at most $e^Y$, edge cap $e^{Y-L/5}$ and independence number at most $e^L$ has independence number at least $(Y-3L)N/e^Y$.

Pair survival keeps the negative quadratic term even with forced deletions. Write $D=qN^2-M$. Edge drift gives
$$
 E D'\ge(1-2q-4q^2)D-(T-q^3N^3)/N-2qN(1+|X|).
$$
Subtract $2N$ so trimming costs nothing. Divide by $q n_j^2(1-16jq^2)$ with $n_j=N_0 e^{-jq}$. Use the shared backward induction with payoff equal to that credit minus the remaining cost. It allows each monitor to stop at its own clock. The account theorem reduces the initial deficit to the initial cost and an alarm term at most $128$ times the number of monitors times $e^{-2L}$.

Coarse restart uses only one cap and no forced deletions. Its clock stays positive after the independence budget has expired. Sharp density uses that restart to bound the number of forced deletions. A pointwise error $d\le D_0 q/\sqrt{u}$ costs at most $4096qD_0\sqrt H$ summed across all steps.

## Rank two application

Use $L=\log t$, $p=H/t$, $q=(H-20L)/t$, $K=\lfloor(H-L^{16})/q\rfloor$, $u=H-jq$, and $\tau=e^{-L/4}$. The target band is $t^{1/5}\le H$, $H^5L^{40}\le t^2$. Thus $H p\sqrt H L^{20}\le1$. Use the rank scale $s=r$ and $c=L$, with ranks from $\lceil L\rceil$ through $\lfloor\sqrt H\rfloor$. Use $b_r=e^H p^{r-1}$ and include rank two in each family of marks. The largest active rank satisfies $1000r^2L\le u$ and $r\ge\sqrt u/L$. Its error for the degree test is $d=qL^2/(10r)$. For its upper density test reduce $c$ to $L/10$. The atom cutoff is smaller than $q^4N$ in reciprocal order. Restart on each subset of size $2\lceil q^4 N\rceil$ with the inherited rank $\lceil L\rceil$ cap, clock the log of this subset size, rate $q(1-L^6/u)$ and $t-j$ selections. The restart loss is at most $132/\sqrt u$, and the rate discrepancy is at most $1/\sqrt u$. Their sum is at most $d/q$. At the last step use the rank-two marks and the ten-hit finish.

The final density estimate gives $H(1-M/(qN^2))\le5000$. With the degree cap $e^H$ it implies $N(H-20L-5000)\le te^H$, contradicting $N=\lceil te^H/(H-102401L)\rceil$. [The row theorem](../../../off-diagonal/Discard/CenteredRows.lean) applies directly.

## Higher ranks

For the full strict cutoff a pointwise triangle upper bound is insufficient. The [pointwise higher-rank argument](pointwise-hierarchy.md) uses clock-dependent weights in the remaining cost. The finite process theorem gives the density bound from explicit tests on individual graphs. CenteredUniform supplies these tests. CenteredHierarchy gives the unconditional result for all fixed $\beta<4/9$.

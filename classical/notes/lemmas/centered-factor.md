# A smaller polynomial factor for growing cliques

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Problem · Lean theorems · [Pointwise hierarchy](pointwise-hierarchy.md#lean-proof)

## Statement

Put $L=\log t$, $b_0=L$, $b_{i+1}=b_i+L-\log b_i$. Fix $0\le\beta<4/9$. Then there is a constant $C=C(\beta)$ such that, for every sufficiently large $t$ and every integer $0\le m\le t^\beta$,
$$
 R(m+2,t)\le\left\lceil e^{b_m}t^{c(\beta)}L^C\right\rceil,\qquad
 c(v)=\frac{v+(1-v)\log(1-v)}2.
$$
This is **ramsey_profile** in the namespace **Discard.CenteredHits**. The theorem **ramsey_profile_of_lt** replaces $t^{c(\beta)}L^C$ by $t^\delta$ for any fixed $\delta>c(\beta)$. The theorem **ramsey_three_fiftieths** gives the common choice $\delta=3/50$ because $c(4/9)<3/50$. The threshold in $t$ depends on the chosen band. No assertion at $m=t^{4/9}$ follows.

## Separating triangles from maximum codegree

The two initial inequalities in [HitState](../../../off-diagonal/Discard/HitState.lean) serve different purposes. A bound for the ordered triangle count initializes the expected triangle estimate. A worst-case bound on each edge codegree initializes the risk estimate for the common neighborhoods. The old single-cap input still implies both inequalities by **Frame.of_cap**.

Let $q$ be the selection rate, $Z$ the remaining clock, $N$ the final order, $Y=\log(qN)$ and $r=-\log q$. The final graph is clean, meaning each closed neighborhood has at most $qN$ vertices. The diffuse test gives
$$
 T\le q^3N^3+3d q^2N^3\le 2q^3N^3
$$
because the largest active rank supplies $4d\le q$. The two-link marks give maximum edge codegree at most $qN e^{-L/5}$. The first bound can be much better than multiplying this maximum by the ordered edge count.

CenteredSplit takes $H'=Y+1/Y$ and uses ten hits. In the notation of the hit plan, the triangle parameter is $r$, the codegree parameter is $L/5$, and the logarithmic independence cap is $r+\log H'+2$. Indeed $q\alpha\le Z\le2Y$ on a prospective terminal state. For $L/2\le r\le L$, $20L\le Y$, $\log Y\ge5000$ and $200\log Y\le L$, the reserve $20\log H'$ suffices. The resulting estimate is
$$
 q\alpha\ge Y-24\log Y .
$$

## Local loss

Fix a depth covering a slightly wider exponent band than the desired one. The finite induction supplies a fixed integer $J\ge100$. Write $H$ for the initial log degree. The order floor is now
$$
 \tau=H^{-1/2}L^{-4}.
$$
Its contribution to the initial cost is quadratic, so $H\tau^2=L^{-8}$ fits the $L^{-4}$ reserve. The initial size and thinning bounds give
$$
 Z-\tfrac12\log H-4\log L\le Y\le Z+2L,\qquad L^J\le Z<L^J+1.
$$
Thus the only leading loss comes from the order floor. The outer run uses
$$
 f=\tfrac12\log H+(30J+30)\log L,\qquad q=(H-f)/t.
$$
A terminal state would have $q\alpha\le Z-f$, contradicting the preceding estimate. CenteredLocal therefore gives $N(H-f-1)\le e^Ht$ for an avoiding graph with the original link caps and size in the prescribed range. In particular the local implication holds at each order $\lceil e^Ht/d\rceil$ for $2\le d<H-f-1$. The fixed-rank band conditions are explicit in sharp_rank.

## From a local loss to a uniform bound

The previous constant allowance does not use the gain from increasing the allowance between rows. Set
$$
 v_i=\frac{\log(i+1)}L,\qquad s(v)=-\frac12\log(1-v),\qquad
 H_i=b_i+L c(v_i)+(30J+40)\log L .
$$
The profile satisfies $c(v)+(1-v)s(v)=v/2$. Its tangent inequality and $\log(i+2)-\log(i+1)\ge1/(i+2)$ imply
$$
 e^{H_{i+1}}\ge e^{H_i}t/d_i,\qquad
 d_i=\frac{b_i}{1+s(v_i)/(i+2)}.
$$
The discrete comparison uses $\log x\le x-1$ and $e^x\ge1+x$. There is no limiting sum approximation.

For $i\ge L$, the lower bound $b_i\ge(i+1)(L-\log(i+1)-\log L)$ and $0\le s(v_i)\le1$ yield
$$
 b_i-d_i\ge s(v_i)(L-\log(i+1)-\log L)-2 .
$$
Consequently $Lc(v_i)+b_i-d_i\ge\tfrac12\log(i+1)-\log L-2$. With $H_i\le3(i+1)L$ this proves the strict divisor inequality needed above. Also $d_i\le b_i$, so the backward ratios still supply all required clique links.

CenteredEarly applies the adaptive comparison up to $L^J$. CenteredTransferRows proves the row induction for every later index. CenteredUniformRows uses $\log(m+1)\le1+\beta L$ and the slope bound to get $H_m\le b_m+Lc(\beta)+(30J+41)\log L$. This gives the stated factor and leaves the fixed-clique leading coefficients unchanged.

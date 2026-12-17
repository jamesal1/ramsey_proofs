# Choosing the number of hits

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026. Proof flow. All hits below are independent samples in the **same** graph, regardless of the number of actual deletion steps.

**Lean status.** [ManyHit](../../../off-diagonal/Discard/ManyHit.lean) verifies the finite intersection argument for arbitrary positive $j$, both in power and root form. Its local version charges the expected order of intersections failing the cap. [HitRisk](../../../off-diagonal/Discard/HitRisk.lean) verifies the drift and risk update under the corresponding polynomial thresholds. [WideProduct](../../../off-diagonal/Discard/WideProduct.lean) verifies the growing-clique conclusion by a finite schedule. [LocalIndependence](../../../off-diagonal/Discard/LocalIndependence.lean) verifies the local estimate for growing root sets. The continuous proof and the contact application remain drafts.

## A common estimate

Let $G$ have $n>0$ vertices, mean degree at most $U$, edge codegrees at most $P\ge1$, and $6T(0)/(nU^2)\le g_0$ where $T(0)$ counts triangles. Write $H=\log U$. Choose an integer $j\ge2$ and real parameters $A\ge1$, $4\le Q\le H$. Put
$$
 C=(10^5j)^j,\quad M_0=CAH^j,\quad
 W=\tfrac12\log(4Q),\quad F=U(1+1/Q),\quad b=\log(F/M_0)-W .
$$
Assume $b>0$ and take $0<X\le H$. The following asymptotic conditions suffice as $U\to\infty$:
$$
 H^2 A^{1/(2j)}\sqrt{CPe^W/U}=o(1),\qquad
 HQ^{3/2}g_0=o(1),\qquad
 Q^2g_0 M_0 e^X/F=o(1),\qquad Q e^X/F=o(1). \tag{1}
$$
The third condition can also have a sufficiently small absolute constant on the right.

Either of the following independence assumptions suffices.

* **Global.** $\alpha(G)\le A$.
* **Local.** Whenever $j+2$ vertices induce exactly one edge, their common neighborhood has independence number at most $A$. In this case assume also
$$
 H^2\big(10j^2 CPe^W/U\big)^{1/j}=o(1). \tag{2}
$$

Then $\alpha(G)\ge nX/F$. There is no restriction on $n$.

### Hits and root patterns

Use the [local deletion process and potential stop](local-two-hit.md#process-and-stops) with no edges set aside, stopping when $J\le1/(4Q)$ or at $X$. Use $K=0$ for $x<b$ and $K=2(2+X-x)^4$ thereafter. In particular $d_i+h_i\ge D$ throughout, $D=F e^{-x-w}$, $0\le w\le W$ before stopping. Use the barrier
$$
 B(x)=\max\{CPe^{-x},M_0\}.
$$
At decreasing integer thresholds discard an endpoint of each edge reaching the threshold, as in [the endpoint cleanup](local-two-hit.md#enforcing-the-edge-cap-without-a-union-bound-over-the-graph). If the barrier is constant from the start no cleanup is needed.

Fix a current edge $xy$ and its common neighborhood $S$, $s=|S|>0$. Count open neighborhood hits for selections and singleton hits for discards. With move rates $\lambda_i/D$ and hit sizes $a_i$, draw with probabilities $\lambda_i a_i/R_*$ where $R_*=\sum_i\lambda_i a_i\ge sD$. Let $\theta=\sum_i\lambda_i a_i^2/(sR_*)$. Every particular selection center has probability at most $1/D$. Each edge in $S$ lies in one hit with probability at most $B/D$.

The intersection size $Z$ of $j$ draws has $\mathbb EZ\ge s\theta^j$ by convexity. In the global case put $Z_0=Z$. In the local case set $Z_0=0$ on draws involving a discard, a repeated center, or centers failing to induce exactly the edge $xy$ together with the endpoints. Otherwise put $Z_0=Z$. Then
$$
 \mathbb E(Z-Z_0)\le 1+s\left[j(2+2B)+\binom j2(1+B)\right]/D .
$$
Indeed a discard leaves at most one point. For one draw the endpoints have mass at most $2/D$. Centers adjacent to $x$ have mass at most $B/D$ by summing the codegrees of $xz$ over $z\in S$, and likewise at $y$. For a pair of draws the repeat probability for selections is at most $1/D$. Given the first center $u$, each page $z$ it hits can survive an adjacent second center only if that center lies in $N(u)\cap N(z)$, costing at most $B/D$ per page. The induced condition persists in every remainder.

The random-order independence inequality on the good intersection gives
$$
 (\mathbb E Z_0)^2\le\mathbb E Z_0^2
 \le A\mathbb E Z_0+A s^2(B/D)^j.
$$
Thus
$$
 \theta\le ((A+1)/s)^{1/j}+A^{1/(2j)}\sqrt{B/D}
       +(10j^2 B/D)^{1/j}, \tag{3}
$$
where the last term is omitted in the global case. The first two terms with $A$ replacing $A+1$ in the global case are [the general intersection inequality](three-hits.md#the-intersection-inequality).

### Crossing and triangle costs

During the moving part let $v=\log(CP/M_0)-x\ge0$. For $s\ge B/2$ the first term of (3) is at most
$$
 (4/C)^{1/j}H^{-1}e^{-v/j}.
$$
Its integral multiplied by $r=\lceil100H\rceil$ is less than $1/100$ even with varying $j$. Since $B/D\le CPe^W/U$ there, all other terms together are $o(H^{-2})$ by (1) and (2). Thus $r$ times the pointwise bound is below one and $r$ times its integral below $1/10$. The [individual edge calculation](local-two-hit.md#enforcing-the-edge-cap-without-a-union-bound-over-the-graph) now bounds the listing probability by $(C^{-r}+rH2^{-r})e^{r/10}\le e^{-40H}$. In fact the same Taylor bound holds with the new rates since it uses only $R_*\ge sD$ and $\theta$. Summing over at most $nU/2$ edges, the cost in $J$ is at most $U e^{2X-40H}$.

Write $g=6T e^{3x}/(nF^2)$ for expected current triangle count $T$ with its normalizing factor. Between cleanups use [the potential and triangle inequalities](two-hit.md#controlling-triangles)
$$
 J'\ge -2e^x/F-(1+2K)e^w g,\quad
 g'\le (3B/D)g,\quad
 g'\le(1+2(2+X-x)^{-2})g\quad(x\ge b).
$$
The restriction $x\ge b$ applies only to the last inequality. The first two hold for any nonnegative $K$. At cleanups $g$ can only decrease. Until $b$ or stopping the integral of $3B/D$ is at most $3HCPe^W/F+3\le4$ by (1). Thus $g=O(g_0)$ there and, crucially, $K=0$, so the potential cost of triangles is only $O(HQ^{1/2}g_0)$. After $b$ we have $g=O(g_0 e^{x-b})$ and the cost is
$$
 O\left(g_0 e^W e^{X-b}\int_0^\infty (1+4(2+v)^4)e^{-v}\,dv\right)
 =O(Qg_0 M_0 e^X/F).
$$
The degree term costs at most $2e^X/F$. With (1) these costs including cleanups are below $1/(2Q)$. Since $J(0)\ge1/(Q+1)$ the stop at $J\le1/(4Q)$ cannot occur. This proves the claim by the selection rate $n/F$.

## Local independence with more roots

**Verified in Lean.** Under the local assumption and the polynomial ceilings below, [local_correction](../../../off-diagonal/Discard/LocalIndependence.lean) gives
$$
 \alpha(G)\ge\frac nU\big(H-(j+2)\log H-j(\log j+11)-1003\big)
$$
for $\log H\ge5000$, $j\ge2$, $j\delta>\lambda$ and $j\log H\le cH$ for some $c>0$ depending only on the exponents. For the leading bound $(1-o(1))nH/U$, [local_independence](../../../off-diagonal/Discard/LocalIndependence.lean) allows every $j=o(H/\log H)$. To drop $j\delta>\lambda$, increase the hit count to at least a fixed integer $b$ with $b\delta>\lambda$. By [LocalCap.more](../../../off-diagonal/Discard/LocalBound.lean), deleting the extra isolated roots only enlarges the common neighborhood. The result is uniform in $n$.

**Alternative continuous argument.**

Fix $0<\delta,\lambda,\eta<1$ with $\lambda\le\eta$. Suppose
$$
 P=U^{1-\delta},\qquad g_0=U^{-\eta},\qquad A=U^\lambda .
$$
Take any fixed $j\ge2$ with $j\delta>\lambda$, or a sequence of such integers $j=o(H/\log H)$. Under the local assumption above,
$$
 \boxed{\displaystyle
 \alpha(G)\ge\frac nU\left(H-(j+2)\log H-j\log(10^5j)-O(1)\right).}
$$
Indeed set $Q=H$ and $X=H-(j+2)\log H-\log C-C_0$ for a large absolute constant $C_0$. Then $b>0$ eventually. The first term in (1) is $U^{-(\delta-\lambda/j)/2+o(1)}$, which vanishes since the parameters are fixed and $j$ is integral. The late cost test is bounded by $e^{-C_0} U^{\lambda-\eta}$. For (2) the logarithm of its left side is $O(\log H+\log j)-\delta H/j\to-\infty$. The remaining conditions are immediate.

For example, take $\delta=1/10$, $\lambda=\eta=1/3$. Four hits suffice, testing six roots. For any $j$ the forbidden induced graph is the join of $K_2\sqcup jK_1$ with an independent set of order $\lfloor A\rfloor+1$. A test with fewer hits implies one with more by deleting isolated roots. This implication can be strict even for the example parameters. For fixed $j\ge3$ take just the join with $j-1$ isolated roots instead. The smaller test fails, and the larger test passes because any $j+2$ roots across both sides span at least $j+1$ edges, while neither side alone works. Its maximum codegree is $\lfloor A\rfloor+1$ and its triangle count is $\lfloor A\rfloor+1$, within the stated ceilings. Disjoint copies or a disjoint large regular bipartite component preserve these tests. This separates the hypotheses, without claiming necessity of the exponent restrictions.

## Growing clique size

**Stronger verified result.** [Counting shared centers](shared-centers.md) extends the range to $m^3L^4\le t$, covering every fixed $\beta<1/3$. It also multiplies the expression inside the ceiling by $\exp(-4(m-100L^2)_+/(5L))$. The earlier range and its derivation follow.

**Verified in Lean.** Write $m=k-2$ and $L=\log t$. For $t\ge\exp(\exp 5000)$ and $m^5L^6\le t$, the [same product](two-hit.md) holds. In particular it holds for every fixed $\beta<1/5$ uniformly for $m\le t^\beta$ once $t$ is sufficiently large.
$$
 \boxed{\displaystyle R(m+2,t)\le
 \left\lceil\frac{t^{m+1}}{m!\prod_{i=1}^m(L-(1+5/i)\log(iL))}\right\rceil .}
$$
The original finite proof used $\lceil L\rceil$ hits after the two-hit range. It saves $(i-1)/2$ in the lower bound on $\log U_i$ at row $i$. That covers the loss $(\log U_i)/(10L)+2L^2$ once $i^{20}>t$. The upper bound $\log U_i\le iL$ gives $5\log\log U_i+\log L\le L$ directly from $i^5L^6\le t$.

**Alternative continuous argument for fixed $\beta$.** Choose a fixed hit count $j$ and exponent $a$ with
$$
 \beta<a<\frac{1}{5}(1-1/j).
$$
In the global case take $A=t$, $P=UH/t$, $g_0=H/t$ (sum codegrees over edges), $10L\le H\le t^a$. Choose $Q=10L$. This spends at most $H/(10L)$ in the independence bound to replace the factor $H^{1/4}$ in the crossing estimate by $O(L^{1/4})$. Use $X=H-(j+3)\log H-C_0$ with $C_0$ sufficiently large depending on $j$. Then $b>0$ since $H-L\ge H/3$. The first three tests in (1) give respectively
$$
 O_j(H^{5/2}L^{1/4}t^{-(1-1/j)/2})=o(1),\qquad
 H^2 L^{3/2}/t=o(1),\qquad
 O_j(e^{-C_0}).
$$
The last test is immediate. Thus $U\alpha/n\ge H-H/(10L)-(j+3)\log H-O_j(1)$. A single fixed hit count for each $\beta$ is enough.

To see why the extra logarithms do not change the product, use $U_1=t$, $U_{i+1}=tU_i/[iL-(i+5)\log(iL)]$. Through $i\le t^{1/20}$ use the [existing product bound](two-hit.md#from-the-independence-estimate-to-ramsey-numbers), for which $\lceil U_{i+1}\rceil$ as a Ramsey bound means every avoiding graph has order strictly below $U_{i+1}$. At later rows the previous vertex and edge links give mean degree at most $U_i$ and edge codegrees at most $U_{i-1}$. All denominators lie between $iL/3$ and $iL$ for large $t$, since $\log(iL)/L\le\beta+o(1)$ and $\log(iL)/(iL)=o(1)$ uniformly. Hence $H=\log U_i$ satisfies
$$
 iL-(i-1)\log(iL)\le H\le iL\le t^a,\qquad
 tU_{i-1}/U_i\le H
$$
using $(i-1)\log(i/(i-1))\le1$. In particular $H\ge 10L$ at these later rows. More precisely
$$
 H\ge iL-\sum_{\ell<i}\log(\ell L)
 \ge iL-(i-1)\log(iL)+\lfloor i/2\rfloor\log 2 .
$$
This extra term dominates $H/(10L)+(j-3)\log(iL)+O_j(1)$ for $i>t^{1/20}$, since $H/(10L)\le i/10$ and $\log(iL)=o(i)$ there. Consequently $U_i\alpha/n\ge iL-(i+5)\log(iL)$, closing the induction. The range of relative error $o(1)$ against the simpler factorial expression remains $m=o(L/\log L)$.

## Contact sampling

Use [the same contact notation and sampling](uniform-links.md#a-contact-estimate-for-higher-rows) for fixed $m\ge3$, $0<h<1$, $q=t^{-h}$, $T_0=n s_{m-1}s_{m-2}$. Write $Y$ for the sampled set. The following extension holds with $\gamma=(3h/2-1)_+$:
$$
 \frac{2e(B)}{|B|^2}\ \ge\
 \left(\frac{m-h-\gamma}{1-u(1-e^{-h/d})}-o(1)\right)\frac Lt . \tag{4}
$$
If the normalized expected triangle count $\mathbb E T(Y)/(q^3T_0)$ is $t^{o(1)}$ or smaller, one may take $\gamma=0$.

Indeed the [three-hit counts](three-hits.md#a-use-at-five-for-more-aggressive-sampling) give $\mathbb E T(Y)=O(q^3 T_0 t^{\gamma+o(1)})$. An edge is marked when its ends share a contact. Unmarked triangles cost $O(q^3T_0)$, those with a common contact cost $O(q T_0 t^{-2+o(1)})$, and the remaining marked triangles cost $O(q^{3/2} T_0 t^{-1+o(1)})$. The order variance is $O(n+q n L s_{m-1})=o(q^2 n^2)$ and the edge estimate still holds for $h<1$. Therefore, as in the original contradiction proof, choose a sample with order $(1+o(1))q|B|$, the required size of the unused part of $I$, average degree at most $U=d_0 q|B|L/t$ and $g_0=t^{-1+\gamma+o(1)}$ as an upper bound. Here $d_0>0$ lies strictly between the allegedly smaller normalized density and the claimed constant.

Use the global calculation with $Q=H$, $A=t$, $P=2s_{m-2}$, $H=(m-h+o(1))L$ and any fixed $j>1/(1-h)$. The first test in (1) costs $t^{(1/j-1+h)/2+o(1)}$. Take $X=H-(\gamma+\xi)L$ for an arbitrarily small fixed $\xi>0$. Then $b>0$, the late cost test is $t^{-\xi+o(1)}$, and all other tests hold. Consequently $\alpha(Y)\ge ((m-h-\gamma-\xi)/d_0-o(1))t$. For small enough $\xi$, adjoining the unused part of $I$ contradicts $\alpha(G)<t$, proving (4).

The remaining obstruction can be specified more narrowly. On a triangle without a common contact let $\tau$ be the sum of the three pairwise overlap sizes divided by $dL$. The pairwise overlaps are disjoint, so $\tau\le3/2$ and the survival probability is exactly $q^{3-\tau}$ including the extra coins. The marked triangles with $\tau\le 1/h$ already cost at most $q^3T_0t^{o(1)}$. For $\tau>1/h$ each pair shares more than $(1/h-1)dL$ contacts, since the other two overlaps use at most $dL$ at their shared vertex. Excluding just these triangles, or controlling their total survival weight, recovers the full numerator $m-h$.

## A fixed leading coefficient at five

For the [opposite-edge flags](triple-hit-cycles.md#the-distribution-to-measure), put $M_j=(NVt)^{-1}\sum_{\mathcal F}(R_f p_{fe}/V^2)^j$ for fixed $j$. Equations (2) and (3) there give
$$
 n/n_*\le 1-\tfrac16 M_j^{\max(9/j,1)}+o(1).
$$
Indeed the bases equal $b_{fe}+o(1)$ uniformly, $0\le b_{fe}\le1+o(1)$ and the mass is at most $1+o(1)$. Use the power mean inequality for $j\le9$ and pointwise comparison for $j\ge9$. Thus the ninth moment directly measures the saving proved by the cycle argument. All fixed positive moments vanish together. Increasing the hit count alone gives no reason for any one of them to stay positive.

# Biased deletion forces uniform edge density at the triangle-free ceiling

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. This addresses the leading-coefficient test and the sparse rectangle problem. It has not been independently reviewed or verified in Lean.

## What is excluded

Let $G$ be triangle-free, $\alpha(G)\le t$, $L=\log t$, $p=L/t$, and $n\sim t^2/L$. Write $A$ for adjacency and
$$
 Q(z,w)=z^\top Aw/p,\quad Q(w)=Q(w,w),\quad
 P_w f=A(w f)/p,\quad D_w=P_w{\bf1}.
$$
Products of vectors inside $P$ are pointwise. Let $\nu$ be uniform on the vertices. For **any** probability vector $\mu$ satisfying
$$
 \max_v\mu_v\le t^{-2+o(1)},\qquad Q(\mu)\le1+o(1),
$$
the proposed conclusion, uniformly for $|f|,|g|\le1$, is
$$
 \boxed{\quad Q(\mu f,\mu g)=\mu(f)\mu(g)+o(1).\quad} \tag{1}
$$
Here $\mu(f)=\sum_v\mu_v f_v$. This applies to $\nu$ since $\Delta\le t$. It also applies to distributions on sets of vanishing relative size.

For example, if disjoint $B,C$ have order $t^{2-o(1)}$ and normalized internal densities at most $1/\theta+o(1)$ and $1/(1-\theta)+o(1)$ for fixed $0<\theta<1$, they **cannot** have cross density $o(p)$. Otherwise take $\mu$ to put masses $\theta,1-\theta$ uniformly on those sets and test (1) on their indicators. In particular this rules out the balanced $2,2,0$ pattern, even on two sublinear sets. By the [marked sparse cut equivalence](marked-sparse-cuts.md#complementary-sizes) and [balanced growth equivalence](balanced-growth.md), at the threshold there must be a strict exponent loss for the complementary sparse rectangles and for the interior rare-pair upper bound. These consequences also rely on those two draft deductions.

## Input on the remaining graph

We use the [several-class bound](residual-contacts.md#an-independence-bound-for-several-order-scales). On any induced graph $J$ with $\alpha(J)\le t$, if $w\ge0$ has bounded total mass and each positive atom is at most $t^{-1-b_v+o(1)}$ for $\tfrac12\le b_v\le1$, it implies
$$
 \alpha(J)/t\ \ge\ 2\sum_v w_v\sqrt{b_v}-Q(w)-o(1). \tag{2}
$$
This holds uniformly for any fixed mass bound and fixed uniform error in the exponent tending to zero. To see it, round the $b_v$ down to a fixed mesh. In a bin with lower endpoint $\beta$, independently retain vertex $v$ with probability $w_v t^{1+\beta-\epsilon}$. Ignore bins with vanishing mass along a subsequence. The retained order is $t^{1+\beta-\epsilon+o(1)}$ with probability tending to one. Use the realized order divided by $t^{1+\beta-\epsilon}$ as the coefficient in the class bound. The linear terms concentrate and the expected quadratic term is at most $Q(w)$ by cancellation of the realized orders. Restricting to typical counts only lowers the nonnegative expected quadratic cost. Send the mesh and $\epsilon$ to zero.

Two useful consequences follow. Every probability vector with maximum atom $t^{-2+o(1)}$ or smaller has $Q\ge1-o(1)$. Also, if $D_w\le K$ on the support and all atoms are $\le t^{-3/2}$, its mass is bounded in terms of $K$. For mass $m\ge1$, apply (2) to a fixed scalar multiple of $w/m$ with $b_v=1/2$. Optimizing gives $Q(w/m)\ge1/2-o(1)$, whereas $Q(w/m)\le K/m$.

## The projection identity

First take an initial probability vector $w^0$ with maximum atom $t^{-2+o(1)}$ or smaller, $Q(w^0)=1+o(1)$, and $D_{w^0}\le 3$ on its support. We claim that for any $0\le f\le1$,
$$
 Q(w^0 f)\le \sum_v w^0_v(P_{w^0} f)_v^2+o(1). \tag{3}
$$
The point is the direction of this inequality. Ordinary density minimization gives positivity but allows positive eigenvalues between zero and one.

Fix $K=5$ and a small fixed horizon $0<x<1/(4K)$. At time $u\in[0,x]$ use the following dynamics on positive weights $w$. Put $D=D_w$ and $h=P_w f$.

* Vertex $i$ rings at rate $t f_i w_i$. Select it and delete its **open** neighborhood. Immediately afterwards remove the selected vertex as well, accounting for its weight separately.
* Between events use $w'_v=Lw_v h_v$. When $D_v$ reaches $K$ at a positive-weight vertex, set its weight to zero. Resolve simultaneous crossings one at a time while a threshold is still reached.

All jumps of the degrees are downwards. Positive weights never exceed $t^{-2+Kx+o(1)}$. The mass bound following (2) applies on the entire path. There are at most $n$ selections and threshold removals together, so the flow and jump construction is well defined. The selected set is independent and can be combined with any independent set on the final support. Let $R(u)$ denote the number selected, $m(u)$ the expected total weight removed at degree thresholds and $J_v(u)=\int_0^u h_v(r)\,dr$ for each surviving vertex. The expected total pivot mass separately removed is $o(1)$ because there are at most $t$ selections.

### The identities before threshold removals

For the continuous growth and open-neighborhood jumps alone, every weight has zero drift, since $tp=L$. So does each product $w_i w_j$ on an edge, since the sets of pivots deleting its two endpoints are disjoint. More generally, for
$$
 S_g(w)=\sum_v w_v (P_w g)_v^2,\qquad 0\le g\le 1,
$$
the drift is
$$
 \mathcal L S_g=
 \sum_i t f_i w_i\sum_v w_v
 \left(\frac1p\sum_{j\in N(i)\cap N(v)}w_jg_j\right)^2
 \ \le\ \mathcal L S_{\bf1}. \tag{4}
$$
Indeed for a fixed $v$ the pivots deleting $v$ have no effect on its neighbor weights. The first-order terms cancel, leaving the squared jump. This includes the term $i=v$. Separately removing a pivot or threshold mass $b$ loses at most $3K^2 b$ from $S_{\bf1}$ by the degree bound and loses a nonnegative amount from $S_g$. All these drift statements can be integrated by conditioning on the next jump, adding the threshold losses separately.

Throughout the interval put $m=m(u)$. The mass has expectation $1-m-o(1)$. The expected energy $Q(w)$ is at most $1+o(1)-2Km$, because a threshold removal of weight $b$ loses exactly $2Kb$. Any bilinear energy $Q(wg,wj)$ with fixed $0\le g,j\le1$ is nonincreasing in expectation and differs from its initial value by at most $2Km+o(1)$. In particular
$$
 u w^0(f)-u m-o(1)\le\mathbb E R(u)/t\le u w^0(f).
$$
Also for $0\le g\le1$ the integral of the instantaneous energy gives
$$
 u Q(w^0g,w^0 f)-3Ku m-o(1)
 \ \le\ \mathbb E\sum_v w_vg_v J_v(u)
 \ \le\ u Q(w^0g,w^0 f). \tag{5}
$$
To check (5), the continuous derivative of the history adds $\sum w_v g_v h_v$. The other drift terms for that history cancel. Threshold removals lose at most $Ku$ per unit mass since $0\le J_v\le Ku$.

### Fluctuations and the second-order gain

At time $u$, a surviving weight is $w_v^0 t^{J_v(u)}$. Thus (2) applies with $b_v=1-J_v(u)$, also after multiplying the weights by any bounded nonnegative factors. With $w$ itself define the slack
$$
 B=1-R(u)/t-2\sum_v w_v\sqrt{1-J_v(u)}+Q(w).
$$
It is at least $-o(1)$ pathwise. At time zero, testing (2) also at $w^0(1+(1-D_{w^0})/K)$ gives $\sum w^0_v(D_{w^0}(v)-1)^2=o(1)$. More generally, set $d_v=\sqrt{1-J_v(u)}-D_v$ and test $w(1+d/K)$. As $Q(wd)\le\sum w_v D_v d_v^2$ by $2ab\le a^2+b^2$, this gives
$$
 \sum_v w_v d_v^2\le K(B+o(1)).
$$
The estimate at zero implies $Q(w^0,w^0 f)=w^0(f)+o(1)$. Using $2\sqrt{1-J}=2-J+O(u^2)$, (5) and the bounds on $R$, energy and mass, we get
$$
 -o(1)\le\mathbb E B\le (2+u-2K)m+O(u^2)+o(1).
$$
Consequently $m=O(u^2)+o(1)$ and $\mathbb E\sum w_v(D_v-1)^2=O(u^2)+o(1)$. As $\sum w_v D_v=Q(w)$, this gives $\mathbb E S_{\bf1}(w)\le1+O(u^2)+o(1)$ and $S_{\bf1}(w^0)=1+o(1)$. Integrating (4) including all removal costs yields
$$
 \mathbb E S_f(w(u))\le S_f(w^0)+O(u^2)+o(1).
$$
Applying the same history argument as (5) to $\int_0^x h_v^2$ and using Cauchy pointwise gives
$$
 \mathbb E\sum_v w_v(x)J_v(x)^2
 \le x\int_0^x\mathbb E S_f(w(u))\,du
 \le x^2 S_f(w^0)+O(x^4)+o(1). \tag{6}
$$

Finally test (2) at $w(x)(1-x f/2)$. Write $w=w(x)$ and $J=J(x)$. The reward plus the resulting bound is at most $1+o(1)$, and is at least
$$
 \mathbb E\left[\frac{R(x)}t+
 \sum_v w_v\left(2-x f_v-J_v+\frac x2 f_vJ_v-\frac14 J_v^2\right)
 -Q(w(1-x f/2))\right]-O(x^3).
$$
Here the energy for the tilted weights loses at least $2K(1-x/2)^2m(x)$ in expectation from threshold removals. At time zero it is $Q(w^0)-x Q(w^0,w^0f)+x^2Q(w^0 f)/4$. The linear terms cancel by (5) and the reward identity. In detail, the reward cancels $-x\sum w_v f_v$ up to a lower error $xm(x)+o(1)$, and the upper bound on $\mathbb E\sum w_v J_v$ cancels the linear energy term. The loss $2m(x)$ in the constant term is more than covered by the energy loss. Substituting (5) for $g=f$ and (6), we obtain
$$
 1+o(1)\ge 1+\frac{x^2}{4}\big[Q(w^0 f)-S_f(w^0)\big]-O(x^3)-o(1).
$$
First let $t\to\infty$, then $x\downarrow0$. This proves (3) uniformly, by using an arbitrary sequence of biases.

### From the identity to a cut

For brevity let $w=w^0$, $P=P_w$, with inner product weighted by $w$. For every bounded signed $g$ the form $\langle g,Pg\rangle$ is nonnegative up to $o(1)$, by testing (2) at $w(1+\epsilon g)$ and $w(1-\epsilon g)$ and adding. Put $h=Pf$. Then
$$
 0\le\langle f-h,P(f-h)\rangle+o(1)
 =\langle f,Pf\rangle-2\langle h,h\rangle+\langle h,Ph\rangle+o(1).
$$
By (3) and $D_w=1+o(1)$ in weighted mean square this forces
$$
 \sum_{ij} A_{ij}w_iw_j(h_i-h_j)^2/p=o(1). \tag{7}
$$
It also proves equality up to $o(1)$ in (3). Signed bounded $f$ follow by shifting and scaling, since $P{\bf1}$ is close to one.

Take $w=\nu$. If the bounded $h$ fails to concentrate along some sequence, pass to a nonconstant limiting law and cut at a continuity point with positive mass on both sides. By (7), edges spanning a fixed positive difference have negligible normalized weight. Those in a thin band around the cut have small weight by the degree ceiling. Shrinking the band gives a partition of linear-sized parts with $o(p n^2)$ crossing edges.

Here is a short exclusion of such a cut. A vertex on the first side has $(1-o(1))t$ neighbors there and $o(t)$ neighbors across for almost every choice. Moreover we can choose it so its neighbors on the first side, an independent set $I$, send $o(t^2)$ edges to the second side. Indeed summing the latter count over roots gives at most $t$ times the cut size. Almost all vertices on the second side therefore have $o(L)$ contacts in $I$. Fix $0<\epsilon<1/2$. Select each member of $I$ independently with probability $1-\epsilon$. On the second side restrict the pool to vertices with at most $c_t L$ contacts for $c_t=o(1)$ chosen slowly, and equalize compatibility probabilities down to $q=\epsilon^{c_t L}$ with independent private coins. Endpoints of an edge have disjoint contacts, so the retained edge count has expectation exactly $q^2$ times the pool's edge count. If the second side has limiting fraction $\gamma>0$, its pool has normalized density at most $1/\gamma+o(1)$ by the degree ceiling. On outcomes with at least $t^{2-o(1)}$ survivors, (2) with uniform weights and a fixed scalar implies
$$
 2e(\mathrm{survivors})\ge (1-o(1))p|\mathrm{survivors}|^2/(2\epsilon)
$$
when at least $(1-2\epsilon)t$ were selected. Use the cutoff $q|\mathrm{pool}|/L$, below which the contribution to expected order is negligible. The chance of too few selections is exponentially small by the binomial tail bound. Cauchy on the remaining outcomes contradicts $2\epsilon<\gamma$. This also follows from the stronger [earlier cut test](triangle-bisections.md). Thus $P_\nu f$ concentrates at $\nu(f)+o(1)$ and (1) holds for $\nu$.

## Extending to vanishing fractions of the graph

Take $\mu$ as in (1), and let $w=(\mu+\nu)/2$. The lower bound following (2) and $D_\nu\le1+o(1)$ imply
$$
 Q(w)=Q(\mu)=Q(\mu,\nu)=1+o(1).
$$
In particular $D_\nu$ tends to one in $\mu$-mean. We may trim $w$ to bounded degrees for (3). Repeatedly remove an atom with current degree greater than $2$ until none remain. Removing total mass $b$ loses at least $4b$ from $Q$, so $b\le1/4+o(1)$. Normalizing what is left gives $1-4b+o(1)\ge(1-b)^2-o(1)$ by (2). Thus $b=o(1)$ and the energy removed is $o(1)$. Denote the renormalized vector by $w'$ and the retained support by $R$. We have $D_{w'}\le 3$ on $R$.

For any fixed bounded bias on this support, $h=P_{w'}f$ satisfies (7). Extend $h$ by zero off $R$. Since $w'$ dominates $\nu/2$ on $R$ and $\nu(R^c)=o(1)$, (7) holds for the same $h$ with edge measure $\nu\otimes\nu$. The uniform cut conclusion makes $h$ converge to its $\nu$-mean in $\nu$-mean square. It must also do so in $\mu$-mean square. Indeed the mixed edges $\mu|_R\otimes\nu|_R$ satisfy (7) by domination. Their first marginal after weighting by $A/p$ differs from $\mu$ by $o(1)$ in total variation because $D_\nu\to1$ in $\mu$-mean and only $o(1)$ edge mass was trimmed. Their second marginal has bounded density relative to $\nu$ by the degree cutoff on $R$. Apply $(h_i-\nu(h))^2\le2(h_i-h_j)^2+2(h_j-\nu(h))^2$ on these edges.

It follows that $P_{w'}f$ concentrates at $w'(f)+o(1)$ under $w'$, using $D_{w'}\sim1$ in mean square. Hence (1) holds for $w'$. Test with $f\mu|_R/w'$ and $g\mu|_R/w'$ on $R$, whose absolute values are at most two. Restoring the omitted mass and energy changes the answer by $o(1)$. This proves (1).

## Explicit cost of a positive discrepancy

We can keep a numerical loss in (3). Here only $\alpha\le t$ is assumed about the order scale of independence. Let $w^0$ be any probability vector of maximum atom at most $t^{-2+o(1)}$, with $D_{w^0}\le3$ on its support. For any $0\le f\le1$ put
$$
 g=Q(w^0 f)-S_f(w^0),\qquad \delta=(Q(w^0)-1)_+ .
$$
Then uniformly
$$
 \boxed{\quad \delta\ge \frac{(g_+)^3}{14\,000\,000}-o(1).\quad} \tag{8}
$$
This uses the same dynamics, with no initial energy equality hypothesis. We give the constants to distinguish a fixed leading gain from a vanishing correction.

Take $0<x<1/20$. All bounds below are up to additive $o(1)$ uniformly for $0\le u\le x$. The initial perturbation gives $\sum w^0_v(D_{w^0}-1)^2\le5\delta+o(1)$. In particular $Q(w^0,w^0 f)-w^0(f)\le\sqrt{5\delta}+o(1)$. By (5), $2\sqrt{1-J}\ge2-J-J^2$ and $\mathbb E\sum w_v\le1$,
$$
 -o(1)\le\mathbb E B
 \le\delta+u\sqrt{5\delta}+25u^2-7m(u)+o(1)
 \le30(\delta+u^2)-7m(u)+o(1).
$$
Thus $m(u)\le5(\delta+u^2)+o(1)$. The perturbation at time $u$ gives $\mathbb E\sum w_v(D_v-1)^2\le10\mathbb E B+50u^2+o(1)\le350(\delta+u^2)+o(1)$. Expanding this square yields $\mathbb E S_{\bf1}(w(u))\le1+360(\delta+u^2)+o(1)$ and $S_{\bf1}(w^0)\ge1-o(1)$ by (2). Adding $3K^2m$ to the moment comparison gives
$$
 \mathbb E S_f(w(u))\le S_f(w^0)+800(\delta+u^2)+o(1).
$$
The right side of (6) can therefore be replaced by $x^2 S_f(w^0)+800x^2\delta+(800/3)x^4+o(1)$. For the tilted test use $2\sqrt{1-J}\ge2-J-J^2/4-J^3$ for $0\le J\le1/4$. The cubic costs at most $125x^3$. The coefficient of $m(x)$ in the lower bound is at least $10(1-x/2)^2-2-x-15x^2/2>0$. Substituting as before gives
$$
 (1+200x^2)\delta\ge x^2g/4-130x^3-o(1).
$$
For $g$ tending to a positive limit choose $x$ equal to that limit divided by $1040$. This is admissible since $g\le3$. The result is at least $g^3/(12\cdot1040^2)-o(1)$, which implies (8) by subsequence selection.

For instance, with uniform weights on a link $H$ and $f$ the indicator of a half, suppose all but an $o(1)$ fraction of vertices in that half see $(3/4+o(1))p|H|$ vertices of the half, and almost all vertices outside see $(1/4+o(1))p|H|$ there. With bounded normalized degrees this gives $g=3/8-5/16+o(1)=1/16+o(1)$. This tests a bias toward **more** edges inside a part. The maximum-cut test directly detects a bias in the opposite direction. See [the transfer to higher rows](uniform-links.md#a-leading-gain-for-a-restricted-family).

## Limit of the test

The operator identity excludes positive macroscopic correlations that pass the ordinary quadratic lower bound. A graph with asymptotically uniform edges on every tested distribution passes both. In the two-sample problem at sample fraction $1/2$ and witness fraction $0.64$, excluding equality gives an unspecified improvement over the exponent cost $0.0196$. The [existing lower comparison](union-lower.md#pair-result) needs a cost above $0.07$ to force a contradiction at the triangle-free ceiling. No quantitative separation of that size is proved here.

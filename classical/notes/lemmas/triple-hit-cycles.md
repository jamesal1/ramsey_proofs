# Triple intersections and four-cycles in edge links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. See the proof flow. This gives a leading saving for a restricted family and a necessary condition for approaching the factorial bound. The argument has not been checked in Lean.

## The distribution to measure

Let $G$ be $K_5$-free on $n$ vertices with $\alpha(G)<t$. Write
$$
 L=\log t,\qquad V=t^2/L,\qquad U=t^3/(2L^2),\qquad n_*=t^4/(6L^3).
$$
Let $\mathcal D$ be the directed edges of $G$, $N=|\mathcal D|$. For $f=ab$ write $S_f=N(a)\cap N(b)$, $s_f=|S_f|$, $J_f=G[S_f]$ and $\sigma_f=s_f/V$. The preceding Ramsey bounds give $\Delta(G)\le(1+o(1))U$ and $s_f\le(1+o(1))V$. Each $J_f$ is triangle-free with maximum degree at most $t$. Use the ordered flags
$$
 \mathcal F=\{(f,e): f\in\mathcal D,\ e\in\mathcal D(J_f)\},
 \qquad |\mathcal F|\le(1+o(1))NVt .
$$
These are pairs of opposite directed edges in a four-clique. Empty sums normalized by a zero count are set to zero.

Use [three independent hits](three-hits.md#the-intersection-inequality) in the same initial graph. A move at $i$ removes $N[i]$ with weight one or $\{i\}$ with weight $h_i\ge0$. Multiply each weight by the number of vertices removed from $S_f$ and normalize by
$$
 R_f=\sum_{i\in S_f}(1+d_i+h_i).
$$
Take $D\sim U$ with $1+d_i+h_i\ge D$. For example use $D=\max(U,1+\Delta(G))$ and $h_i=D-1-d_i$, so $R_f=s_fD$. The initial rates in [two-hit deletion](two-hit.md#target-and-clock) also work at target $D\sim U$, after cancelling the common rate factor.

Let $p_{fe}$ be the probability of hitting both endpoints of $e$ in one draw. Let $Z_f\subseteq S_f$ be the intersection of the three removed sets within $S_f$. Define
$$
 M_3=\frac1{NVt}\sum_{(f,e)\in\mathcal F}
       \left(\frac{R_f p_{fe}}{V^2}\right)^3
 =\frac2{NVt}\sum_f\left(\frac{R_f}{V^2}\right)^3
       \mathbb E e(G[Z_f]),\qquad
 A_3=\frac1{NVt}\sum_{(f,e)\in\mathcal F}
       \left(\frac D V p_{fe}\right)^3 .
$$
The first equality counting edges uses independence of the draws, with no independence assumption between vertices. Both moments are at most $1+o(1)$. We obtain
$$
 \boxed{\displaystyle \frac n{n_*}\le 1-\frac{M_3^3}6+o(1),
 \qquad \frac n{n_*}\le 1-\frac{A_3^3}{15}+o(1).} \tag{1}
$$

In particular, for uniform $f$ put $X=e(G[Z_f])$, taking zero for empty links. Since $2(D/V)^3/(Vt)\sim 1/(4L^2)$,
$$
 A_3=(1+o(1))\frac{\mathbb E X}{4L^2}.
$$
Thus $\Pr(X\ge 4\eta L^2)\ge\beta$ for fixed positive $\eta,\beta$ saves at least $(\beta\eta)^3/90$ in the coefficient multiplying $t^4/L^3$, up to $o(1)$. The expectation also detects contributions from rare large intersections. This test uses the edge count in the triple intersection. Its order alone does not determine that count.

For each flag write $W_{fe}$ for the number of edges from $S_f$ to $S_e$ and $b_{fe}=W_{fe}/V^2$. These sets are disjoint since a vertex in both would complete a five-clique. For $e=xy$ there is an exact formula
$$
 R_fp_{fe}=W_{fe}+2+d_{J_f}(x)+d_{J_f}(y). \tag{2}
$$
Only pivots in $S_e$ or at $x,y$ hit both. The former contribute the crossing edges and the latter their closed degrees in $J_f$. Thus $M_3=(NVt)^{-1}\sum b_{fe}^3+o(1)$ uniformly, independently of the discard weights. Also $z_{fe}=Dp_{fe}/V\le(s_e+2)/V$ because each pivot hits at most $s_f$ points. We will prove the more informative distribution bound
$$
 \boxed{\displaystyle \frac n{n_*}\le 1-
 \frac1{6NVt}\sum_{\mathcal F} b_{fe}^9+o(1).} \tag{3}
$$
For example, at least $\beta NVt$ flags with $R_fp_{fe}\ge\delta V^2$ save $\beta\delta^9/36$ in the coefficient multiplying $t^4/L^3$, for fixed positive $\beta,\delta$.

## A finite counting inequality

For a graph $H$ let $F_4(H)=\operatorname{tr}(A_H^4)$ count ordered closed walks of length four, including repetitions. Put $d_*=\max_f\Delta(J_f)$ and $m_*=\max_f 2e(J_f)$. For a flag let $S=S_f$, $T=S_e$, $W=W_{fe}$. Let $C_{fe}$ count tuples $(z,z',w,w')$ forming a four-clique with $z,z'\in S$ and $w,w'\in T$. For any $K_5$-free graph,
$$
 \sum_{\mathcal F:W_{fe}>0}\frac{C_{fe}^4}{W_{fe}^3}
 \ \le\ d_*^4 m_*^2\sum_{g\in\mathcal D}F_4(J_g). \tag{4}
$$

Fix the flag. For each directed crossing edge $g=zw$ from $S$ to $T$ put
$$
 P=S\cap S_g,\qquad Q=T\cap S_g,\qquad m_g=e(P,Q).
$$
Then $|P|,|Q|\le d_*$ by the degrees of $z$ in $J_f$ and $w$ in $J_e$, and $\sum_g m_g=C_{fe}$. The number of ordered closed walks alternating between $P,Q$ starting in $P$ is at least $m_g^4/(|P|^2|Q|^2)$ when the sets are nonempty. Indeed sum squared common degrees over ordered pairs of $P$, then apply Cauchy to the squared degrees in $Q$. Empty sets contribute zero. By convexity the total for the flag times $d_*^4$ is at least $C_{fe}^4/W^3$.

Now fix $g=zw$ and an ordered walk $z'w'z''w''z'$ in $J_g$. Each preimage needs $f$ to be a directed edge in $J_{zz'}$ and $e$ to be a directed edge in $J_{ww'}$, because $z,z'\in S_f$ and $w,w'\in S_e$. The edges $zz'$ and $ww'$ exist by membership in $J_g$. There are at most $m_*^2$ choices. The direction of $g$ and the start of the walk are already specified. This proves (4).

**Check of multiplicities.** In the complete four-partite graph with parts of size $r$, each link is $K_{r,r}$, $d_*=r$, $m_*=2r^2$, $W=4r^2$, $C_{fe}=4r^4$ and $F_4(J_g)=2r^4$. There are $2r^2$ flags per directed first edge. Both sides of (4) are $8Nr^{12}$. This checks the finite counting step only.

## From crossing edges to a leading gain

In either link every nonnegative vertex function $q$ bounded by a fixed constant satisfies
$$
 \sum_{ij\text{ directed edge}}q_iq_j
 \ge (t/V)\left(\sum_i q_i\right)^2-o(Vt).
$$
This follows from the [uniform triangle-free subset estimate](flag-link-cuts.md#a-bound-in-terms-of-link-cuts) by sampling vertices independently with probabilities proportional to $q$, taking the same fixed bound as denominator, and using Jensen.

Fix a flag. Use $\int$ for the sum over its $W$ directed crossing edges divided by $V^2$, so $\int 1=b=b_{fe}$. At each $g$ put
$$
 r=|P|/t,\qquad s=|Q|/t,\qquad u=(r+s)/2,\qquad d=m_g/t^2 .
$$
For any bounded nonnegative function $h$ on the crossings we have
$$
 \left(\int h\right)^2\le\int u h^2+o(1),\qquad
 \left(\int u h\right)^2\le\int d h^2+o(1). \tag{5a}
$$
Here are the two counting steps.

1. Fix $w$ and give $z\in S\cap N(w)$ weight $h(zw)$, with zero weight elsewhere in $S$. Bound the weighted edge sum above by $\sum_z |P|h(zw)^2$ using $2ab\le a^2+b^2$. Sum the lower estimate over $w$ and use Cauchy over $|T|\le(1+o(1))V$ choices. Dividing by $V^2t$ gives $(\int h)^2\le\int r h^2+o(1)$. Reverse the roles for $s$ and average.
2. Fix a directed edge $zz'$ of $J_f$. In $T$ give $w\in N(z)\cap N(z')$ weight $h(zw)$, zero elsewhere. Bound the weighted edge sum above by the sum of squared weights times the degrees within this subset. Summing over $zz'$ gives exactly $\sum_g m_g h(g)^2$ as the upper bound. The total of the vertex weights over these choices is $\sum_g |P|h(g)$. Cauchy over at most $(1+o(1))Vt$ choices of $zz'$ and division by $V^2t^2$ give $(\int r h)^2\le\int d h^2+o(1)$. Reverse the roles and use convexity for $u$.

Take $h=(u+\epsilon)^{-1/2}$ with $\epsilon>0$ fixed. The first estimate gives $\int h\le\sqrt b+o(1)$. For $b>0$ Cauchy gives $\int 1/h\ge b^2/\int h$, hence
$$
 \int uh=\int 1/h-\epsilon\int h\ge b^{3/2}-O(\epsilon)-o(1).
$$
Apply the second estimate. Since $\sqrt{rs}\le u$ and $d=0$ if $rs=0$,
$$
 \int \frac d{\sqrt{rs}}\ge \int d h^2\ge b^3-O(\epsilon)-o(1)
$$
with zero contribution at $rs=0$. Jensen on mass $b$ now gives
$$
 \int\frac{d^4}{r^2s^2}\ge b^9-o(1).
$$
For uniformity, take any subsequence along which $b$ converges. If the limit is zero use nonnegativity. Otherwise divide the fourth power by $b^3$ and send $\epsilon$ to zero after taking the limit inferior.

The walk count for this flag is therefore at least $(b^9-o(1))V^2t^4$ by the alternating-walk estimate above. Sum over flags and use the same multiplicity bound $m_*^2\le(1+o(1))V^2t^2$ as in (4). This proves
$$
 \frac{\sum_{\mathcal F} b_{fe}^9}{NVt}
 \le \frac{\sum_g F_4(J_g)}{NVt^3}+o(1). \tag{5}
$$

For each $g$ we have
$$
 \sigma_g+\frac{F_4(J_g)}{6Vt^3}\le 1+o(1). \tag{6}
$$
Indeed for $s_g=o(V)$ use $F_4(J_g)\le s_g t^3$. Otherwise the mean degree $d$ of the link lies between $s_g/t-1$ and $t$, so $\log d\sim L$. Apply the [four-cycle correction](four-cycle-variance.md#a-correction-to-the-independence-bound) with $\alpha<t$, dropping its nonnegative variance term. The off-diagonal sum of squared codegrees equals $F_4(J_g)-\sum_i d_i^2$. Thus
$$
 (1-o(1))s_g L/t
 \le t-\frac{F_4(J_g)-\sum_i d_i^2}{6s_g t^2}.
$$
Use $\sum_i d_i^2\le s_g t^2$ and $s_g\le(1+o(1))V$ to conclude (6), uniformly by subsequences.

Write $\bar\sigma=N^{-1}\sum_g\sigma_g$. When $n=\Omega(n_*)$ the [average order transfer](uniform-links.md#a-leading-gain-for-a-restricted-family) gives $n/n_*\le\bar\sigma+o(1)$. Average (6) and use (5) to obtain (3). If $n=o(n_*)$ the conclusion is immediate from the moment ceilings.

Hölder and $|\mathcal F|\le(1+o(1))NVt$ show that $M_3^3\le\sum b_{fe}^9/(NVt)+o(1)$. For the second inequality of (1), $R_f\ge s_fD$ gives $M_3\ge\sum_{\mathcal F}\sigma_f^3z_{fe}^3/(NVt)$. Since $z_{fe}\le1+o(1)$ and there are at most $(1+o(1))Vt$ flags per first edge,
$$
 A_3-M_3\le 3(1-\bar\sigma)+o(1).
$$
The derivative of $x^3$ is at most $3+o(1)$ on this range. By (5) and (6) we therefore have $A_3^3\le(6+9)(1-\bar\sigma)+o(1)$, as claimed.

For fixed $k>5$ apply (3) separately in the common neighborhood of each ordered $(k-5)$-clique. Each such graph is $K_5$-free. The same average order transfer through the first $k-5$ steps bounds $n/(t^{k-1}/((k-2)!L^{k-2}))$ by the average of those orders divided by $n_*$, up to $o(1)$ at positive relative order. Thus the relative savings in (3) can be averaged over these cliques.

## What remains at the ceiling

Suppose $n\sim n_*$. Equation (1) forces $A_3,M_3=o(1)$. In the opposite direction the draft [uniformity statements](uniform-links.md#statements) imply that with probability tending to one for a uniform flag,
$$
 b_{fe}\ge (3-o(1))L/t,\qquad
 (6-o(1))(L/t)^2\le p_{fe}=o(L/t) \tag{7}
$$
where the probability bounds use $R_f\sim s_fU$ uniformly on nonempty links, as for equalized weights. The upper estimate is in probability. The argument for the lower estimate must account for the bias of sampling a common neighbor of the second edge.

For a directed edge $f$ and vertex $w$ let $a_{fw}=|S_f\cap N(w)|$. Uniformity down the links at five gives $a_{fw}\sim 3t$ in mean absolute relative error for independent uniform $f,w$. Consequently the same holds in probability if we sample uniformly from
$$
 (f,x,w),\qquad x\in S_f,\quad w\in N(x),
$$
since this weights $(f,w)$ by $a_{fw}$. To add $y$ so that $e=xy$ and $w\in S_e$ we must weight this triple once more, by
$$
 \ell(f,x,w)=|S_f\cap N(x)\cap N(w)|.
$$
For typical $x$ its neighborhood has order $\sim U$ and is $K_4$-free. Inside it $f$ is a uniform directed edge and $w$ an independent uniform vertex. The same uniformity statement at four gives $\ell\sim 2L$ in probability. Exceptional $x$ have negligible weight because $2e(G[N(x)])d_x\le(1+o(1))U^2V$ and the typical value is asymptotic to this ceiling. Moreover the mean of $\ell$ is asymptotic to $2L$ since the total counts before and after adding $y$ are respectively
$$
 (1+o(1))NVU,\qquad \sum_{(f,e)\in\mathcal F}s_e\sim NVt\,V .
$$
Here $|\mathcal F|\sim NVt$ by clique saturation, and the symmetry in $f,e$ makes $s_e\sim V$ typical. The normalized nonnegative weight $\ell/(2L)$ thus converges to one in mean absolute deviation. Weighting by it preserves the high-probability lower bound on $a_{fw}$.

For a uniform flag, all but $o(V)$ of the $w\in S_e$ therefore have $a_{fw}\ge(3-o(1))t$ with high probability. Sum over $w$ to get $W_{fe}\ge(3-o(1))tV$, proving (7) by (2). This only yields $M_3\ge(27-o(1))(L/t)^3$. The error in (1) need not be smaller than the resulting saving.

Even a zero edge term in the [three-hit inequality](three-hits.md#the-intersection-inequality) leaves $(t/s_f)^{1/3}$ in its bound on the mean hit fraction. For $s_f\sim V$ the old edge term was already polynomially small. A universal improvement still needs either a positive lower bound on the normalized moment or a separate exclusion of the small-moment case. No example attaining the ceiling is implied by (7).

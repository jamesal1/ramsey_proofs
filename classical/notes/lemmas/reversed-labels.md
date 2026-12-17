# Triangles forced by pairs of labels

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. This develops the [two-label test](shared-root-tests.md#what-changes-on-edges-outside-the-link) using the draft [uniformity theorem](uniform-links.md#statements). The argument has not been verified in Lean. All densities use ordered pairs. Independent draws from a finite set are uniform with replacement.

## Result for a random assignment

Write $L=\log t$, $q=L/t$, $p=\sqrt q$, $h\sim t^2/L$, $N\sim t^3/(2L^2)$. As in the previous test, take a triangle-free graph $H$ on $h$ vertices with $\alpha(H)<t$, join a root $x$ to exactly $H$, and independently assign to each of $N$ outside vertices $y$ a pair of independent labels $(a_y,b_y)$ from $H$. Prescribe the neighbors of $y$ inside $H$ to be
$$
 S_y=N_H(a_y)\cup N_H(b_y).
$$
The outside edges can be chosen after seeing the entire assignment. A completion must be $K_4$-free with independence number below $t$.

Fix $0<\eta<1/2$ and put
$$
 F(i,j)={\bf1}\{|N_H(i)\cap N_H(j)|\le(1/2+\eta)L\}.
$$
If completions have probability bounded away from zero along a sequence, then along that sequence, for every fixed $\beta>0$,
$$
 \boxed{\quad\min_{|W|\ge\beta h}\Pr_{i,j\in W}(F(i,j)=1)
 \ \ge\ ((4/3)^{1/4}-o(1))\sqrt{L/t}.\quad} \tag{1}
$$
This replaces the earlier threshold $1.01$ by $C_*=(4/3)^{1/4}\approx 1.07457$. The argument leaves equality at $C_*$ open. This restriction concerns a specific incidence model. It does not change the general Ramsey coefficient.

The idea is to look inside $N(v)$ for $v\in H$. For rows whose first labels both see $v$, matching the first labels to one another is inefficient. Almost all actual edges must instead match the first label of each row to the second label of the other. A relation just dense enough to supply these edges would also supply triangles that cannot all be removed.

## A triangle obstruction for a relation on two sets

Let $B\subseteq A\times D$ be deterministic. Take $m$ independent rows $(a_i,b_i)$ with the product law on $A\times D$. Join distinct rows $i,j$ in a candidate graph $P$ when
$$
 B(a_i,b_j)B(a_j,b_i)=1.
$$
Suppose $p\to0$, $mp^4\to\infty$. We will use the following three requirements on a triangle-free graph $J$ on these rows.

1. All but $o(m^2p^2)$ of its ordered edges are in $P$, and $\Delta(J)=O(mp^2)$.
2. Uniformly over row subsets $R$, $2e_J(R)=p^2|R|^2+o(m^2p^2)$.
3. For any $|R|=\Omega(m)$, all but $o(m^2)$ ordered pairs in $R$ have $(1+o(1))|R|p^4$ common neighbors in $R$ in $J$. The errors are uniform for each fixed minimum fraction.

**Claim.** Write $C_*=(4/3)^{1/4}$. If the density of $B$ is at most $c_0p$ for fixed $1\le c_0<C_*$, with high probability no such $J$ exists. More precisely, for any vanishing error tolerances and fixed degree constant the probability of success tends to zero. The proof uses the [weighted triangle budget](triangle-retention.md#finite-proof-and-exact-slack) at one link. It replaces a previous hard cutoff proof giving $1.01$.

### Restricting the degrees

Choose a fixed $\delta>0$ so small that $D_*=(c_0+\delta)/(1-\delta)<C_*$. As long as either side has at least a fraction $\delta$ of its labels with relative degree above $(c_0+\delta)p$ in the current rectangle, discard those labels on that side. The mean divided by $p$ starts at most $c_0$ and drops by at least $\delta^2$ per step, by averaging the two parts. The retained fraction at a step is at least $\delta/(c_0+\delta)$ by the mean bound. Thus there are boundedly many steps and both final fractions are bounded below. Now discard the remaining high labels simultaneously on both sides. In the restricted relation $B'$ all relative degrees are at most $D_*p$.

This rectangle was fixed before the draws. Its row count $M$ is of order $m$ with high probability, and conditional on $M$ the rows in it have the restricted product law. In particular $Mp^4\to\infty$. All subsequent expectations on labels are under this product law. Requirements 2 and 3 are used only on this rectangle.

### Using common neighbors before counting triangles

Let $u(a,a')$ be the fraction of right labels adjacent in $B'$ to both $a,a'$, divided by $p^2$. Define $w(b,b')$ on the other side in the same way. Each has mean at most $D_*^2$ by averaging squared relative degrees. The two quantities are independent on a random pair of rows. The candidate common-neighbor count conditional on the two rows has law
$$
 \operatorname{Bin}(M-2,p^4 u(a,a')w(b,b')).
$$
If success has probability bounded below along a sequence, then $uw\ge 1-o(1)$ in probability on the product law. Indeed removing the noncandidate edges from $J$ destroys $o(M^3p^4)$ ordered paths of length two by requirement 1. Almost every pair of retained rows still needs at least $(1-o(1))Mp^4$ common neighbors by requirement 3. For any fixed shortfall in the parameter $uw$, the binomial probability of reaching the required count tends to zero. The empirical fraction of pairs with the parameter shortfall concentrates about its expectation, since disjoint pairs of rows are independent. This proves the assertion without conditioning the labels on success.

Pass to a subsequence with weak limits of both normalized codegrees, possible by the first moment bounds. The limits are independent, so the product of their essential infima is at least one. Otherwise both would be simultaneously small enough to violate the product bound with positive probability. Interchange sides so the essential infimum $\beta$ of the limit of $w$ is at least one. Put $\alpha=1/\beta$. Thus $1\le\beta\le D_*^2$ and
$$
 \mathbb E(\alpha-u)_++\mathbb E(\beta-w)_+=o(1),
 \qquad \mathbb E(w-\beta)_+\le D_*^2-\beta+o(1). \tag{2}
$$
The shortfalls are bounded continuous functions. No convergence of upper tails is needed.

### Reweighting triangles with large edge loads

On each pair of rows set $f_{ij}=\min(1,\alpha/u_{ij})$ and $g_{ij}=\min(1,\beta/w_{ij})$, taking a factor to be one for a zero denominator. Give each ordered candidate triangle weight
$$
 \prod_{i<j} f_{ij}g_{ij}.
$$
Conditional on two rows forming a candidate edge, the expected weight of its completion by a fresh row, including the indicator that the triangle exists, is at most
$$
 p^4u_{12}w_{12} f_{12}g_{12}\le p^4. \tag{3}
$$
This is why the two normalizations were chosen reciprocal.

To lower bound the mean triangle weight first omit all $g$ factors. Conditional on the three left labels, each right label must see the other two left labels, independently. The resulting expectation is $p^6\mathbb E\prod_{i<j}\min(u_{ij},\alpha)=(\alpha^3-o(1))p^6$ by (2).

The loss from restoring $g_{12}$ is bounded by integrating out $b_3$ together with $f_{12}$ at cost at most $\alpha p^2$. Drop the other $f$ factors. Given $b_1,b_2$, the point $a_3$ must see both, and $a_1,a_2$ must see $b_2,b_1$ respectively. These conditions cost at most $p^2w_{12}(D_*p)^2$. Multiplication by $1-g_{12}$ replaces $w_{12}$ by $(w_{12}-\beta)_+$. Summing the three possible losses, the expected weight including the triangle indicator is at least
$$
 \begin{aligned}
 p^6\big(\beta^{-3}-3D_*^2\beta^{-1}(D_*^2-\beta)-o(1)\big)
 \ \ge\ p^6\big(1-3D_*^2(D_*^2-1)-o(1)\big). \tag{4}
 \end{aligned}
$$
Indeed the derivative of the bracket before the error is $3(D_*^4\beta^2-1)/\beta^4\ge0$ on this interval.

The total ordered weight concentrates to within $o(M^3p^6)$. Conditional on one specified row the expected weight is $O(p^6)$ by the candidate neighbor probability at most $(D_*p)^2$ and (3). Conditional on two rows use (3) and the probability $O(p^2)$ of a candidate edge. The variance contributions from sharing one, two or three rows are $O(M^5p^{12}+M^4p^{10}+M^3p^6)$ in total, since weights are bounded by one. This suffices.

The candidate edge density is at most $(D_*^2+o(1))p^2$ with high probability by the variance $O(1/M)=o(p^4)$ for row-pair averages. Requirements 1 and 2 leave at most $(D_*^2-1+o(1))M^2p^2$ ordered candidate edges missing from $J$. Conditional on a candidate edge its total completion weight is a sum of independent variables in $[0,1]$ with mean at most $Mp^4$ by (3) and variance at most $Mp^4$. Its expected positive excess above $Mp^4$ is therefore $o(Mp^4)$. Multiply by the edge probability, sum and apply Markov. The total excess over all ordered edges is $o(M^3p^6)$ with high probability, even for deletions chosen after seeing every row.

Every candidate triangle must be lost. Counting three possible missing edge positions, (4) requires
$$
 1-3D_*^2(D_*^2-1)\le 3(D_*^2-1)+o(1),
 \qquad\text{hence}\qquad 4\le 3D_*^4+o(1).
$$
This contradicts the choice of $D_*$.

## Passing from the parent to a triangle-free link

Take a deterministic $W$ witnessing a putative failure of (1). We give a slightly more general argument with first labels in $W$ and second labels in $Z$, both of positive relative size. Initially take $Z=W$. In the general version assume that the densities of $F$ on $W^2,Z^2,W\times Z$ are all $O(p)$. Denote the full codegree divided by $L$ in $H$ by $c(i,j)$.

For outside edges between rows $(a,b),(a',b')$ in $W\times Z$, the [contact matrix](shared-root-tests.md#what-changes-on-edges-outside-the-link) has row and column sums $1+o(1)$ apart from $o(N^2q)$ exceptions. This follows from the contact estimates in the parent and its typical links. It does not require that $x$ itself be typical. The random assignment gives the two label neighborhoods size $(1+o(1))t$ each and overlap $o(t)$ for almost all rows. Moreover any $o(N^2q)$ exceptional ordered outside edges contribute only $o(N^2qL)$ to the sum of $|S_y\cap S_z|$, by the mean absolute error in [equation (8)](shared-root-tests.md#what-changes-on-edges-outside-the-link) applied to each label neighborhood separately. This last control is essential when passing to links.

### Which matching survives?

For every fixed $0<s<1/2$, apart from $o(N^2q)$ actual ordered edges under consideration, either
$$
 c(a,a'),c(b,b')\le s,\qquad\text{or}\qquad c(a,b'),c(a',b)\le s. \tag{5}
$$
To see this, the matrix sums first give a matching with both entries in $F$. If neither alternative in (5) holds, opposite entries differ by $o(1)$, so every entry is at most $1-s/2$ for large $t$. On every macroscopic label rectangle the density of $c\le1-s/2$ is $o(1)$ by the typical codegree in $H$.

Here one must control the degrees of the two matched pairs. Disregard labels of relative $F$-degree exceeding $Kp$ on any of the relevant rectangles, for $K$ tending to infinity sufficiently slowly. The discarded labels occupy $o(1)$ of either side by the assumed density bounds. They occur on $o(N)$ rows with high probability, so account for $o(N^2q)$ actual edges by the parent degree cap. Now reveal the two labels of a nonmatching entry first. Its low-codegree test costs $o(1)$, and the remaining two independent labels must each pass a prescribed matching test at cost at most $Kp$ each. Choose $K$ slowly enough that the product is $o(p^2)$. Markov's inequality on the number of candidate pairs proves (5). This count only uses randomness of the assignment.

For a vertex $v\in H$ keep precisely the rows in
$$
 Y_v=\{y:a_y\in W\cap N_H(v),\ b_y\in Z\}.
$$
The first alternative in (5) contributes at most $sL$ links $Y_v$ per ordered edge. The exceptional edges have negligible total contribution by the preceding mean absolute error bound. Taking the limit first at fixed $s$ and then sending $s$ to zero, we obtain, for **any fixed** $s_0>0$,
$$
 \sum_{v\in H}\#\{(y,z)\in Y_v^2:y\sim z,\quad
         \max(c(a_y,b_z),c(a_z,b_y))>s_0\}=o(N^2qL). \tag{6}
$$
Indeed use (5) with $s<s_0$ in this estimate. This step uses actual edge counts of order $O(N^2q)$, so it does not require a rate for contact concentration.

### Verifying the three hypotheses

Put $U=t^2/L$, $\omega=|W|/h$, $\zeta=|Z|/h$. For almost all $v\in H$, cut uniformity gives $|W\cap N_H(v)|=(\omega+o(1))t$. Consequently
$$
 m_v=|Y_v|=(\omega\zeta/2+o(1))U
$$
with high probability for a random such vertex, by binomial concentration. The same argument counting rows that hit $v$ with either label gives $|N_G(v)|\sim U$ for almost all $v$ since $d_H(v)\sim t$. This supplies a tight triangle-free link even if the original root is exceptional. Conditional on $m_v$, the rows of $Y_v$ have independent product labels on $(W\cap N_H(v))\times Z$.

Inside $N_G(v)$, take $J=G[Y_v]$. Its maximum degree is at most $t$, which is $O(m_vp^2)$. Since $hU^2q$ has order $N^2qL$, (6) gives requirement 1 for almost every $v$ with
$$
 B(i,j)={\bf1}\{c(i,j)\le s_0\},\quad
 i\in W\cap N_H(v),\quad j\in Z .
$$
Requirement 2 follows from uniform cuts in the tight link. For requirement 3, take any $R\subseteq Y_v$ of size $\Omega(U)$. For almost all $y\in R$ its degree into $R$ is $(1+o(1))q|R|$ by the same cuts. The set $I=N_J(y)\cap R$ is independent in the link. For almost every $z\in R$ it has $q|I|+o(L)$ contacts with $z$ by the independent-set contact theorem there. These are exactly the common neighbors in $R$. The error bounds are uniform by the uniformity of both inputs. This proves requirement 3 since $p^4=q^2$ and $m_vp^4=\Theta(L)$.

### Transferring the density bound

For (1), use $s_0=1/2+\eta$ and $Z=W$. More generally put $F_{s_0}={\bf1}\{c\le s_0\}$. If its density on $W\times Z$ were at most $cp$ for some fixed $1\le c<C_*$, the mean density of the restricted relations $B$ over typical $v$ would be at most $(c+o(1))p$. Indeed each pair $(i,j)$ is counted $d_H(i)\le t$ times, and the typical denominator is $(\omega+o(1))t|Z|$.

For precision about sampling, take a uniform $v$ independently of the assignment. If success has probability bounded below, conditional on success all three requirements hold with probability tending to one over the assignment and $v$, with slowly vanishing error bounds. Thus for all but $o(h)$ deterministic vertices $v$ the probability over the original assignments of meeting these requirements with typical $m_v$ is bounded below. Choose a minimum-density template among these vertices before sampling. Its density is at most $(c+o(1))p$ by the same sum, and one can condition on a typical row count with success probability bounded below. This contradicts the triangle obstruction with $c<c_0<C_*$. There is no conditioning on successful assignments in the independent-row calculation.

This proves (1) by taking a minimizer before drawing the labels. It also proves the following stronger consequence in the regime of a sparse lower tail.

## When the lower tail has order at most p

If the global density of $F$ is $O(p)$, then for every fixed $s_0>0$ and every fixed minimum relative size for $W,Z$, the same proof gives
$$
 \boxed{\quad\Pr_{i\in W,j\in Z}\{c(i,j)\le s_0\}
 \ge ((4/3)^{1/4}-o(1))p.\quad} \tag{7}
$$
Indeed all three input rectangles have density $O(p)$ at the original cutoff. In particular all but $o(h)$ labels individually require at least $((4/3)^{1/4}-o(1))ph$ partners sharing at most $s_0 L$ neighbors. Otherwise take the deficient labels as $W$ and use $Z=H$. No conclusion at exactly zero common neighbors follows from this fixed-tolerance argument.

## A test without labels

Return to an arbitrary avoiding parent at the half ceiling. Choose a **typical** root $x$, write $H=G[N(x)]$, let $Y$ be the $N$ outside vertices, and retain the actual supports $S_y=H\cap N(y)$ with no representation assumption. Here $U=t^2/L$, $h\sim U$ and $N\sim U/(2q)$. For each $y$ choose any independent $I_y\subseteq S_y$, allowing all choices to depend on the entire graph.

For a uniform ordered outside edge $yz$,
$$
 |S_y\cap S_z|=2L+o(L),\qquad
 |I_y\cap S_z|=q|I_y|+o(L) \tag{8}
$$
in mean absolute error. For the first assertion take a uniform edge $yz$ in the parent **before** drawing $x$. Its common neighborhood is independent, has size at most $t$, and has size $(1+o(1))t$ on almost every edge. The parent contact theorem gives the first assertion averaged over $x$. Pass to typical $x$ by Markov and restrict to outside edges, which have relative measure tending to one. The second assertion is [the earlier contact estimate](shared-root-tests.md#what-changes-on-edges-outside-the-link). In particular the sum of $|S_y\cap S_z|$ over **any** $o(N^2q)$ outside edges is $o(N^2qL)$.

For independent uniform $y,z\in Y$, the parent contact theorem gives $|I_y\cap S_z|=2q|I_y|+o(L)$ in mean absolute error. The expected total overlap is $(4+o(1))L$ by summing the squared outside degrees of vertices of $H$ divided by $N^2$. Almost all these degrees are $(1+o(1))U$ by typicality of $x$ and the fact that $H$ has maximum degree below $t$. This expectation alone does not assert concentration of the total on ordinary pairs.

If $|I_y|=(1+o(1))t$ for almost all rows, split $S_y$ into $I_y$ and its complement. On almost every edge the four intersections of these two parts with the corresponding parts at $z$, divided by $L$, form a matrix with **every row and column sum $1+o(1)$**. This follows by subtraction in (8) and symmetry. The complement need not be independent. One can also use (8) with the actual sizes when the independent choices are smaller.

### A joint budget for forbidden cliques

Fix small constants $\epsilon,\rho>0$. Start with all unordered outside pairs that pass (8) within $\epsilon L$ in both directions, including the total test. Remove pairs whose two supports share an edge of $H$. Repeatedly remove vertices with fewer than $(1-\rho)U$ candidate neighbors and edges with fewer than $(1-\rho)t$ candidate common neighbors. Call the stable candidate graph $P$, restoring discarded vertices as isolated points. The [clique deletion argument](shared-root-tests.md#repeating-the-triangle-test-until-it-stops) applied to the actual graph with edges touching $H\cup\{x\}$ and failing edges marked shows that $P$ contains a subgraph $J$ of the actual outside graph losing only $o(N^2q)$ actual edges. Indeed no edge of the surviving subgraph can be the first pruned from the candidates.

Take any $0\le\lambda\le1$. At each $v\in H$ choose an arbitrary weight $f_v:Y\to[0,1]$ supported on rows seeing $v$. Give each candidate pair capacity
$$
 w_{yz}=\lambda L+\sum_{v\in H} f_v(y)f_v(z).
$$
Consider all triangles of $P$ whose three supports have a common vertex, together with all four-cliques of $P$. Assign nonnegative masses to these objects, with the sum at each edge at most its capacity. Write $D$ for the total mass. A necessary condition for the parent is
$$
 \boxed{\quad D+\lambda LqN^2+\frac q2\sum_{v\in H}
 \left(\sum_{y\in Y} f_v(y)\right)^2
 \ \le\ \sum_{yz\in E(P)}w_{yz}+o(N^2qL).\quad} \tag{9}
$$
It holds simultaneously for every allowed choice. Each packed object must lose an edge in $J$ by four-clique avoidance. Hence $D$ is at most the missing capacity. The constant part of the retained capacity is $(1+o(1))\lambda LqN^2$. For the rest, almost every $v\in H$ has a tight triangle-free link by typicality of $x$. Its cut estimates extend to $[0,1]$ weights by integrating level sets, giving the displayed quadratic term with error $o(qU^2)$ per typical link. The other links cost $O(qU^2)$ each by the degree and codegree caps. Summing costs $o(hqU^2)=o(N^2qL)$. The passage from actual outside edges to $J$ costs at most the negligible total overlap on deleted edges in (8).

For instance, with $\lambda=0$ choose $f_v$ to indicate the rows where $v\in I_y$. If the mean chosen size is $(a+o(1))t$, Cauchy's inequality gives a required retained capacity of at least $(a^2/2-o(1))N^2qL$. The budget can be tested just by counting triangles. If each edge is in at most $K w_{yz}$ of a selected family of forbidden triangles, give every such triangle mass $1/K$. This is the deterministic counterpart of counting triangles with controlled edge costs above. A single missing edge is charged against its capacity across the entire family.

### A density consequence of the budget

Here is a sufficient condition to rule out a family of general supports. In the pruned graph $P$ take any collection of triangles with a common support vertex for each triangle. Suppose the maximum number per edge is $B>0$ and the average per edge is at least $rB$, with $0<r\le1$. Then
$$
 \frac{2e(P)}{N^2}\ge \left(\frac{2}{1-r/3}-o(1)\right)q.
$$
Indeed use $\lambda=1$, all $f_v=0$, and mass $L/B$ on each triangle. For example, if the average is at least half the maximum, a density below $(2.4-\delta)q$ for fixed $\delta>0$ excludes the ceiling. Dually, at density $(2+o(1))q$ one can hit **all** such triangles and all candidate four-cliques by deleting $o(N^2q)$ edges. To see this directly from the budget, take a maximal edge-disjoint family of these objects, each with mass $L$. Its union of edges meets every object. No bound on the maximum number of triangles containing an edge is needed for this last conclusion.

## Remaining cases

The test rules out a near-minimal supply of low-codegree pairs, including a shortage on a large subcollection. Higher supplies can leave enough freedom to delete every counted triangle. Also, the independent product law on the restricted labels is used both in (5) and in the triangle obstruction. The clique pruning lemma alone supplies no such law for general adaptive choices.

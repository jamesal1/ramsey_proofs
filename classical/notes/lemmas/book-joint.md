# Joint appearances of exceptional cliques at record orders

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. See the problem flow. The statements use restricted page colorings and [class priorities](book-groups.md#counting-classes-in-two-root-intersections). No machine verification of the asymptotics is claimed.

## Scope

Let $G$ avoid a book of $t$ pages and have independence number below $t$. Write $N=|G|$, $M=e(G)$, $L=\log t$. The target here is $11/7=3/2+1/14$. Put
$$
 k=L^{1/7},\qquad F=NL^{11/7}/t^3,\qquad
 b=\lfloor t/L^{5/7}\rfloor,\qquad D=\epsilon NL/t
$$
for fixed small $\epsilon>0$. We examine the case $F\to\infty$. By the [earlier estimates](book-pairs.md#the-finite-comparison), $F=O(\sqrt k)$ and $2M/N\ge(2-o(1))NL/t$. If the desired upper bound fails we may take records of $F$ with $N=n(t)=R(B_t,K_t)-1$.

There are two reductions.

1. At a record, disjoint exceptional cliques whose cross densities are all either zero or at least a fixed $\rho>2/3$ can cover at most $O_\rho(N/s^2)$ vertices when all have the same size $s=t^{o(1)}\to\infty$. This also bounds packings with irregular cross densities, with a loss **linear** in an auxiliary chromatic number.
2. For sets of $b$ pages, allow the exceptional clique to change with the sampled vertex. An unconditional packing bound shows that the case where appearances repeat with large intersections along edges can be removed at a cost $O_\epsilon(M/F)$ in total ambient degree. It holds even off records. In the remaining dense case there must be many edges $vx$ on which the two sampled cliques have a **nonempty but small relative intersection**. This gives a new sufficient condition for $11/7$ below.

Neither reduction bounds the unqualified sum of sampled clique numbers everywhere. There is still a separate test on the number of reused pairs, and the small-intersection case is open.

## A record bound for fixed cliques

The following applies to all disjoint independent classes of size $s$, so in particular to disjoint cliques of any graph $Q$ of nonedges. On classes put an irregular edge if the cross density is strictly between zero and $\rho$. Call the graph of these edges $E$. Define
$$
 \gamma=1-2(1-\rho)/\rho,\qquad t'=\lceil t/(s\gamma)\rceil .
$$
For $2\le t'<t$ at a strict record of $n(t)L^{11/7}/t^3$,
$$
 \boxed{\quad
 \alpha(E)\le n(t')<
 N(t'/t)^3(\log t/\log t')^{11/7}.\quad} \tag{1}
$$
Indeed first choose an independent subfamily in $E$, then apply the dense quotient just on that subfamily. Adjacent classes in the quotient have density at least $\rho$. Nonneighbors are anticomplete, so independent sets lift in full. For a uniform actual edge between adjacent classes, a common class contributes at least $\gamma s$ common neighbors in expectation by conditioning the two other edges of a triangle on the first one being present. Thus the quotient avoids at $t'$ and the record comparison applies.

For $s=t^{o(1)}\to\infty$, if all the classes cover fraction $\eta$ of $G$, then
$$
 \eta\le (1+o(1))\,\frac{1+\bar d(E)}{\gamma^3s^2},
 \qquad
 \eta\le (1+o(1))\,\frac{\chi_f(E)}{\gamma^3s^2}.
$$
Use the random-order bound and the fractional coloring bound on $\alpha(E)$ respectively. This allows $o(s^2)$ colors at positive coverage, improving the earlier $o(s^{2/3})$ exclusion. A maximal family of pairwise compatible classes (cross densities zero or at least $\rho$) cannot be large. It need not meet every possible class, since adding a disjoint class can create an irregular edge.

## A finite inequality when the clique changes

Take any disjoint sets $B$ of size at most $b$ and write $U$ for their union. For each $B$ and every ambient $v$, choose any
$$
 K_v=K_v(B)\subseteq A_v=B\cap N(v).
$$
In the application these are cliques of $Q$ with the small ones discarded. For $g_v=|K_v|$ and $r_{vx}=|K_v\cap K_x|$, define
$$
 E_B=\sum_v(|A_v|-g_v),\quad
 Z_B(p)=\sum_{(v,x)\text{ oriented edge}}
        r_{vx}\,\mathbf1_{\{0<r_{vx}^2<p g_v\}},\qquad p>0.
$$
This counts **shared members**, not just the number of edges carrying two cliques. The comparison is directional when the clique sizes differ. Put $S=\sum_{u\in U} d_u$, $W=\sum_{u\in U}d_u^2$, and $W_0=W-2t^2\sum_B e(G[B])$. Then
$$
 \boxed{\quad (W_0)_+^2\le N^2t\left(
 W+\frac{t^2 S}{p}+3t^2\sum_B E_B+2t\sum_B Z_B(p)\right).\quad} \tag{2}
$$

For ordered roots $x,y$ including repetitions take $G[U\cap N(x)\cap N(y)]$, deleting the ends of all edges internal to a class $B$. Its remaining order $m$ sums to at least $W_0$, since an internal edge has fewer than $t^2$ witnessing root pairs. Give each class an independent uniform priority, retaining each vertex whose class precedes all its neighboring classes. If $R$ counts contacts of vertices with distinct neighboring classes in this graph, the expected independent set size is at least $m^2/(m+R)$ by Cauchy. Hence $(\sum m)^2\le N^2t(\sum m+\sum R)$.

A contact of $v$ with $B$ requires $A_v\cap A_x\cap A_y\ne\varnothing$. For each discarded incidence $u\in A_v\setminus K_v$, at most $t^2$ ordered pairs of roots see the edge $uv$. For a discarded incidence at $x$ there are at most $t$ choices of $v$ seeing $x,u$ and at most $t$ choices of $y$ seeing $v,u$. The same holds at $y$. This charges at most $3t^2 E_B$ contacts where the intersection disappears.

For the remaining contacts take $u\in K_v\cap K_x\cap K_y$. If $0<r_{vx}^2<p g_v$ there are at most $r_{vx}$ choices of $u$, then at most $t$ choices of $y$. The two possible root positions give $2t Z_B(p)$. Otherwise both intersections have size at least $\sqrt{p g_v}$. For fixed $v$ with $g_v>0$,
$$
 \sum_{x\sim v} r_{vx}\le \sum_{u\in K_v}|N(u)\cap N(v)|\le tg_v.
$$
At most $t\sqrt{g_v/p}$ choices for either root remain. Squaring, summing and using $\sum_{B,v}g_v\le S$ proves (2). This argument does not require an anchor common to all the sampled cliques.

## Packing and the choice of scale

Suppose all $u\in U$ have ambient degree at least $D$, $bt^2=o(D^2)$, and each set admits choices with
$$
 E_B\le A|B|D/p,\qquad Z_B(p)\le A|B|Dt/p \tag{3}
$$
for a fixed $A$. Then $W_0\ge(1-o(1))W$, $W\ge DS$. Divide (2) by $W$ to obtain
$$
 \frac S{ND}\le (1+o(1))\left(\frac{Nt}{D^2}
           +(1+5A)\frac{Nt^3}{pD^3}\right). \tag{4}
$$
In particular this controls the degree sum, even when a few members of $U$ have very high degree. We used all $N$ possible choices for each root and only restricted the vertices eligible to extend the roots.

For the scales above, take $p=k/F$ and take any fixed $A=O_\epsilon(1)$. The two terms without constants in (4) are $1/(\epsilon^2 F k^3)$ and $1/(\epsilon^3 F)$, respectively. Thus the union of any disjoint family obeying (3) costs $O_\epsilon(M/F)$ in degree sum.

Here is why the choice $11/7$ occurs. At target exponent $1+\theta$ write $\delta=2\theta-1$. To absorb the class cost in (4) one can take $p=L^\delta/F$ with $F=NL^{1+\theta}/t^3$. For $b=t/L^\beta$ the cost of adjacent pairs within $B$ relative to $bD$ is $O(L^{\theta-\beta}/F)$, so $\beta\ge\theta+\delta$ suffices. Dropping cliques of size up to $F L^\delta$ costs at most $NF L^\delta$, which is $O_\epsilon(bD/p)$ if $1-\beta\ge2\delta$. With these simultaneous requirements one can take $\theta=4/7$, $\beta=5/7$. This is a choice for this test, not an impossibility result for larger exponents.

## What must happen inside the remaining page sets

Use the same pair graphs with $\theta=4/7$. In particular $q=\lceil t e^{-L^{4/7}}\rceil$. For a nonedge $yz$, write $h_{yz}$ for its ambient common order and $R_q(y,z)$ for the number of edges of its common neighborhood having codegree there at least $q$. Then
$$
 P:\quad R_q\ge q(q+1)/2,\qquad
 Q:\quad R_q\ge t^2/L^{8/7},\quad h_{yz}\ge t\exp(L^{4/7}/\log L).
$$
Let $X=\xi L^{4/7}$, where $\xi>0$ is sufficiently small and fixed. Call $B$ eligible if it has order $b$, all vertices have ambient degree at least $D$, at most $t^2e^{-6X}$ pairs are missing from $G[B]$, and each missing pair satisfies the reuse requirement of $Q$. For each $v$, use any maximum clique of $Q[B\cap N(v)]$, discarding the entire clique if its size is at most $s=\lfloor Fk\rfloor$. Write $K_v$ for the resulting choice, including the possibility of an empty set.

The loss in (2) satisfies
$$
 E_B\le Ns+b^2t/2+t^3\exp(-6X+L^{4/7}/\log L)
       =O_\epsilon(bD/p)=o(bD). \tag{5}
$$
In each sample, losing one vertex per missing $Q$-edge suffices by the sampled clique inequality. Adjacent pairs of $G$ have cost at most $t$ each. Other pairs outside $Q$ have the displayed ambient overlap cap. For the last comparison use $bD/N\sim\epsilon k^2$ and $bt/D=1/(\epsilon F k)$ up to rounding.

Take a maximal disjoint family of eligible sets for which **some** choices give $Z_B(p)\le bDt/p$, and delete the union of the family from consideration. Equation (4), with the fixed constant $A$ from (5) increased to at least one, bounds its total ambient degree by $O_\epsilon(M/F)$. All definitions still refer to the original graph. Every remaining eligible $B$ satisfies, for **every** choice,
$$
 \boxed{\quad
 \sum_{\substack{(v,x)\ \text{oriented edge}\\
       0<|K_v\cap K_x|< |K_v|/F}}
 |K_v\cap K_x|>\frac{F}{k} bDt .\quad} \tag{6}
$$
Indeed $g_v>Fk$ whenever nonzero, so $\sqrt{p g_v}<g_v/F$. This conclusion is stronger than a requirement for large cliques alone. Large identical cliques at adjacent vertices have zero cost in (6), as do disjoint cliques. Only intersections that are small and nonempty contribute.

### A sufficient test at exponent 11/7

Suppose $A_w\subseteq N(w)$ have $\sum_w|A_w|\ge2\eta M$ for fixed $\eta>0$ and that $e(P[J])=O(tq)$ for $J=A_w\cap N(v)$, $v\in A_w$. Choose $\epsilon<\eta/4$ and $\xi$ sufficiently small depending on $\epsilon,\eta$. If every eligible $B$ in every such $J$ admits choices with the sum in (6) at most $bDt/k$ times a fixed constant, then $N=O(t^3/L^{11/7})$.

To prove this, assume $F\to\infty$. Discard orientations ending at degree below $D$, costing at most $ND$. As in the proof of the sampled test, discard orientations losing more than $t^3 e^{-10X}/2$ paths in the simultaneous removal, costing $O(Me^{-X})$. Discard also orientations ending in the union from (4). On every further restriction the remaining links have at most $t^3e^{-10X}$ ordered induced paths in each vertex neighborhood by the same $P$ count, provided $11\xi<1$. If such a link has order above $3t^2/X$, the [local independence lemma](book-paths.md#the-local-independence-lemma) and dense set extraction give a set $C_0$ in a tested page set with the following properties. It has size at least $(1-o(1))m$ with $m\ge t/(400X)$, at most $t^2e^{-6X}$ missing pairs, and each missing pair has $R_q\ge m^2/4\ge t^2/L^{8/7}$ for small enough $\xi$. All $b$-subsets are eligible, since the witnesses are still measured in $G$. Equation (6) precludes any such subset under the additional test. Summing the remaining order bound gives
$$
 2\eta M\le ND+O(Me^{-X}+M/F)+3Nt^2/X,
$$
contradicting the mean-degree bound. This argument needs no assumption on the number of colors of $Q$.

Even without the additional test, if the $P$ hypothesis holds, **disjoint** remaining eligible sets satisfying (6) can be packed to cover total degree $\Omega_\eta(M)$. Keep discarding orientations ending in newly found eligible sets, each time insisting on a fresh set in a surviving link. At termination the same order bound holds. The displayed comparison with the extra degree cost of the new packing forces the claim.

## Applying the record comparison to overlapping appearances

There is no need to postulate disjoint sampled cliques. At a record, let $\mathcal L$ be **any multiset** of $s$-vertex $Q$-cliques for which $2\le t'<t$ in (1). For two independent uniform occurrences $I,J$ from this list, with replacement, put $a_u=\#\{I:u\in I\}$. Then
$$
 \boxed{\quad
 \Pr(I\cap J=\varnothing,\ 0<e(I,J)<\rho s^2)
 \ \ge\ \frac1{n(t')}-\frac{\sum_u a_u^2}{|\mathcal L|^2}.\quad} \tag{7}
$$
Make the conflict graph on indices by joining intersecting pairs and irregular disjoint pairs. Its independence number is at most $n(t')$ by (1). By the random-order bound the probability of equality or conflict is at least $1/n(t')$. Intersections, including equality, cost at most the second term by the union bound. For a **single** tested page set this error can dominate. The packing by total degree is essential in the next application.

Use the new packing covering $\Omega_\eta(M)$ in the preceding paragraph, at a record satisfying the $P$ hypothesis. For every $B,v$ split $K_v$ arbitrarily into disjoint $s$-sets, dropping a remainder of size below $s$. List all the resulting occurrences. By (5) and $Ns=O_\epsilon(bD/p)$, the lost mass is $o(1)$ of the packed degree sum. Thus $s|\mathcal L|=\Omega_\eta(Nd)$ where $d=2M/N$. Also $a_u\le d_u$ since the sets $B$ are disjoint and any one sampling vertex contributes at most once to $u$.

The [two-root moment inequality](book-pairs.md#the-finite-comparison) gives $w^2\le t(w+dt^2/N)$ for $w=\sum d_u^2/N^2$. Since $d\ge(2-o(1))NL/t$,
$$
 \frac{\sum d_u^2}{(Nd)^2}
 = O\left(\frac{t}{d^2}+\sqrt{\frac{t^3}{Nd^3}}\right)
 = O\left(\frac{\sqrt{k}}{FN}\right).
$$
With $s=\lfloor Fk\rfloor$ the overlap term in (7) is $O_\eta(s^2\sqrt{k}/(FN))=o(s^3/N)$. At any fixed $2/3<\rho\le1$, (1) now yields
$$
 \Pr(I\cap J=\varnothing,\ 0<e(I,J)<\rho s^2)
 \ \ge\ (\gamma^3-o(1))s^3/N. \tag{8}
$$
Thus the forced conflict cannot consist just of repeated observations of the same vertices. Equation (8) also holds for every sublist retaining a fixed positive fraction of the occurrences. The lower bound is small. The degree cap alone gives a much larger upper bound, and (8) does not contradict (6).

## Checks and remaining cases

The diagnostic ran . Jobs `book_joint_1215` and `book_joint_occ_1215` exited zero. The final run tested 258 inputs with 858 sets, including 9,540 above-threshold oriented contacts, 7,296 units of small-intersection weight and 89,580 discarded triples. It tested 126 irregular-edge independent families with 288 quotient edges, then 60 samples containing 1,716 clique occurrences. The latter checks use the actual independence number of the conflict graph in the finite comparison. The asymptotic arguments and record implications remain mathematical drafts, outside Lean.

The first obstacle is still a positive aggregate restriction passing the $P$ test at record orders. Even given that restriction, one must rule out $Q$-cliques changing along ambient edges with the weighted intersections in (6). The record bound (8) concerns two independently sampled occurrences. The witnesses in (6) involve adjacent sampling vertices and a common member. An upper bound on these correlated observations at the scale of the sufficient test would be needed to finish this route.

# Edges captured by groups at a factorial ceiling

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. This strengthens [the small-target obstruction](anchor-groups.md#an-obstruction-without-labels) and works in the parent at any fixed clique size. It depends on the draft [uniform contact theorem](uniform-links.md#statements). No Lean verification is claimed.

## A statement for arbitrary groups

Let $m\ge1$ be fixed, $L=\log t$, $P=mL/t$, and $G$ be $K_{m+2}$-free, with $\alpha(G)<t$ and $n\sim t^{m+1}/(m!L^m)$. Write $D=Pn$. By the preceding Ramsey ceiling, $\Delta(G)\le(1+o(1))D$. For disjoint vertex classes $C_i$ that need not cover the graph, choose arbitrary targets $T_i\subseteq V(G)$. All choices may depend on the entire graph.

Take $0<r\le1/2$ with $rn\ge t^{1+\delta}$ for some fixed $\delta>0$. Suppose
$$
 \max_i |C_i|=O(rn),\qquad
 \sum_i e(C_i)=O(rnD),\qquad \sum_i |T_i|=O(n/r).
$$
Then for ordered edge counts
$$
 \boxed{\qquad \sum_i e^\to(C_i,T_i)=o(nD).\qquad} \tag{1}
$$
The target sets may overlap. In particular every vertex may choose its own $O(1/r)$ classes containing the most neighbors. These choices together capture a vanishing proportion of all directed edges. There is no assumption on common labels, forbidden pairs of classes or the reason for choosing the targets.

For example at five, put $r=t^{3/2}/n$. For any partition into **independent** classes, the size and internal-edge conditions hold automatically. On average, the most populated $O(n/t^{3/2})$ classes of each neighborhood together contain $o(D)$ vertices of that neighborhood. One can replace $3/2$ by any fixed $1+\delta<m+1$. This conclusion also holds in the presence of within-class edges up to the stated total cost.

## Contact estimates on smaller subsets

Uniformly over every $A$ with $|A|\ge t^{1+\epsilon}$ and $e(A)\le K P|A|^2$ for fixed $\epsilon,K>0$,
$$
 \sum_v |d_A(v)-P|A||=o(D|A|). \tag{2}
$$
To prove this, fix any $B\subseteq V(G)$. For every fixed $\gamma>0$ only $o(|A|)$ points of $A$ can have $d_B(u)\ge P|B|+\gamma D$. Otherwise their induced graph has order $\Omega(|A|)$ and average degree at most $d_*=O(P|A|)$, taking $d_*$ to be a sufficiently large constant times $P|A|$. It contains an independent set $I$ of size $\Omega(t)$. Indeed $\log d_*\ge(\epsilon-o(1))L$, so this follows from [Shearer](https://doi.org/10.1016/0012-365X(83)90273-X) for $m=1$ or [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5) for larger $m$ by using the half of the vertices with degree at most $2d_*$. Then
$$
 \sum_v |d_I(v)-P|I||\ge
 |e^\to(I,B)-P|I||B||\ge\gamma D |I|=\Omega(nL),
$$
contrary to [independent-set contact concentration](uniform-links.md#statements). The same argument handles negative deviations. Since $\Delta=O(D)$, summing over $A$ and sending $\gamma$ to zero gives discrepancy $o(D|A|)$ against every $B$. Choose $B$ to be the positive or negative deviation set of $d_A$ to obtain (2).

## The uncovered event

Write $C=\bigcup_i C_i$ and independently include each whole class in $A$ with probability $r$. We have
$$
 \mathbb E |A|^2\le r^2n^2+r\sum_i |C_i|^2=O((rn)^2),
 \qquad \mathbb E e(A)\le r\sum_i e(C_i)+r^2e(G)=O(P(rn)^2).
$$
Consequently
$$
 \mathbb E\sum_v |d_A(v)-P|A||=o(rnD).
$$
Indeed when $|A|<a rn$ the trivial bound $O(D|A|)$ costs $O(a rnD)$. The event $e(A)>K P(rn)^2$ costs $O(rnD/\sqrt K)$ by Markov and Cauchy. On the remaining outcomes use (2) with $\epsilon=\delta/2$ and density constant $K/a^2$. Take limits first for fixed $a,K$ and then $a\downarrow0,K\uparrow\infty$. Centering at the expectation instead costs at most twice this bound by Jensen, giving
$$
 \mathbb E\sum_v |r d_C(v)-d_A(v)|=o(rnD). \tag{3}
$$

For each $v$ put $M_v=\{i:v\in T_i\}$ and $b_v=\sum_{i\in M_v} d_{C_i}(v)$. Let $E_v$ denote the event that no class in $M_v$ is sampled. Independence of the coins gives the exact identity
$$
 \mathbb E[{\bf1}_{E_v}(r d_C(v)-d_A(v))]
    = r(1-r)^{|M_v|} b_v . \tag{4}
$$
Combining (3) and (4), $\sum_v(1-r)^{|M_v|}b_v=o(nD)$. When $|M_v|\le K/r$ the multiplier is at least $e^{-2K}$. There are $O(n/K)$ remaining vertices by the total target budget and each has $b_v\le\Delta$. Send $K$ to infinity to prove (1).

A finite form is also useful. For any graph, any partition of a subset, any $0<r<1$ and integer $j\ge1$, the captured count is at most
$$
 \frac{\mathbb E\sum_v|r d_C(v)-d_A(v)|}{r(1-r)^j}
 +\frac{\Delta}{j}\sum_i|T_i|.
$$
This follows directly from (4) with no asymptotic inputs.

## How much of a neighborhood can a few colors explain?

For a proper coloring, write $d_i(v)$ for the number of neighbors of $v$ in color $i$. Then for every fixed $0<\epsilon<m$,
$$
 \sum_v\max_{|M|\le n/t^{1+\epsilon}}\sum_{i\in M}d_i(v)=o(nD).
$$
Indeed take the colors as classes, $r=t^{1+\epsilon}/n$ and the maximizing sets as target memberships. Their sizes are unrestricted in aggregate beyond the target budget. This test applies to every coloring, even one chosen adversarially. It says substantially more than counting the number of vertices in each color, which on its own permits $d_i(v)$ as large as $t$.

For example define $H_v=-\sum_i(d_i(v)/d(v))\log(d_i(v)/d(v))$, with zero terms and isolated vertices contributing zero. Almost every vertex has $d(v)\sim D$ by degree saturation. For fixed $\epsilon$ almost all such vertices have negligible mass in their largest $\lfloor n/t^{1+\epsilon}\rfloor$ colors. Outside those colors each probability is at most $1/\lfloor n/t^{1+\epsilon}\rfloor$. Thus, in probability,
$$
 H_v\ge (m-o(1))\log t.
$$
In a coloring with $t^{m+o(1)}$ colors this reaches the leading entropy upper bound. A fixed fraction of vertices with entropy below $(m-\epsilon)\log t$ for a fixed $\epsilon>0$ excludes the factorial ceiling in that family.

## Repeated independent pieces with errors

Let $m\ge2$. Let $C_i$ be groups of vertices of size comparable to $t/L$ with total size $\Omega(n)$. Put $p=\sqrt{L/t}$. Give each group a fixed independent set $I_i$ of size at least $ct$ for fixed $c>0$. Suppose
$$
 \sum_i\sum_{y\in C_i}|I_i\setminus N(y)|=o(nt).
$$
For approximate containment assume in addition that
$$
 \sum_i\sum_{y\in C_i}\sum_{u\in I_i\setminus N(y)}
      |N(u)\cap N(y)|=o(nDL). \tag{5}
$$
This holds for instance when every missing pair has codegree $O(DL/t)$. Both hypotheses are automatic under exact containment. All choices may depend on the graph. For fixed $\eta>0$ set
$$
 T_i=\{z: |I_i\cap N(z)|\le(1+\eta)(m-1)L|I_i|/t\}.
$$
Then
$$
 \boxed{\quad
 \sum_i e(C_i)=O(n/p)
 \quad\Longrightarrow\quad
 \sum_i |T_i|=\omega(p n^2 L/t).
 \quad} \tag{6}
$$
In particular, for each fixed $K$, groups satisfying both $2e(C_i)\le K|C_i|/p$ and $|T_i|\le Kpn$ together occupy only $o(n)$ vertices. Here $\omega$ means that the ratio goes to infinity.

To see this, take $r=t/(Lpn)$, giving $rn=t^{3/2}/L^{3/2}$ and $rD=m/p$. If the target sum were bounded by a fixed multiple of $n/r$ on a subsequence, (1) would give negligible capture. But for almost all grouped vertices $y$, the link of $y$ is at the preceding ceiling. The independent set $I_i\cap N(y)$ in it has size $|I_i|-o(t)$. By the contact theorem there, on all but $o(D)$ incident edges the contact count with this smaller set is $(m-1)L|I_i|/t+o(L)$ in the sense of vanishing relative error. Exceptional vertices or links lose $o(nD)$ edges. The left side of (5) counts the additional contacts with the missing vertices along all the ordered edges out of the classes. Markov bounds the number of ordered edges receiving at least $\eta(m-1)cL/2$ additional contacts by $o(nD)$. Thus the targets capture almost all edges out of the groups, a contradiction. The unweighted missing size alone does not justify that last step.

For exact containment, (6) applies at four directly in the parent and eliminates the assumption on the degrees of vertices in the original root's link in [the second-link argument](anchor-groups.md#an-obstruction-without-labels). It also applies directly at five and every higher fixed row.

## Diagnostic

The finite check takes the two most populated groups at each vertex as its targets and computes the expectation over all coin outcomes on each small test at rate $1/3$. Broker job `anchor_uncovered_1215` exited 0 with 3,074 instances of (4) on 29 controls. This tests the uncovered-event identity. The asymptotic proof depends on the contact and independence estimates cited above.

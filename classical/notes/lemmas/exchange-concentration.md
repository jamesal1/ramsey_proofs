# Exchange concentration at growing width

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Let $G$ be a four-clique-free graph on $n$ points with independence number $a$. For a maximum independent set $I$, a move replaces $T\subseteq I$ by $Y\subseteq V(G)\setminus I$, where $|T|=|Y|>0$ and the result is independent. Its width is $|T|$. Write $U_k(I)$ for the union of all $T\cup Y$ at width at most $k$. The covering cost $C_k(I)$ is the minimum of $|S|/a+|W|/n$ where $S\subseteq I$ and $W\subseteq V(G)\setminus I$ and every such move has $T\cap S\ne\varnothing$ or $Y\cap W\ne\varnothing$.

**F1 and F2.** At order $n=M(a)=R(4,a+1)-1$, for **every** maximum independent set $I$,
$$
 \frac{|U_k(I)|}{n}\le \frac{a}{n}+O\!\left(\frac{(\log a)^4}{a^{1/k}}\right),\qquad
 C_k(I)\le O\!\left(\frac{(\log a)^4}{a^{1/k}}\right)
$$
uniformly for $1\le k\le a$. Both tend to zero for $k\le c\log a/\log\log a$ with any fixed $0<c<1/4$, hence also for $k=\lfloor (\log a)^\gamma\rfloor$ for any fixed $0<\gamma<1$. The same conclusion holds at any constant fraction of maximum order. The only asymptotic Ramsey input used here is the [Mattheus–Verstraëte lower bound](https://annals.math.princeton.edu/2024/199-2/p08) $M(a)=\Omega(a^3/\log^4 a)$.

For the weaker covering conclusion alone, a separate packing proof below gives $C_k(I)=O_\eta(\sqrt{k/\log a})$ for a suitably chosen $I$ whenever $n\ge a^{2+\eta}$ with fixed $\eta>0$. Thus every $k=o(\log a)$ works there.

## Sampling the contacts and counting edges

The following finite bound does not assume maximum order. Set $L_x=N(x)\cap I$ and $B=\{x\notin I: |L_x|\le k\}$. Write $m=|B|$, let $\Delta$ be the maximum degree and let $\lambda$ bound the size of the common neighborhood of any **adjacent** pair. For every $0<p\le1$,
$$
 m\le ap\left(\Delta+(1+k\lambda)p^{-k}\right). \tag{1}
$$

**Proof.** Sample $P\subseteq I$ by retaining each point independently with probability $p$. Make a random subset $X\subseteq B$ by retaining $x$ when $L_x\subseteq P$ and a private independent coin of success probability $p^{k-|L_x|}$ succeeds. These coins are independent of $P$ and one another. Every vertex in $B$ survives with the same probability $q=p^k$.

Any independent subset of $X$ can be combined with $I\setminus P$, so $\alpha(G[X])\le |P|$. In any graph of order $v$ and size $e$, the vertices preceding all their neighbors in a random ordering give an independent set of expected size $\sum_x1/(1+d(x))\ge v^2/(v+2e)$ when $v>0$. Consequently
$$
 |X|^2\le |P|(|X|+2e(G[X])).
$$
The inequality holds also for $X=\varnothing$. Take square roots, then expectations and Cauchy–Schwarz:
$$
 (mq)^2\le ap\left(mq+2\mathbb E e(G[X])\right).
$$
This does not assume independence between $|P|$ and $|X|$.

An edge $xy$ with $L_x\cap L_y=\varnothing$ survives with probability $q^2$. Every other edge survives with probability at most $q$. At each $x$, the latter neighbors are covered by $N(x)\cap N(i)$ for $i\in L_x$. Since $xi$ is an edge, this costs at most $k\lambda$ neighbors. Hence
$$
 2\mathbb E e(G[X])\le m\Delta q^2+mk\lambda q.
$$
Substitute and divide by $mq^2$ when $m>0$ to obtain (1).

**Four-clique-free specialization.** Common neighbors of an edge form an independent set, so $\lambda\le a$. Any neighborhood has maximum degree at most $a$, and greedy independent selection there gives $\Delta\le a(a+1)$. Set $p=(k/a)^{1/k}$ in (1). Then
$$
 m\le a(k/a)^{1/k}\big[a(a+1)+a^2+a/k\big]
 \le 8 a^{3-1/k},
$$
using $k^{1/k}\le2$. Every inserted point has all its contacts among the removed positions, so $U_k(I)\subseteq I\cup B$. Also $(\varnothing,B)$ covers all moves. Dividing by the order lower bound proves both results. In particular at fixed width three the number of possible exterior points is $O(a^{8/3})$.

This argument handles arbitrarily repeated use of one removed point. Counting only sampled vertices overlooks the extra factor of $q$ on edges with disjoint labels. Counting edges with overlapping labels uses only adjacent codegrees.

**General finite version.** For fixed $s\ge4$, in a $K_s$-free graph, neighborhoods are $K_{s-1}$-free and common neighborhoods of edges are $K_{s-2}$-free. The elementary Ramsey recurrence gives $\Delta=O_s(a^{s-2})$ and $\lambda=O_s(a^{s-3})$. The same $p$ gives $m=O_s(a^{s-1-1/k})$. No estimate for the order of extremal graphs in those other rows is needed for this finite statement.

## Longer widths for the covering cost

The rest of the proof is independent of (1). Write $K$ for the largest width being considered.

### Density estimate

If $H$ is an induced subgraph on $m\ge a^{2+\delta}$ points with $\delta>0$ fixed, then
$$
 e(H)\ge c_\delta m^2(\log a)/a.
$$
Write $d=2e(H)/m$. The random ordering bound gives $a\ge m/(d+1)$. Each edge lies in at most $a$ triangles because its common neighborhood is independent. Sample vertices independently with probability $p=1/(2\sqrt{ad})$, and write $D=pd$. We have $D\ge c a^{\delta/2}$ for large $a$. The expected number of sampled triangles is at most $p^3 mda/6=pm/24$, and the expected number of sampled edges is $pmD/2$. The expected number of sampled vertices of degree greater than $4D$ is at most $pm/4$. Deleting those vertices and one point per remaining triangle leaves, for some outcome, a triangle-free graph with at least $pm/2$ vertices and maximum degree at most $4D$.

For completeness, on a triangle-free graph with $h$ vertices and degree bound $B$ tending to infinity, take a uniform independent set $J$ and an independent uniform choice of vertex $v$. Condition on $v$ and on $J$ outside its closed neighborhood. If $u$ neighbors remain available, the inclusion probability is $1/(1+2^u)$ and the expected number of chosen neighbors is at least $u/4$. Either $u\le(\log_2 B)/2$ with probability at least half, or the expected number of chosen neighbors is at least $(\log_2 B)/16$. In the first case $\mathbb E|J|/h\ge1/(2+2\sqrt B)$, and in the second use $\mathbb E|J\cap N(v)|\le B\mathbb E|J|/h$. Both give $\alpha\ge c h\log(B)/B$. Applied above this gives $a\ge c' m\log(D)/d$, proving the density estimate.

### Packing with full incidence counts

Write $d_A(x)=|N(x)\cap A|$. Choose $I$ maximizing $\sum_x f(d_I(x))$ over maximum independent sets, where $f(t)=\min(t,2K)$. Set
$$
 w_i=\sum_{x\sim i}\frac{f(d_I(x))}{d_I(x)}\quad (i\in I).
$$
Then $\sum_i w_i\le2Kn$. Adding $Y$ first and removing $T$ second costs at most $\sum_{i\in T}w_i$ at the removal stage. Indeed, if $d=d_I(x)>0$, $s=d_Y(x)$ and $r=d_T(x)$, concavity and $f(0)=0$ give
$$
 f(d+s)-f(d+s-r)\le f(d)-f(d-r)\le (r/d)f(d).
$$
When $d=0$ there is no loss. The gain at addition is at most the removal cost by maximality. On any exterior set $A$ of points with $d_I(x)\le K$, addition gains the full $d_Y(x)$ at each $x\in A$ for a move of width at most $K$. Hence
$$
 \sum_{y\in Y}d_A(y)\le\sum_{i\in T}w_i.
$$

Use the short-move packing with budget $D_0=\lceil n/a\rceil$. Greedily choose moves with pairwise disjoint inserted sets and at most $D_0$ removals per point. Let $W$ be the union inserted and $S$ the points removed $D_0$ times. Stop at maximality. The pair covers all moves and $D_0|S|\le |W|$. Taking $A=W$ and summing,
$$
 2e(G[W])\le D_0\sum_i w_i\le 2K D_0n.
$$
If $|W|\ge a^{2+\eta/2}$, density gives $|W|/n=O_\eta(\sqrt{K/\log a})$. Otherwise the ratio is below $a^{-\eta/2}$. This proves the covering claim since $|S|/a\le |W|/n$. The choice of $I$ in this last proof can depend on $K$.

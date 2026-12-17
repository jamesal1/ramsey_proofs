# Book avoidance and two sampled neighborhoods

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026. Write $B_t$ for $t$ triangles sharing one edge and $L=\log t$. The graph is simple. The target is the order conjectured in [Sudakov's final remarks](https://people.math.ethz.ch/~sudakovb/erdos-rogers.pdf#page=12). The finite exclusion in Discard.Book is verified in Lean. The asymptotic deduction, lower estimate and further restrictions here are mathematical arguments outside Lean.

## Bounds

The following display uses the elementary random graph lower bound. The later binary-label argument raises its coefficient to $1/9$ in a mathematical draft.

$$
 \left(\frac1{16}-o(1)\right)\frac{t^3}{L^2}
 \ \le R(B_t,K_t)\le\
 \left(\frac1{\sqrt8}+o(1)\right)\frac{t^3}{L^{3/2}}.
$$

The upper bound retains the exponent in [Sudakov, Theorem 2.5](https://people.math.ethz.ch/~sudakovb/erdos-rogers.pdf#page=6). The coefficient here comes from retaining both moments in his random common-neighborhood argument and using the two-hit estimate on the whole graph. No priority claim is intended.

For the lower estimate take $N=\lfloor c t^3/L^2\rfloor$, $c<1/16$ positive. Choose $a>4$ with $ca^2<1$ and sample $G(N,aL/t)$. The common-neighbor count of each pair is binomial with mean at most $ca^2 t$. A Chernoff bound and a union bound show that all are less than $t$ with probability tending to one. The expected number of independent $t$-sets is at most
$$
 (eN/t)^t\exp(-aL(t-1)/2)=\exp((2-a/2+o(1))tL)=o(1).
$$

### The finite comparison

Let $G$ have order $N$, average degree $d$, independence number at most $t$ and at most $b$ common neighbors on any edge. For two independent uniform roots $x,y$, including repetitions, let $H_{xy}=G[N(x)\cap N(y)]$, with order $h$ and twice-edge count $M$. Write $s_e$ for the common-neighbor count on edge $e$. Then
$$
 \mu=\mathbb E h=\frac{\sum_v d_v^2}{N^2}\ge\frac{d^2}N,
 \qquad
 \mathbb E M=\frac{2\sum_e s_e^2}{N^2}\le\frac{db^2}N .
$$
We have $\mu^2\le\mathbb E h^2\le t(\mu+\mathbb E M)$ by the random-order bound. If $d^2/N\ge t$, use monotonicity of $u^2-tu$ on $[t,\infty)$. If $d^2/N<t$ the same conclusion is immediate. In either case
$$
 d^3\le Nt(d+b^2). \tag{1}
$$
In particular $Nt(U+b^2)\le U^3$ forces $d\le U$. Lean uses the two tangent inequalities for these steps. The key one is $(2c-1)h\le M+c^2\alpha(H_{xy})$, proved by minimum-degree deletion for arbitrary real $c$. To see it, a closed neighborhood of a minimum-degree vertex of degree $q$ removes $q+1$ vertices and at least $q(q+1)$ units of twice-edge count. The cost is covered since $(q+1-c)^2\ge0$. In the application $c=1+b^2/U$.

Take $b=t$. If $t^2\le U\log U$, $3\log t\le2\log U$, $12\log\log U\le\log t$ and $\log\log U\ge5000$ with $\log U\ge1$, the [two-hit estimate](two-hit.md#independence-estimate) rules out simultaneous avoidance whenever
$$
 Nt(U+t^2)\le U^3,\qquad tU<N(\log U-5\log\log U-1010). \tag{2}
$$
The first test supplies the degree ceiling. The second makes the guaranteed independent set too large. This is the graph statement in the Lean module.

For any $C>1/\sqrt8$ choose $C^{1/3}<a<2C$. Set $U=at^2/\sqrt L$ and $N=\lceil Ct^3/L^{3/2}\rceil$. The side conditions hold eventually. The first test in (2) follows from $C<a^3$, the second from $a<2C$ because $\log U\sim2L$. This proves the upper estimate.

## Counting only nonadjacent roots

Write $S_e$ for the common neighborhood of the ends of $e$. For $d>0$ set
$$
 \beta=\frac{2\sum_e s_e^2}{Nd t^2},\qquad
 \kappa=\frac{2\sum_e 2e(G[S_e])}{Nd t^2}
       =\frac{24\,\#K_4(G)}{Nd t^2}.
$$
Thus $0\le\kappa\le\beta\le1$. Put $h,M$ equal to zero for adjacent or identical roots without renormalizing. Then
$$
 N^2\mathbb E h=\sum_v d_v(d_v-1)-2\sum_e s_e,
 \qquad
 N^2\mathbb E M=2\sum_e(s_e^2-s_e-2e(G[S_e])).
$$
Consider an avoiding sequence with $N\sim Ct^3/L^{3/2}$, $C>0$. First $d\ge(2-o(1))NL/t$ by applying the independence estimate at $U=(2-\epsilon)NL/t$ for each fixed small $\epsilon>0$ if $d\le U$. Also $d=O(t^2/\sqrt L)$ by (1). Thus $\mathbb E h\ge d^2/N-o(t)$ and $d^2/N\gg t$ with ratio tending to infinity. Using the independence inequality again gives
$$
 8C^2\le \frac{d^3}{Nt^3}+o(1)
       \le \beta-\kappa+o(1). \tag{3}
$$
In particular, at $C=1/\sqrt8$ almost every edge has $(1-o(1))t$ pages and $\kappa=o(1)$. Any fixed deficit of $\beta-\kappa$ from one improves the upper coefficient for that family.

## A second restriction from individual links

In the uniform graph $G[N(v)]$ with root $v$ chosen uniformly from the whole graph, the mean order is $d$, maximum degree is at most $t$ and the expected ordered triangle count is $\kappa d t^2$. Put $B=\min(L,\log(1/\kappa))$, using $B=L$ at zero. We get
$$
 d\,(B-O(\log(2+B)))\le t^2. \tag{4}
$$

For completeness, initialize the [continuous deletion process](two-hit.md#target-and-clock) with this random graph, using the same pooled expectations and replacing initial order by $d$. The identity (4) in that note holds for an arbitrary initial law by averaging the move rates. Take $F=(1+1/B)t$, $X=B-3\log B$, $W=\tfrac12\log(4B)$ for $B$ sufficiently large. Initially $J\ge1/(B+1)$ and $g(0)\le\kappa$. The second triangle inequality in (6) there gives $g(x)\le e\kappa e^x$. The degree cost up to the stop is $O(e^X/t)=O(B^{-3})$. The triangle cost is bounded by
$$
 e^{1+W}\kappa e^X\int_0^\infty (1+4(2+u)^4)e^{-u}\,du=O(B^{-5/2}).
$$
Thus $J$ cannot drop to $1/(4B)$ and selections earn $dX/F$ on average. Each outcome has independence at most $t$, proving (4). A larger absolute error constant includes bounded $B$.

If $\kappa\le t^{-\delta}$ with fixed $0<\delta\le1$, (4) gives $d\le(1/\delta+o(1))t^2/L$. The whole-graph independence estimate at $U=(1/\delta+\epsilon)t^2/L$ now gives
$$
 N\le (1/(2\delta)+o(1))t^3/L^2 .
$$
Thus this family satisfies the conjectured order upper bound. More generally if $N/(t^3/L^2)\to\infty$, the same whole-graph bound forces $d/(t^2/L)\to\infty$, hence $\kappa=t^{-o(1)}$ by (4). At the upper coefficient (3) and (4) allow
$$
 \exp(-(\sqrt2+o(1))\sqrt L)\le\kappa=o(1).
$$
These tests leave a genuine interval of possible parameter values. For example $\kappa=1/L$ and $\beta=1-o(1)$ pass the limiting tests. This does not assert existence of graphs with those parameters.

## When the two-root estimate is tight

Here we use all root pairs again. For a graph $H$ write $d_v$ for degrees inside it. Random greedy in uniform vertex order gives
$$
 \alpha(H)\ge\sum_{v\in H}\frac1{1+d_v}
 +\sum_{(v,u,w)}\frac1{q(q-1)(q-2)}, \tag{5}
$$
where the sum is over ordered induced three-vertex paths $v,u,w$, and $q=|N_H[v]\cup N_H[u]\cup N_H[w]|$ in each term. The first sum counts vertices preceding every neighbor. An additional way to accept $v$ is for $w,u,v$ to be the first three vertices of that union in this order. Then $w$ is accepted and $u$ is rejected. For fixed $v$ these events are disjoint because $u$ is its unique earlier neighbor, and $w$ the unique earlier neighbor of $u$.

Suppose $C=1/\sqrt8$. All inequalities leading to (1) are tight to leading order. More explicitly $d\sim t^2/\sqrt{2L}$, $\mu\sim t\sqrt{2L}$ and $\mathbb E M\sim 2tL$. Set $D=\mathbb E M/\mu\sim\sqrt{2L}$. Give each triple $(x,y,v)$ with $v\in H_{xy}$ equal mass. Then $\mathbb E_*d_v=D$, and (5) implies
$$
 \frac1{1+D}\le\mathbb E_*\frac1{1+d_v}\le t/\mu\sim\frac1{1+D}.
$$
The difference between the middle and left quantities is exactly
$\mathbb E_*[(d_v-D)^2/(1+d_v)]/(1+D)^2$. By Cauchy $\mathbb E_*|d_v-D|=o(D)$. Also the expectation over root pairs of the second sum in (5) is $o(t)$.

It follows that almost every such triple has $d_v=(1+o(1))D$ and the neighbors of $v$ induce edge density $1-o(1)$. Indeed order-degree outliers $d_w>2D$ carry $o(\mu D)$ oriented edges on average. Paths centered at a vertex of degree at most $2D$ and having an outlying endpoint therefore number $o(\mu D^2)$ in expectation. Every other induced path with center of degree at most $2D$ contributes at least $(6D+3)^{-3}$ to (5), so these too number $o(tD^3)=o(\mu D^2)$. Apply Markov at a typical center.

This also constrains a typical page graph $G[S_e]$. Give equal mass to quadruples $(x,y,v,u)$ where $vu$ is an oriented edge of $H_{xy}$. This biases the preceding triple law by $d_v/D$, an $o(1)$ change in total variation. For most quadruples the two endpoints have $(1+o(1))D$ common neighbors in $H_{xy}$ by the neighbor density conclusion at $v$. Equivalently the roots $x,y$ have that many common neighbors inside $G[S_{vu}]$. The edge distribution is proportional to $s_e^2$, asymptotically uniform by $\beta\to1$. Thus for almost every original edge, two random pages have $(1+o(1))\sqrt{2L}$ common neighbors within its pages, even though the mean page density tends to zero. This last statement is in probability, without a claim about the second moment of exceptional pairs.

## Repeatedly deleting edges with few clique extensions

This test works throughout the possible gap. It uses [Davies et al., Theorem 1.5](https://arxiv.org/pdf/2611.04297#page=4), which implies that a $K_s$-free graph of order $a$ and maximum degree at most $D\ge2$ has independence number at least $c a\log D/(sD)$ for an absolute $c>0$ and $s\ge4$. Indeed sum the marginal guarantees over the vertices, using that $\log(x+2)/(x+1)$ decreases for $x\ge0$. For $s=3$ the same conclusion follows from Shearer.

Take $4\le r\le L$ and $0<\delta\le1$ with $\delta L\ge 10\log L$. Repeatedly delete any edge lying in fewer than $t^{r-2-\delta}$ copies of $K_r$ in the current graph. In **every** deletion order the number $m$ of deletions satisfies
$$
 \boxed{\quad m=O\left(\frac{Nr^2 t^2}{\delta L}\right).\quad} \tag{6}
$$
Here the constant is absolute. We do not assume the final graph still satisfies the independence cap.

For each $x$ let $A_x$ be the set of its neighbors lost by deletion. In the **original** graph, any $(r-1)$-clique in $A_x$ extends with $x$ to a destroyed $r$-clique. Charge that clique at its first deleted edge, even if this edge misses $x$. It receives at most $r$ charges for the different roots. Thus
$$
 \sum_x |A_x|=2m,\qquad
 \sum_x \#K_{r-1}(G[A_x])\le r m t^{r-2-\delta}.
$$
If $m>0$, the roots with $|A_x|\ge m/N$ account for at least $m$ incidences. Choose one with $a=|A_x|\ge m/N$ and at most $r a t^{r-2-\delta}$ cliques. The original graph on $A_x$ has maximum degree at most $t$ by the book cap.

Retain vertices independently with probability $p=q/t$ where $q=t^{\delta/(2(r-2))}$. There are $pa$ vertices in expectation. The expected number of surviving cliques is at most $pa\,r t^{-\delta/2}\le pa/4$ for large $t$. The expected number of retained vertices of retained degree greater than $4q$ is at most $pa/4$ by Markov conditional on their retention. Deleting these vertices and one vertex per remaining clique leaves, in some outcome, an induced $K_{r-1}$-free graph on at least $pa/2$ vertices of maximum degree at most $4q$. Its independence number is less than $t$. The quoted independence bound gives
$$
 t\ge c'\frac{pa\log(4q)}{rq}
 \ge c''\frac{a\delta L}{r^2 t}.
$$
This proves (6).

In particular if the deletion empties the graph for fixed $r,\delta$, then $d=O_{r,\delta}(t^2/L)$ and the whole-graph independence estimate gives the conjectured order upper bound. For a potential counterexample sequence put $f=NL^2/t^3\to\infty$. By the bounds above, $f=O(\sqrt L)$ and $d\ge(2-o(1))ft^2/L$. Take $r=\lfloor f^{1/4}\rfloor$ and $\delta=f^{-1/4}$ eventually. At most an $O(f^{-1/4})$ fraction of edges is removed. Every remaining edge belongs to at least $t^{r-2-\delta}$ surviving $r$-cliques. For every $3\le j\le r$ it also belongs to at least $t^{j-2-\delta}$ surviving $j$-cliques, since a given $j$-clique through that edge extends in at most $t^{r-j}$ ways by the original page cap. This forces simultaneous extension counts at a growing number of sizes. It leaves the possibility that those cliques are concentrated on small parts of the page graphs.

## A single page graph passing the tests

At the possible upper coefficient let $r,\delta$ have the preceding values, so $r=\Theta(L^{1/8})$ and $\delta=\Theta(L^{-1/8})$. On $t-1$ pages take a clique of $\lfloor\sqrt{2L}\rfloor$ universal vertices. Partition the rest as evenly as possible into $\lceil e^{\sqrt L}\rceil$ cliques with no edges between them. The density is $(1+o(1))e^{-\sqrt L}$, inside the interval allowed by (3) and (4). Two random pages almost surely in the limit belong to different noncentral cliques. Their common neighborhood is the universal clique. Even one noncentral clique contributes at least $t^{r-2-\delta}$ subsets of size $r-2$ for large $t$, since the logarithm of the count is at least
$$
 (r-2)L-O(r(\sqrt L+\log r)),\qquad r(\sqrt L+\log r)=o(\delta L).
$$
This example tests only the conditions on a single page graph. In an actual graph the three degrees of the opposite page vertices in the three page graphs of a triangle must all equal its common-neighbor count. The compatibility of these graphs across edges is an additional constraint.

**Update.** The [cross-book count](book-tail.md#a-test-using-just-the-graph-on-the-pages) now bounds the number of edges with this example by $O(t^2/L)$ at each vertex. Hence it cannot account for a positive fraction of edges above the conjectured order.

## Checks

The Lean module builds separately with `lake build Discard.Book` and `lake env leanchecker -v Discard.Book` from the Lean project. Both passed on 15 December 2026 and the graph theorem lists only the standard three axioms. This checks the finite test (2). The identity diagnostic checks the root counts and the disjoint events in (5). job `book_clique_peel_1215` passed 8,416 ordered root pairs on 56 graphs, 8,760 permutations on the small controls and 504 clique-removal tests covering 9,605 deletions. The diagnostics do not verify the asymptotic deductions.

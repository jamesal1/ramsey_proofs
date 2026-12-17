# Induced paths on the pages of a book

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. See the proof flow. This is a necessary condition on arbitrary counterexamples. It gives an exponent improvement for a restricted class. It does not prove a new unrestricted Ramsey exponent.

## Result

Let $G$ have order $N$, independence number below $t$, and at most $t-1$ common neighbors on every edge. Put $L=\log t$, let $X\to\infty$ with $X\le L/12$, and set
$$
 b=t/(200X),\qquad g=\max(8N/b,\, 2\sqrt{Nt}).
$$
On an edge $wv$ let $J$ be the graph induced on the common neighbors. Write $p(J)$ for the number of ordered induced paths $y,u,z$ on three vertices in $J$. Equivalently this counts induced copies of $K_5$ minus one edge with $w,v$ fixed in the central triangle and an ordering of the two nonadjacent vertices.

**At most $N(3t^2/X+g)$ edges fail both alternatives below.**

* $p(J)>t^3 e^{-10X}$.
* Some neighborhood inside $J$ contains a set $C$ of size $m\ge b/2$ with at most $t^2 e^{-6X}$ ordered missing pairs. Every vertex has at least $3m/4$ neighbors in $C$. The nonedges $y,z$ in $C$ whose **ambient** common-neighbor count $h_{yz}$ exceeds $te^{3X}$ contain a matching of size at least $m/4$. Summing over these nonedges in both orders gives
$$
 \sum h_{yz} \ \ge\ m^2 g^2/(4N).
$$

In particular, if $X=o(L)$ and $NLX/t^3\to\infty$, almost every edge satisfies the dichotomy. Indeed $d\ge(2-o(1))NL/t$ for the mean degree $d$ by the [whole-graph estimate](book-pairs.md#counting-only-nonadjacent-roots). Then $(3t^2/X+g)/d=o(1)$. This includes the test $X=L^{3/4}$ above the $7/4$ scale.

For a path-only formulation, give each ordered induced path $y,u,z$ weight $1+h_{yz}/t$. In the second case every counted pair has at least $m/2$ common neighbors in $C$. Its total contribution, summed over the pairs, is at least $m^3g^2/(8Nt)\ge m^3/2$. Thus, except on the stated number of edges, the weighted path count is greater than $t^3e^{-10X}$ in either case. In particular it cannot vanish.

Even **without weights**, the matching forces $p(J)\ge m^2/4\ge b^2/16$. The first alternative implies the same inequality since $X\le L/12$. Equivalently the number of unordered pairs of endpoints and choices of middle vertex is at least $b^2/32$.

**Consequence at exponent 2.** If a fixed positive fraction of edges have page graphs which are disjoint unions of cliques, then $N=O(t^3/L^2)$. More generally this holds if a positive fraction have weighted path count at most $t^{3-\epsilon}$ for fixed $\epsilon>0$. To see this, suppose $NL^2/t^3\to\infty$ along a violating subsequence and take $X=cL$, with $c>0$ arbitrarily small and $10c<\epsilon$. The exceptional edge fraction is at most $1600c+o(1)$ by the same degree lower bound. Choose $c$ sufficiently small relative to the given fraction. This also handles graphs with no induced $K_5$ minus one edge. No assumption about the sizes of the component cliques is needed.

In fact it suffices that a fixed positive fraction have $p(J)=O(t^2/L^2)$, without weights. Choose $c$ still smaller so $b^2/16=t^2/(640000c^2 L^2)$ exceeds the given bound. Equivalently, if $NL^2/t^3\to\infty$, then $p(J)L^2/t^2$ tends to infinity in probability for a uniform edge. At the $7/4$ test scale, a fixed positive fraction with $p(J)=O(t^2/L^{3/2})$ likewise suffices, by taking $X=cL^{3/4}$.

## The local independence lemma

In a graph $F$ of order $n>0$ and maximum degree at most $t$, write $J_a=F[N_F(a)]$. Suppose for every $a$,
$$
 p(J_a)\le t^3e^{-10X},\qquad
 |\{v\in J_a:d_{J_a}(v)>b\}|\le t e^{-4X}.
 \tag{1}
$$
Then $\alpha(F)\ge nX/(3t)$. Compared with the [earlier test](book-tail.md#a-test-using-just-the-graph-on-the-pages), this argument dispenses with any bound on sparse induced subsets. The threshold for large degrees is of order $t/X$ instead of $t/X^2$. The path assumption controls the total over pairs.

### Changing the root of a hit

For an edge $ab$ of $F$ put $S=N(a)\cap N(b)$ and $T=S\cup\{a,b\}$. Define
$$
 E_{ab}=\sum_{x\notin T}|N(x)\cap S|\big(|N(x)\cap S|-1\big).
$$
Then
$$
 \sum_{ab\in E(F)} E_{ab}\le 2t\sum_a p(J_a). \tag{2}
$$
Indeed orient the edge so $x$ misses $a$, counting both choices if possible. For an ordered pair $y,z$ in $N(x)\cap S$ there are two cases.

* If $y,z$ are nonadjacent, $y,b,z$ is an induced path in $J_a$. The only unrecorded vertex is $x\in N(y)$.
* If $y,z$ are adjacent, $a,z,x$ is an induced path in $J_y$. The only unrecorded vertex is $b\in N(y)$.

Each charge has at most $t$ preimages of its type. This proves (2). The proof controls external hits even when there are large independent sets of pages and arbitrary codegrees on nonedges.

### Following just the edges

At time $0\le x\le X$ put $D=te^{-x}$ and $B=D/(100X)$. In the remaining graph select each vertex at rate $1/D$ and remove its closed neighborhood. Also discard each vertex individually at rate $(D-d_i)_+/D$ where $d_i$ is its current degree. The selection count lower bounds the size of an independent set.

Mark initially every edge of codegree above $b$ or with $E_{ab}>t^3e^{-5X}$. There are at most $nt e^{-4X}/2+2nt e^{-5X}$ such edges by (1) and (2). For each other original edge follow $s$, the number of remaining points of its original $S$, even after either endpoint disappears. Mark it permanently when $s\ge B$. No mark changes the deletion process.

Let $r=\lceil16X\rceil$. Track $(s/B)^r$ until marking and then freeze at one. Let $a_i$ count the points hit by move $i$ and let $\lambda_i/D$ be its rate. Then $R=\sum_i\lambda_i a_i\ge sD$. For $s>0$ the unscaled jump contribution satisfies
$$
 \sum_i\lambda_i[(s-a_i)^r-s^r]
 \le -rs^{r-1}R + rs^r(s+2)
       +\binom r2 s^{r-2}(R+E_{ab}). \tag{3}
$$
For selections centered in $T$, use just the nonpositive jump, compensating for their linear term by $rs^r(s+2)$ since at most $s+2$ centers remain. For other selections and singleton discards use the quadratic Taylor bound on $[0,s]$. The diagonal contribution to the sum of squared hits is bounded by $R$, including singleton hits. The off-diagonal contribution is at most the original $E_{ab}$.

For $B/2\le s\le B$, dividing by $Ds^r$ and adding $r$ for the changing denominator gives a relative drift at most
$$
 \frac{r(s+2)}{D}+\binom r2\left(\frac1s+\frac{E_{ab}}{Ds^2}\right)\le 1
$$
eventually. Here $1-(r-1)/(2s)>0$ allows use of $R\ge sD$, $rB/D\le0.17$, $D\ge t^{11/12}$ and $E_{ab}/(Ds^2)\le 40000 X^2e^{-2X}$. Below half the threshold the upward drift is bounded above by $r2^{-r}$ by ignoring all jumps. The expected stopped power is thus at most $e^X(1+rX)2^{-r}\le e^{-8X}$ at the end. The power is continuous at its barrier, and the finite process has only finitely many possible crossing times. Consequently the expected number of marked edges at any time is at most $3nt e^{-4X}$ for large $t$.

### Cost in the independence estimate

Write $m$ for current order, $M$ for twice the edge count, $C_3$ for the sum of codegrees over oriented edges. We have
$$
 \mathbb E C_3\le B\mathbb E M+6nt^2e^{-4X}.
$$
Use the [deletion identity](book-tail.md#paying-for-triangles) for $J=e^x\mathbb E(2m-M/D)$,
$$
 J'=e^x\mathbb E[-2m/D+2\sum_i(d_i-D)_+^2/D^2-C_3/D^2].
$$
Initially $J\ge n$. Since every vertex has removal rate at least one, $\mathbb E m\le ne^{-x}$. While $J\ge0$ we have $\mathbb E M\le 2D\mathbb E m$. The total negative cost before a first drop below $n/2$ is at most
$$
 n(2Xe^X/t+2/100+6Xe^{-X}).
$$
This is less than $n/3$ eventually. Thus $J\ge 2n/3$ throughout, and the selection rate in expectation is $\mathbb E m/D\ge J/(2t)\ge n/(3t)$. This proves the lemma.

## Applying the lemma without a clique-size hypothesis

Fix $w$. Let $A$ be its neighbors of ambient degree at least $g$ whose edge with $w$ fails both alternatives. Put $F=G[A]$. Its maximum degree is at most $t$ by the book cap. Each $J_a$ is an induced subgraph of the pages on $wa$, hence inherits the path bound in (1).

Suppose $J_a$ has more than $t e^{-4X}$ vertices of degree above $b$. Summing the number of ordered missing pairs in their neighborhoods counts at most $p(J_a)$. Some such vertex therefore has a neighborhood $U$ of size $s>b$ with at most $t^2 e^{-6X}$ ordered missing pairs. Delete vertices missing more than $s/10$ others in $U$. At most $10t^2 e^{-6X}/s=o(s)$ are deleted. The remaining $C$ has size $m\ge b/2$ and minimum degree at least $3m/4$ eventually.

In the ambient graph let $r_x=|N_G(x)\cap C|$. Its sum is at least $mg\ge4N$. Convexity and monotonicity above the mean threshold give
$$
 \sum_{y\ne z\in C} h_{yz}
 =\sum_x r_x(r_x-1)
 \ge \tfrac34 m^2 g^2/N.
$$
Adjacent pairs cost at most $tm^2\le m^2g^2/(4N)$. Missing pairs of ambient codegree at most $te^{3X}$ cost at most $t^3e^{-3X}=o(tm^2)$. What remains proves the second alternative on the original pages of $wa$, a contradiction.

For the matching, repeat the count on any $C'\subseteq C$ with $m'=|C'|\ge m/2$. Now $m'g\ge2N$, so the lower coefficient $3/4$ becomes $1/2$. The adjacent pairs still cost at most $1/4$ and the small missing pairs cost $o(1)$ in units of $(m')^2 g^2/N$. There must be a qualifying pair in $C'$. The uncovered vertices of a maximal matching of qualifying pairs consequently have size less than $m/2$.

Thus (1) holds and $|A|\le3t^2/X$ by the independence cap. Sum over $w$ and allow at most $Ng$ additional edges incident with low-degree vertices. This proves the claim.

## Checks and the remaining issue

The diagnostic checks (2) and (3). The first pass caught a missing diagonal term for single hits in (3). Two subsequent runs exposed inconsistent indexing of neighborhood and hit arrays on graphs with nonstandard node order. After correction, job `book_paths_1215d` passed on 44 graphs and 1,782 edges with 122,044 ordered external hits and 16,038 power tests. These are finite checks of the counting and drift inequalities. The asymptotic proof is a draft outside Lean.

For clarity, the weighted count has a second exact interpretation. For each nonedge $yz$ let $H_{yz}=G[N(y)\cap N(z)]$, of order $h_{yz}$. Then
$$
 \sum_{wv\in E(G)}\sum_{y,u,z\ {\rm path\ in}\ J_{wv}}(1+h_{yz}/t)
 =3\sum_{y,z\ {\rm ordered\ nonedge}}(1+h_{yz}/t)\,\#K_3(H_{yz}). \tag{4}
$$
The central triangle consists of $w,v,u$, with three choices of its base edge. The extended test verified (4) on the same 44 graphs, including 22 with a nonzero count, in job `book_paths_1215e`. Thus the obstruction concerns triangles in common neighborhoods, weighted by their orders. The two-root estimate bounds order and edge moments. It still allows a small number of dense common neighborhoods to account for (4). Neither the weighted bound nor the dichotomy forces a positive proportion of books to pass the sparse test.

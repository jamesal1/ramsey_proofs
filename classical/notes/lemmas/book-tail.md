# Large triple intersections in a book-free graph

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. See the proof flow. This extends the [two-hit deletion argument](two-hit.md). The result below is conditional as a Ramsey upper bound. The restriction on the structure of counterexamples is unconditional. Neither has been checked in Lean.

## The test on each edge

Let $G$ have $N$ vertices, $\alpha(G)<t$ and fewer than $t$ common neighbors on every edge. Put $L=\log t$ and choose any $X\to\infty$ with $X\le L/2$. Set
$$
 \delta=10^{-4}/X^2,\qquad b=\delta t/2,\qquad
 k=\lfloor \delta^2 t e^{-X}/100\rfloor .
$$
For an oriented edge $wv$, on its pages $S_{wv}=N(w)\cap N(v)$ make an auxiliary graph. Join distinct $y,z$ when
$$
 |N(w)\cap N(y)\cap N(z)|> b. \tag{1}
$$
The test includes nonadjacent pages. The count need not be confined to $N(v)$. Call this orientation **sparse** if the auxiliary graph is $k$-degenerate, meaning every nonempty induced subgraph has a vertex of degree at most $k$.

For **each** $w$, at most $3t^2/X$ of its incident edges are sparse in the orientation from $w$. More generally, take any $A\subseteq N(w)$. Test only $v\in A$, restrict the pages to $A$ and count only triple intersections inside $A$. If every test is sparse then $|A|\le 3t^2/X$.

If a fixed positive fraction $\eta$ of all orientations are sparse, then
$$
 \boxed{\quad N=O_\eta(t^3/(L X)).\quad} \tag{2}
$$
Indeed the average degree $d$ is at most $3t^2/(\eta X)$. If (2) failed along a sequence with diverging ratio, then $NL^2/t^3\to\infty$ and the [whole-graph independence estimate](book-pairs.md#counting-only-nonadjacent-roots) gives $d\ge(2-o(1))NL/t$, a contradiction. To apply that estimate use $U=(2-\epsilon)NL/t$ at any fixed small $\epsilon>0$, with $N$ also bounded above by the two-root bound.

* With $X=L^{3/4}$ this gives exponent $7/4$. At any order $\gg t^3/L^{7/4}$ with diverging ratio, almost every edge in **both** orientations must contain a set of pages of minimum auxiliary degree greater than $k=t^{1-o(1)}$ at threshold $b=t/(20000 L^{3/2})$.
* With $X=L/2$ it gives exponent 2 under the corresponding condition, now with $k$ of order $\sqrt t/L^4$ and $b$ of order $t/L^2$.

Each nonsparse orientation costs at least $(k+1)(k+2)$ ordered page pairs satisfying (1). Every one of those pairs has $w$ of degree above $b$ in $G[N(y)\cap N(z)]$. These are the high degrees that can be discarded in the two-root argument. The obstruction is quantitative. Even near the upper coefficient an $o(t^2)$ exceptional set per book can still contain this many pairs. Nor does knowing the graph on the pages alone determine (1).

## A stronger count at a lower threshold

Set $h=k b^2/(4t^2)$. For each $w$, with at most $3t^2/X$ exceptions among its neighbors $v$, there are at least $b^2/4$ ordered pairs of distinct pages $y,z\in S_{wv}$ with
$$
 |N(w)\cap N(y)\cap N(z)|\ge h. \tag{7}
$$
Thus (2) also holds if a positive fraction of orientations **fall short of this count**. At $X=L^{3/4}$ this forces $\Omega(t^2/L^3)$ exceptional pairs at a still very large threshold $h=\Theta(t e^{-L^{3/4}}/L^6)$. The count exceeds the previous guarantee by a factor exponential in $X$.

To see this, use $F=G[N(w)]$ and let $P$ be its graph of pairs of codegree above $b$. Peel vertices of degree at most $k$ from $P$ until none remain. The entire peeled set induces a $k$-degenerate subgraph in the original $P$, by the removal ordering. On restricting $F$ to this set the codegrees can only decrease, so (3) bounds the size of the peeled set by $3t^2/X$. Each remaining $v$ has at least $k$ partners $u$ in the remainder with more than $b$ neighbors in $S_{wv}$. Choose $k$ partners. Counting ordered pairs of their distinct contacts gives at least $kb^2/2$ incidences for large $t$. Pairs with fewer than $h$ partners cost at most $ht^2$, and each other pair has at most $k$ partners. This proves (7).

The count does not require the partners to be adjacent to $v$. In particular a bound on extensions of triangles alone would miss the nonadjacent case. The same argument gives a distributional test. For any $T\subset S_{wv}$ of size at most $b/2$, there are at least $b^2/16$ ordered pairs outside $T$ meeting (7) with threshold $h/4$, by counting the remaining contacts. Thus the loss cannot all be charged to a few exceptional pages.

One can also work at the existing exponent. If $N\ge c t^3/L^{3/2}$ for fixed $c>0$, take $X=K\sqrt L$ with $K$ fixed and large. Since $d\ge (2c-o(1))t^2/\sqrt L$, at most $(3/(2cK)+o(1))$ of the orientations can fail the count. The rest have $\Omega_K(t^2/L^2)$ exceptional pairs at threshold $\Theta_K(t e^{-K\sqrt L}/L^4)$. In particular the exceptional fraction at equality cannot decay arbitrarily quickly at this threshold.

## A test using just the graph on the pages

The following consequence **excludes the earlier [universal clique example](book-pairs.md#a-single-page-graph-passing-the-tests)** as a model on a positive fraction of edges throughout the gap. It does not require the other edges to follow that model.

Fix a common $q\ge0$ (it may depend on $t$). Call a page graph $J=G[S_{wv}]$ good if it has the following properties.

1. At most $k/2$ vertices of $J$ have degree above $b$.
2. Every induced subgraph of $J$ of maximum degree at most $q$ has order at most $b/2$. In particular $\alpha(J)(q+1)\le b/2$ suffices by greedy coloring.
3. For each $y\in J$, at most $kb/(4t)$ distinct nonneighbors of $y$ in $J$ have more than $q$ common neighbors with $y$ in $J$.

For every $w$ there are at most $3t^2/X$ good edges at $w$, so (2) holds if a positive fraction of the edges are good. To prove this, take $A$ to consist of the good neighbors of $w$ and $F=G[A]$. Fix $y\in A$. For adjacent $z$ of codegree above $b$ in $F$, the vertex $z$ has degree above $b$ on the pages of $wy$. There are at most $k/2$ such partners.

For a nonadjacent partner $z$ of codegree above $b$ let $U=N_F(y)\cap N_F(z)$. This lies on the pages of $wy$. At most $b/2$ vertices of $U$ have degree at most $q$ in $G[U]$, by property 2. For any other $u\in U$, the nonadjacent pair $y,z$ on the pages of $wu$ has more than $q$ common neighbors there, since all the neighbors of $u$ in $U$ are such common neighbors.

With that common threshold each nonadjacent partner costs more than $b/2$ incidences at $u$. There are at most $t$ choices of $u$ and at most $kb/(4t)$ such partners per $u$. Hence there are at most $k/2$ nonadjacent partners. The graph of large codegrees in $F$ has maximum degree at most $k$, so (3) applies.

For the earlier example take $X=L/2$ and $q=\lfloor\sqrt{2L}\rfloor$. Only the universal clique has degrees above $b$ for large $t$. Its size is $o(k)$. The independence number is $\lceil e^{\sqrt L}\rceil$, so property 2 holds. Every nonadjacent pair has exactly $q$ common neighbors, giving property 3. Consequently the example can occur on only $O(t^2/L)$ edges per vertex, even with arbitrary page graphs on the other edges.

## Independence in a graph with few large overlaps inside each neighborhood

Let $F$ have $n>0$ vertices and maximum degree at most $t$. Join pairs whose open codegree in $F$ exceeds $b$ in a graph $P$. Suppose $P[N_F(v)]$ is $k$-degenerate for every $v$. We prove
$$
 \alpha(F)\ge n X/(3t). \tag{3}
$$
Applying (3) to $F=G[A]$ proves the assertions above, since the page cap gives $\Delta(F)\le t$ and one can take $A$ to consist of all sparse neighbors of $w$. Restricting $A$ can only remove auxiliary edges.

### Process

At time $0\le x\le X$ let $D=t e^{-x}$, $B=\delta D$. In the current induced graph let $d_i$ be degrees. At rate $1/D$ for each vertex select it and remove its closed neighborhood. At rate $(D-d_i)_+/D$ discard it alone. Selections form an independent set. Mark all pairs of $P$ initially. For each other pair track the size $s$ of its original common neighborhood intersected with the current vertex set, even after an endpoint disappears. Mark this pair permanently the first time $s\ge B$. Whenever a vertex still present is incident to more than $k$ new marks, discard it. Count even marks to absent vertices. Ties are processed together before using the random rates again.

There are finitely many transitions and possible crossing times since $s$ is integer and $B$ decreases continuously. Between crossings the process has bounded rates. At every regular time, in each current neighborhood the marked graph admits an orientation of outdegree at most $2k$. Use a degeneracy ordering there for the old marks and any orientation for the new ones. No single ordering common to all neighborhoods is needed.

### Cost of hits

For a tracked set of size $s>0$ write $a_i$ for its intersection size with each random deletion move, and $\lambda_i/D$ for the rate of that move. Put $R=\sum_i\lambda_i a_i\ge sD$. Then
$$
 \sum_i\lambda_i a_i^2\le (1+4k)R+(B+2)s^2. \tag{4}
$$
The diagonal contributes $R$. Unmarked distinct pairs occur together in at most $B+2$ closed neighborhoods. The tracked set lies in an original neighborhood of either endpoint, even if the endpoint has disappeared. The same local orientation bound applies on its remaining vertices. Charge each marked pair to its tail $u$ at weight at most $d_u+1$, which is at most the total unscaled deletion rate hitting $u$. Count both orders. This gives $4kR$.

For $s\ge B/2$, (4) gives $\sum_i\lambda_i a_i^2/(sR)\le 2\delta$ for large $t$, since $D\ge\sqrt t$ and $k\le\delta^2D/100$. Use $r=\lceil16X\rceil$ and track $(s/B)^r$ until marking, then freeze the value at one. Its drift before marking is at most
$$
 (s/B)^r\left[r-\frac{rR}{sD}
 \left(1-\frac{r-1}{2}\frac{\sum_i\lambda_i a_i^2}{sR}\right)\right].
$$
This follows from $(1-u)^r\le 1-ru+\binom r2u^2$ on $[0,1]$. Thus above half the threshold its drift is at most $r^2\delta(s/B)^r$. Below half the threshold use $r(s/B)^r\le r2^{1-r}s/B$, also valid at zero. Extra discards never increase an unfrozen term.

Let $Z$ be the expected sum of these terms over initially unmarked pairs, including frozen terms. The total of the initial $s$ is at most $nt^2$, and none of these counts increases. Hence
$$
 Z(0)\le 2^{1-r}nt/\delta,\qquad
 Z'\le r^2\delta Z + r2^{1-r}nt e^X/\delta .
$$
There are no positive jumps in this potential. Integrating gives
$$
 Z(X)\le e^{r^2\delta X}2^{1-r}(1+rX e^X)nt/\delta
 \le nt e^{-8X}
$$
eventually, using $r^2\delta\le 0.03$. Each new mark contributes one at the end. The expected number of extra discards is at most $2Z(X)/k=o(n e^{-X})$.

### Paying for triangles

Write $m$ for the current number of vertices, $M=\sum_i d_i$ and $C$ for the sum of current open codegrees over oriented edges. Then
$$
 C\le (B+4k)M. \tag{5}
$$
Unmarked edges give the first term. Count the marked edges through each common neighbor $z$ instead. The marked graph on its neighborhood has at most $2k d_z$ edges, which gives the second term with orientations. This is why the local condition alone suffices.

Use the potential
$$
 J(x)=e^x\mathbb E[2m-M/D].
$$
At regular times direct differentiation gives
$$
 J'=e^x\mathbb E\left[
 -2m/D+2\sum_i(d_i-D)_+^2/D^2-C/D^2
 \right]. \tag{6}
$$
Indeed the unscaled rate of loss of vertices is $\sum_i(1+\max(d_i,D))$, and that of twice-edges is $2\sum_i d_i\max(d_i,D)-C$. For an edge the union of the two closed neighborhoods has size equal to the sum of endpoint degrees minus the open codegree. At a crossing each extra discard costs at most $2e^X$ in $J$, so their total expected cost is $o(n)$.

Initially $J\ge n$. We have $\mathbb E m\le ne^{-x}$ because every vertex has deletion rate at least one. While $J\ge0$, $\mathbb E M\le2D\mathbb E m$. Therefore by (5) and (6) the integrated negative contribution before a first crossing below $n/2$ is at most
$$
 n X(2e^X/t+2\delta+8k e^X/t)=o(n).
$$
Including the possible jump at that crossing still gives $o(n)$. Hence $J\ge (1-o(1))n$ throughout. The expected selection rate is $\mathbb E m/D\ge J/(2t)$. Integration proves (3).

## Checks and limits

The diagnostic tests (4), (5), (6) and the power inequality by enumerating the possible moves of a given state. Priority-1 job `book_drift_pages_1215` passed 387 drift checks and 99,711 moment checks on 43 control graphs, plus 20,643 checks of the partner count with zero or one page removed. In 183 states the maximum of the neighborhood degeneracies was strictly smaller than the global degeneracy. All 4,553 checks of the nonadjacent partner incidence inequality passed, including 2,709 with positive partner counts. These finite checks do not establish the stopped-process estimates.

For a concrete limitation of the two-root count, take adjacent $w,v$ with $t-1$ pages. Partition the pages into one clique of size $k+2$ and further cliques of size $\lfloor b/4\rfloor$ with a possible smaller last part. There are no edges between parts. For each of $w,v$ add a separate independent set of $\lfloor b\rfloor+1$ vertices adjacent just to that endpoint and to all vertices of the first clique. All edges except $wv$ have codegree $O(b+k)=o(t)$, and $\alpha\le 2(\lfloor b\rfloor+1)+O(t/b)+2<t$. In either orientation exactly the ordered pairs of distinct pages of the first clique are above threshold. They are only $O(k^2)$ pairs, yet both orientations fail the test. This example has small order. It shows why a vanishing exceptional fraction in a single book cannot by itself certify the local condition.

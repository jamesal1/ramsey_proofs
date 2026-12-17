# Common neighborhoods of chordal root patterns

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Mathematical draft · Factorial gap · [Link uniformity](uniform-links.md) · [Shared-root tests](shared-root-tests.md)

I obtain a simultaneous moment condition, including sharp four-cycle counts from the five-clique row onwards, and a [rank lower bound](#arbitrary-complementary-clique-sizes) on the joint law of two cliques drawn through a shared link. For each fixed $m$ the latter reaches an exponent $(2m+1)^2/24-O(1)$ in $t$. The argument leaves a [gap to the rank supplied by the host](#comparing-the-required-rank-with-what-the-host-can-supply). I do not get an unconditional strict gain. The stability inputs are mathematical drafts.

## Setting and proof flow

Fix $m\ge1$, let $L=\log t$, $q=L/t$, $p=mq$, and $s_j=tq^{-j}/j!$. Consider a sequence
$$
 K_{m+2}\not\subset G,\qquad \alpha(G)<t,\qquad n=|G|\sim s_m .
$$
Equality of the limsup in this row would give such a sequence. Under equality in every fixed row one can first prescribe any finite depth, use just one such sequence at that depth, and work in its typical clique links. The subsequence in $t$ may depend on the prescribed depth. All limits here have fixed depth.

1. Use the clique extension ceilings and [saturation in preceding rows](uniform-links.md#tightness-in-every-preceding-row) to count ordered chordal patterns. This step also identifies the measure on each earlier link.
2. When adding a root whose earlier neighbors form a clique, use [contacts on smaller subsets](group-capture.md#contact-estimates-on-smaller-subsets) inside that link. This controls the common neighborhood up to the last step on which the previous pool has polynomially more than $t$ vertices.
3. Count the cliques inside the common neighborhood in the opposite order. Their full expected count comes from typical root choices. Hereditary independence then excludes a large contribution to suitable moments from atypically large common neighborhoods.
4. Recount through either side of a complete bipartite graph, or through two vertices of an independent terminal set. Keep arbitrary marks on completing cliques before drawing the last root.
5. Compare two samples from a shared link with the product law. Almost uniform projections and a small joint support force high rank. Compare with the actual number of common witnesses.

The only fixed-clique independence input needed besides the linked stability results is the one used in [the smaller-subset estimate](group-capture.md#contact-estimates-on-smaller-subsets). In a $K_{m+2}$-free graph with $\alpha<t$, each subset of size $M\ge t^{1+\epsilon}$ spans at least $c_{m,\epsilon} q M^2$ ordered edges. Indeed its mean degree $d$ is at least $M/t-1$. Restrict to the half of degree at most $2d$ and use the fixed-clique bound $\alpha\gg_m M\log d/d$ there. In particular this lower bound holds on *arbitrary* subsets, including rare choices that make the root intersections large.

## Chordal roots and the moment range

Let $F$ have $r$ labeled vertices in an order such that the earlier neighbors of each vertex form a clique. Write $d_i$ for their number. This is the reverse of a perfect elimination order for a chordal graph. Let $X$ be a uniform **injective** copy of $F$ with no conditions on the other pairs. Use $H_X=G[N(X)]$ for the common neighborhood of all the vertices and $h_X=|H_X|$. Set
$$
 M_m(F)=\prod_{i=1}^r s_{m-d_i},\qquad
 b_m(F)=s_m q^r\prod_{i=1}^r(m-d_i).
$$
The first formula applies for $d_i\le m$. For $1\le r\le m$ one has
$$
 \boxed{\displaystyle
 \#F\sim M_m(F),\qquad
 \mathbb E\left|\frac{h_X}{b_m(F)}-1\right|^{m+1-r}=o(1).
 } \tag{1}
$$
For example, for $r$ unrestricted roots $b_m=s_m p^r$, and for a clique $b_m=s_{m-r}$. For a disjoint union of cliques of orders $a_i$, it is $s_m\prod_i(s_{m-a_i}/s_m)$. The expectation here can sample disjoint cliques uniformly or sample those cliques independently and condition on being vertex-disjoint. Repetitions matter for high moments, so we specify the sampling law.

### Counting the patterns

For any fixed pattern in such an order with all $d_i\le m$, the number of copies is at most $(1+o(1))M_m(F)$ by the clique ceilings. To see that it is asymptotic to this bound, consider the required clique $B$ of size $d_i$ in each prefix. Any specified clique of a chordal graph can occur first in a construction order. For example, in an elimination order delete a simplicial vertex outside it until only that clique remains. This is possible by the two nonadjacent simplicial vertices property for noncomplete chordal graphs, and is immediate in complete graphs. The multiset of earlier degrees is invariant since the chromatic polynomial is $\prod_i(z-d_i)$. Thus the number of ways to finish any such prefix after fixing the copy of $B$ is at most $(1+o(1))M_m(\mathrm{prefix})/M_m(B)$. The $o(M_m(B))$ cliques with deficient link size account for a negligible number of prefixes. Inductively the remaining prefixes have the prescribed number of extensions up to relative $o(1)$, since avoiding a bounded list of used vertices costs $O(1)$. This proves the count, also for patterns longer than $m$ if all $d_i\le m$.

In particular any fixed clique of a uniform copy has asymptotically uniform marginal in total variation. Applying the count to the join $F\vee K_j$ (all edges between the two graphs) gives
$$
 \mathbb E T_j(H_X)\sim B_{m,j}(F):=
 \prod_{i=0}^{j-1}b_{m-i}(F),\qquad 1\le j\le m+1-r, \tag{2}
$$
where $T_j$ counts ordered cliques. Indeed placing the clique first gives the factors $s_m\cdots s_{m-j+1}$ and shifts every $d_i$ by $j$. The indices in (2) keep $m-j+1>\max d_i$. More generally the same formula holds as long as $j+\max d_i\le m$.

### Order concentration

Use induction on $r$ with an empty prefix of order $n$. Drop the last root, leaving $F'$, and let $B$ be its prescribed earlier neighbors, of size $d_r$. A uniform prefix followed by a uniform allowed extension gives the uniform full law up to $o(1)$ in total variation. Indeed the extension count has the uniform upper bound and the matching mean just proved. With high probability the link of $B$ is saturated in row $m-d_r\ge1$. Within it the set $A=N(X')$ has order
$$
 |A|\sim b_m(F')=\Theta_m(t^{m+2-r}/L^{m+1-r})
$$
in probability, in particular at least $t^{3/2}$ with probability tending to one. The ratio $2e(A)/(q|A|^2)$ is bounded in probability by (2) for $F'$ and $j=2$, with the empty prefix handled by the degree cap. The uniform smaller-subset estimate inside the link of $B$ gives
$$
 |N(x_r)\cap A|=(1+o_{\mathbb P}(1))(m-d_r)q|A|.
$$
One can first bound the density ratio by a fixed constant, apply the estimate uniformly over all eligible $A$, then let the constant increase. This argument allows $A$ to depend on the earlier roots and the graph. The desired ratio converges to one in probability, and its mean tends to one by (2). Thus convergence also holds in $L^1$.

### Counting shared completions

For every $j$ in (2) with $r+j\le m+1$,
$$
 \mathbb E\left|\frac{T_j(H_X)}{B_{m,j}(F)}-1\right|=o(1). \tag{3}
$$
For $j=1$ this was just proved. For $j>1$ sample incidences $(X,x)$ with $x\in N(X)$ uniformly. Seen from $x$, their number is the count of $F$ in the link of $x$, bounded by $(1+o(1))M_{m-1}(F)$ for every $x$ and asymptotic to this for almost all $x$. This follows by the same clique ceilings and by the count in saturated links. In a typical such link the induction hypothesis gives $T_{j-1}(H_X\cap N(x))\sim B_{m-1,j-1}(F)$ in probability. Here the notation denotes the induced intersection. Equivalently one may count only these good incidences, so no uniform integrability in atypical links is assumed.

Seen from $X$, the incidence law weights each copy by $h_X$, which changes its law by $o(1)$ in total variation by the $L^1$ result. Hence almost every $X$ has the claimed estimate for all but $o(h_X)$ of its $x$. Summing over those $x$ gives the correct lower bound in probability for $T_j$, since $B_{m,j}=b_m B_{m-1,j-1}$. The matching mean (2) proves (3), including the upper tail.

### Why the exceptional roots do not carry the moment

Write $a=m+1-r$. For $a\ge2$ and $h_X\ge b_m(F)$ the hereditary edge lower bound gives
$$
 T_a(H_X)\ \ge\ c_m h_X^a q^{\binom a2}. \tag{4}
$$
For detail, if the next-rank lower bound is $c\,d^{k-1}q^{\binom{k-1}2}$ in the neighborhood of a vertex of degree $d$, sum it over vertices whose degree in the current pool is at least $c' q$ times the pool size. For small enough $c'$ these vertices carry at least a fixed multiple of $q$ times the squared pool size in total degree by the hereditary edge bound. This gives the bound at rank $k$ by $d^{k-1}\ge d(c' q\,|\mathrm{pool}|)^{k-2}$. At rank two the smallest pool on which an edge lower bound is needed still has size $\Omega_m(q^{a-2} b_m(F))=\Omega_m(t^2/L)$.

By (2), $B_{m,a}(F)\asymp_m b_m(F)^a q^{\binom a2}$. Thus (3) and (4) make $(h_X/b_m(F))^a$ uniformly integrable. Convergence in probability finishes (1). The rank-one case was already handled. This argument does not claim a higher power when the next pool has order only $\Theta(t)$.

## Reversing the order

### Several cliques in the same intersection

For $b\ge1$ independent uniform roots $Y=(y_1,\ldots,y_b)$, now **with** replacement, put $H=G[N(Y)]$. Let $C_j=T_j(G)$ and $u_j=s_{m-j}/s_m$. For fixed $j_1,\ldots,j_k\ge1$,
$$
 \boxed{\displaystyle
 b+\sum_i j_i\le m+1
 \quad\Longrightarrow\quad
 \mathbb E\prod_{i=1}^k
    \frac{T_{j_i}(H)}{C_{j_i}u_{j_i}^b}=1+o(1).
 } \tag{5}
$$
First insist that the cliques be mutually vertex-disjoint. Sample them in the parent before choosing $Y$. Their disjoint union is chordal, so (1) gives the $b$th moment of the order of their common neighborhood as $(1+o(1))(s_m\prod_i u_{j_i})^b$. Dividing by $n^b$ pays exactly for $Y$. Independent cliques in the parent are disjoint with probability $1-o(1)$ by their vertex marginals.

To bound collisions **after** the weighting by $Y$, add the cliques in order, keeping $a_i$ new vertices of the $i$th clique and dropping all constraints involving its repeated vertices. For each of the boundedly many coincidence patterns this leaves a disjoint union of cliques of orders $a_i\le j_i$. Its bound by the preceding argument, with $C_0=u_0=1$, has ratio at most a constant times
$$
 \prod_i\frac{C_{a_i}u_{a_i}^{b}}{C_{j_i}u_{j_i}^{b}}
 \asymp_m \prod_i\prod_{h=a_i}^{j_i-1}\frac{q^{-b}}{s_{m-h}}.
$$
Every displayed factor is $o(1)$ since $m-h\ge b$. Thus all collisions together are negligible. This is why the identity applies to ordinary products in (5).

In particular, for $a+b\le m+1$ the number of homomorphisms of $K_{a,b}$ is $(1+o(1))n^{a+b}p^{ab}$, even allowing repetitions. For $m\ge3$ the codegree $c(y,z)$ of two uniform independent draws satisfies
$$
 \mathbb E\left|\frac{c(y,z)}{np^2}-1\right|^{m-1}=o(1),
 \qquad
 \operatorname{tr} A_G^4\sim (np)^4. \tag{6}
$$
Indeed (5) gives all moments up to $m-1$ for this ratio. The second gives convergence in probability and the top moment together with that convergence gives uniform integrability of its top power. At five this removes a possible squared-codegree excess from the [random-root test](random-root-neighborhoods.md#at-five), giving $\mathbb E b^2=1+o(1)$ in that notation. It does not determine $\mathbb E[b^2/a]$ when $a$ is small. At four this argument gives only the first moment.

### Two vertices from a terminal independent set

Let $C$ be a uniform ordered $m$-clique. Its terminal set $P_C=N(C)$ is independent and has size $\sim t$ in probability, with size always below $t$. Draw two vertices uniformly from $P_C$, using any convention for an empty set. Then their joint law differs in total variation by $o(1)$ from two uniform draws in $V(G)$. Equivalently, writing $U(y,z)=T_m(G[N(y,z)])$ for the number of common completions,
$$
 \boxed{\displaystyle
 \mathbb E_{y,z}
 \left|\frac{U(y,z)}{C_m(t/n)^2}-1\right|=o(1).
 } \tag{7}
$$
The ratio is taken under independent uniform draws. This reaches $b+j=m+2$ for $b=2,j=m$, one beyond (3).

At $m=1$ the [independent-set contact estimate](uniform-links.md#statements) applied to $N(y)$ gives $c(y,z)\sim L$ in probability. The mean is asymptotic to $L$ by summing degree squares, proving the $L^1$ claim. For $m\ge2$, lift through the first clique vertex as in (3). The weighting of $(y,z)$ by $|N(y,z)|$ preserves typical pairs in both directions by the $L^1$ order result, and in the link of a typical first vertex (7) is available at $m-1$. The resulting lower estimate has the right constant since
$$
 (np^2)\left(\prod_{i=1}^{m-1}s_{m-i}\right)(t/s_{m-1})^2
   \sim C_m(t/n)^2.
$$
The matching mean counts $\sum_C |P_C|^2/n^2$. These arguments can first use distinct $y,z$, since the diagonal contributes only $O(1/t)$ in the normalized incidence law. Finally the law of a clique tilted by $|P_C|^2$ differs from the uniform clique law by $o(1)$ in total variation, proving the sampling assertion. The same assertion holds in every typical prefix link, conditional on that prefix. At four the normalizing count is $\sim 2tL$ for ordered edges in a typical nonedge's common neighborhood.

There is also a marked form at the last step. Fix a typical prefix of $m-1$ vertices and call its triangle-free link $J$, of order $V\sim t^2/L$. For each $y\in J$ choose $B_y\subseteq N_J(y)$ arbitrarily. Then for independent uniform $y,z\in J$,
$$
 \mathbb E\left|
     \frac{|B_y\cap N_J(z)|}{L}-\frac{|B_y|}{t}
 \right|=o(1). \tag{8}
$$
This is exactly the contact estimate in $J$, since each $B_y$ is independent. In particular if $B_y=N_J(y)\cap B$ for a fixed subset $B$ chosen after seeing the prefix, the second term can be replaced by $|B|/V$ using uniform cuts. Sampling a last root in a positive fraction of $J$ still gives an asymptotically uniform pair of terminals in $J$. This preserves no information about conditioning on a single specified last root.

## Marking whole completions before one more root

One can allow the mark in (8) to depend on a whole completing clique **before** exposing the other page, including the prefix itself. More generally take $F$ chordal on $r$ roots, $X$ a uniform copy, $B$ a designated clique of $d$ vertices of $X$ (possibly empty), and $j\ge1$. Suppose
$$
 r+j\le m,\qquad\text{or}\qquad
 r+j=m+1,\ \ F\text{ complete},\ \ d<r .
$$
At each $X$ choose any weights $0\le f_X(D)\le1$ on ordered $j$-cliques $D$ of $H_X$. Write $W_X=\sum_D f_X(D)$ and $W_X(z)$ for the sum restricted to $D\subset N(z)$. Put
$$
 R_j=\frac{s_{m-d-j}}{s_{m-d}}.
$$
Then
$$
 \boxed{\displaystyle
 \mathbb E_X\frac{1}{s_{m-d}}\sum_{z\in N(B)}
 \left|W_X(z)-R_j W_X\right|
       =o\!\left(R_j B_{m,j}(F)\right).
 } \tag{9}
$$
The normalizer $s_{m-d}$ is deterministic. The estimate holds uniformly over the weights, including a different extremizing choice at every $X$. Thus it gives the estimate with the actual uniform last root for typical $X$. It need not give relative accuracy on a vanishing fraction of the completions.

### Proof by removing one clique coordinate

Let $D'$ run over ordered $(j-1)$-cliques of $H_X$, with the empty prefix allowed. Define
$$
 A=N(X\cup D'),\qquad J=G[N(B\cup D')],\qquad
 i=m-d-j+1\ge1,\qquad g_X(D')=\sum_{a\in A} f_X(D'a).
$$
Under the uniform law on all incidences $(X,D')$, these form a uniform copy of the chordal graph $F\vee K_{j-1}$. The mean order of $A$ is asymptotic to $S=b_{m-j+1}(F)$, with $|A|/S\to1$ in $L^1$ by (1), using the count identity for the join. The link $J$ is typically saturated at row $i$ by the clique marginal argument. In the first regime $S\ge t^{3/2}$ eventually, and $e(A)/(q|A|^2)$ is bounded in probability by (2) for the join. In the second regime $A$ is independent. In both regimes the contact estimate in $J$ gives
$$
 \mathbb E_{X,D'}\sum_{z\in J}
 \left|\sum_{a\in A\cap N(z)} f_X(D'a)-i q\,g_X(D')\right|
   =o(s_i\, i q S). \tag{10}
$$
For the first regime apply smaller-subset contacts to level sets of weight of order at least $\epsilon S$, and for the second use independent-set contacts. Smaller sets cost $O(\epsilon s_i i q S)$ by the degree cap. The same cap bounds the whole absolute sum by $O(s_i i q |A|)$ even on atypical contexts. The $L^1$ convergence of the order therefore justifies averaging, first with fixed cutoffs and then removing them.

Sum (10) over the prefixes. After division by $s_{m-d}$ this replaces $W_X(z)$ by
$$
 i q\sum_{D'\subseteq N(z)}g_X(D')
$$
at the error in (9), since $s_i i q/s_{m-d}=R_j$ and $S B_{m,j-1}(F)=B_{m,j}(F)$, with $B_{m,0}=1$. For $j=1$ this finishes the proof. Otherwise truncate $g_X$ at $2S$. The lost mass is $o(S)$ in mean per incidence, again by $L^1$ convergence. Its contribution after summing over $z$ is negligible since $|J|\le(1+o(1))s_i$. Apply (9) at $j-1$ to the truncated weights divided by $2S$, then restore the lost mass in the comparison term. This gives $i q R_{j-1} W_X=R_jW_X$ as required.

### A choice after seeing the first page

Take $X=y$, $B=\varnothing$, $j=m$. For every $y$ arbitrarily select a family $\mathcal D_y$ of ordered $m$-cliques in $N(y)$. Equation (9) gives
$$
 \mathbb E_{y,z}
 \left|
 |\{D\in\mathcal D_y:z\in P_D\}|-\frac tn |\mathcal D_y|
 \right|=o\!\left(C_m(t/n)^2\right). \tag{11}
$$
Here $y,z$ are uniform independent vertices. Equivalently choose a uniform terminal clique $D$, then two uniform pages $y,z$ in its independent set. Allow a bit $b=b(y,D)$ chosen with knowledge of the entire host. The law of $(y,b,z)$ is within $o(1)$ in total variation of the law obtained by keeping $(y,b)$ and redrawing $z$ uniformly from the host. Indeed under the size-squared tilt the counts for both values of the bit are (11), and removing that tilt costs $o(1)$. The bit may specify a proposed location for the second page depending on the first. It cannot use the identity of the second page.

This goes beyond (7), which only permits a test on $(y,z)$. A bounded alphabet in place of a bit works by summation. There is no simultaneous guarantee for messages with enough values to specify $D$ itself. The support of $z$ given $D$ has size at most $t$, so such a guarantee would be false.

## Two edges drawn through one common clique

Here the full joint law has to differ sharply from each of its projections. Let $m=2$ or $3$, choose a uniform ordered $(m-1)$-clique $B$, and in $J=G[N(B)]$ draw two independent uniform ordered edges $A=(u,v)$ and $D=(y,z)$. Use any convention for an empty link. Let $P$ be the resulting law of $(u,v,y,z)$, let $U$ be the law of two independent uniform ordered edges of the **parent**, and let $\pi$ be the endpoint law of a uniform ordered parent edge.

* Deleting any one of the four positions makes the two laws $o(1)$ apart in total variation.
* There is an event $E$ of $P$-probability $1-o(1)$ with
$$
 U(E)\le (1+o(1))\delta_m,\qquad
 \delta_2=2L^2/t,\qquad \delta_3=6L^3/t. \tag{12}
$$
* For any law $Q$ within $o(1)$ in total variation of $P$, its matrices with $u,y$ fixed satisfy the ordinary real rank bound
$$
 \boxed{\displaystyle
 \mathbb E_{u,y\sim\pi\otimes\pi}
 \operatorname{rank}\big[\,Q(u,v,y,z)\,\big]_{v,z}
 \ \ge\ (1-o(1))/\delta_m.
 } \tag{13}
$$
In particular a simulation in which $v,z$ are conditionally independent given the two exposed endpoints $u,y$ and an additional label needs at least $(1-o(1))/\delta_m$ labels if the alphabet is common to all endpoints. With $o(1/\delta_m)$ labels the total variation distance tends to **one**. Randomized labels and randomized outputs are allowed. These assertions also apply in the corresponding typical links at any higher fixed row. They do not assert the existence of such a simulation of low rank.

### Three positions

The first assertion works for every $m\ge2$. Replacing the sampling rule by first choosing a uniform incidence $(A,B)$ and then a uniform vertex $y$ in $J$ changes the $(A,y)$ law by $o(1)$. Indeed the weight of $B$ changes by a factor proportional to $T_2(J)$, asymptotic to its uniform ceiling $s_1s_0$ on almost all $B$. In typical $J$ the endpoint law is within $o(1)$ of uniform by degree saturation. The incidence $(A,B)$ is a uniform ordered $(m+1)$-clique in the corresponding order. Its marginal on $A$ is asymptotically uniform on edges. Given $A$, it samples $B$ uniformly among the $(m-1)$-cliques of the common neighborhood of $A$.

Use (9) with $X=A$, empty designated clique, $r=2$ and $j=m-1$. It gives
$$
 \mathbb E_{A,y}\left|
 T_{m-1}(G[N(A,y)])-\frac{s_1}{s_m}T_{m-1}(G[N(A)])
 \right|=o\!\left(\frac{s_1}{s_m}B_{m,m-1}(K_2)\right)
$$
under independent uniform choices of the parent edge and vertex. This is precisely the required comparison for uniform incidences $(A,B,y)$, after summing over $B$. Weighting the previous $(A,B)$ experiment by $|J|$ to make those incidences uniform costs $o(1)$ by the same argument about ceilings. The parent endpoint law $\pi$ differs from uniform by $o(1)$. Swapping edges and exchanging their ends proves all four projections. The proof permits choosing arbitrary marks of $B$ depending on $A$ before observing $y$.

### Four positions and rank

Let $E$ mean that both edges are in the common neighborhood of some $(m-1)$-clique. Count unordered witnesses, allowing several distinct witnesses per pair. The sum below runs over ordered $B$.
$$
 U(E)\le\frac{\sum_B T_2(J)^2}{(m-1)!\,C_2^2}
       \le (1+o(1))\frac{C_{m-1}(s_1s_0)^2}{(m-1)!\,C_2^2}.
$$
This gives (12). In contrast to the projections, the full laws have asymptotically disjoint supports in the sense of total variation.

Here is a finite matrix argument for (13). Write $w_{uy}=\pi(u)\pi(y)$ and $p_u(v)$ for the uniform measure on $N(u)$, so $U=w_{uy}p_u(v)p_y(z)$. Discard $Q$-mass outside the parent edge pairs, which amounts to restricting rows and columns, and ignore $w_{uy}=0$. Fix $c>1$. For each $u,y$, discard whole rows for which the original $Q$-mass on $(u,v,y)$ exceeds $c w_{uy}p_u(v)$ and whole columns with the analogous excess on $(u,y,z)$. Denote the remainder by $Q'$. When $Q$ is close to $P$, the discarded mass is $o(1)$ by the two three-position comparisons. Indeed the mass on any such excess set is at most $c/(c-1)$ times the positive marginal excess over the reference. One can then take $c\downarrow1$ sufficiently slowly.

The matrix
$$
 M_{uy}(v,z)=\frac{Q'(u,v,y,z)}
                   {w_{uy}\sqrt{p_u(v)p_y(z)}}
$$
on the supported rows and columns has operator norm at most $c$. Apply Cauchy to the sum against two vectors using the weights $Q'/w_{uy}$, then the two marginal bounds. Its squared Frobenius norm is at most $c^2$ times the rank of the original matrix, since deleting rows and columns and diagonal scaling cannot raise rank. Consequently
$$
 Q'(E)^2
 \le U(E)\sum_{u,y}w_{uy}\|M_{uy}\|_F^2
 \le c^2 U(E)\sum_{u,y}w_{uy}\operatorname{rank} Q_{uy}.
$$
The left side tends to one, proving (13). Even for arbitrary $Q$ the $P$-mass lost on the discarded rows and columns is at most $2/c+o(1)$ by the marginal tests and the unit total mass of $Q$. Hence the overlap of the laws is at most $2/c+o(1)+c\sqrt{U(E)\mathbb E_w\operatorname{rank} Q_{uy}}$. Taking a fixed $c$ and then sending it to infinity proves the total variation assertion. A mixture of $h$ product measures gives rank at most $h$ at each pair, proving the label consequence.

In particular a model assigning finitely many compatibility types to a partially exposed pair of edges would have to explain an unbounded rank by some dependence beyond those types. The bound concerns the matrix of joint probabilities after fixing one endpoint on each side. It does not bound the number of labels needed just to describe the original vertices.

## Arbitrary complementary clique sizes

The same obstruction grows quadratically in the depth in units of $\log t$. Take $k\ge2$, $b\ge1$, $k+b=m+1$. Choose $B$ a uniform ordered $b$-clique and draw two independent ordered $k$-cliques $A=(u,V)$ and $D=(y,Z)$ in its link. Denote their law by $P$ and the product of two uniform parent $k$-clique laws by $U$. The blocks $V,Z$ now have $k-1$ positions each. Keeping **one full clique and one vertex of the other** gives $o(1)$ total variation distance from the corresponding product projection. The proof of the three-position assertion applies with $T_k(J)$ in place of $T_2(J)$ and (9) at $r=k,j=b$. The endpoint law $\pi$ for a uniform parent $k$-clique is again within $o(1)$ of uniform. No assertion is made about keeping $k-1$ vertices of the other clique when $k>2$.

The event $E$ of a common $b$-clique witness has product probability at most
$$
 \begin{aligned}
 (1+o(1))\delta_{m,k}
 &= (1+o(1))\,\frac{C_b(\prod_{i=0}^{k-1}s_i)^2}{b!\,C_k^2}
  \ \sim\ \frac1{b!}\prod_{i=0}^{b-1}\frac{s_i^2}{s_{k+i}}\\
 &= \frac1{b!}\left(\prod_{i=0}^{b-1}\frac{(k+i)!}{(i!)^2}\right)
      \frac{L^{\gamma+b}}{t^\gamma},\qquad
 \gamma=\frac{b(2k-b-1)}2 .
 \end{aligned} \tag{14}
$$
Here one can take $\delta_{m,k}$ to be the final exact expression. The same matrix proof with indices $V,Z$ now forces
$$
 \boxed{\displaystyle
 \liminf_{t\to\infty}\frac1L\log
 \mathbb E_{u,y\sim\pi\otimes\pi}
 \operatorname{rank}\big[\,Q(u,V,y,Z)\,\big]_{V,Z}
 \ \ge\ \gamma
 } \tag{15}
$$
for any approximation in vanishing total variation. This matters when $2k>b+1$. For instance at five take $k=3,b=1$. One needs mean rank at least $(1-o(1))t^2/(6L^3)$. For each fixed $m$, take $b$ a nearest integer to $(2m+1)/6$ in the allowed range. Then $\gamma=(2m+1)^2/24-O(1)$. Thus a single construction principle with an upper bound $t^{o_m(m^2)+o_t(1)}$ on these mean ranks cannot saturate all fixed rows. In this notation the exponent bound first holds as $t\to\infty$ at each fixed $m$, and only the resulting exponents are then compared as $m$ increases.

### Information still carried after exposing the two vertices

The same cost holds in conditional mutual information, in natural units. Under $P$,
$$
 I(V;Z\mid u,y)\ \ge\ (\gamma-o(1))L. \tag{16}
$$
Indeed $I(A;D)=D_{\rm KL}(P\|P_A\otimes P_D)$. Ignoring empty links by conditioning on success, the probability of $E$ is one. The relative entropy against $U$ is at least $\log(1/U(E))$. The two marginal divergences against uniform ordered cliques are $o(L)$ by total variation convergence and the alphabet bound $n^k=t^{O_m(1)}$. Thus $I(A;D)\ge(\gamma-o(1))L$. The two projection statements give $I(A;y),I(u;D)=o(L)$ by the same entropy continuity bound, and the chain rule proves (16). For clarity, two laws at total variation $\epsilon$ on an alphabet of size $N$ have entropy difference at most $\log 2+\epsilon\log N$ by coupling them to be equal except with probability $\epsilon$ and recording that event. This also removes the conditioning on success and allows vanishing total variation perturbations in (16) on the same alphabet.

In particular any additional random variable rendering $V,Z$ conditionally independent given it and $u,y$ costs at least $(\gamma-o(1))L$ in conditional entropy. The real-rank result also applies to signed matrix factorizations, for which this information argument alone would not suffice.

### Comparing the required rank with what the host can supply

The model provided by the graph itself takes $B$ as the additional variable. At $u,y$ its number of possible values, up to permutations, is at most $T_b(G[N(u,y)])/b!$. The conditional product property persists after fixing $u,y$ since this fixes one coordinate of each independently drawn clique. Condition on the existence of $k$-cliques in the sampled link at the start. This changes the law by $o(1)$ and avoids the convention on failed draws. Averaging this rank upper bound with $\pi\otimes\pi$ costs at most
$$
 (1+o(1))\frac{C_b}{b!}\left(\frac{s_{m-b}}{s_m}\right)^2,
 \tag{17}
$$
by summing the squared orders of the links, since the maximum atom of $\pi$ is $(1+o(1))/n$. The exponent of $t$ here is $\gamma+b(b-1)$. For $b=1$ the two exponents agree exactly. The remaining factor comparing (17) to the rank required by (14) is $(1+o(1))m^2L^2$. In particular at four the graph offers about $2t$ labels against a requirement of about $t/(2L^2)$. Forgetting that these labels must be actual common neighbors does not give a contradiction.

For $b=1$ there is a further decoding requirement. Given $A$ and $y$, the witness belongs to the list $N(A)\cap N(y)$, and this list has size $(m+o(1))L$ with high probability. Indeed $N(A)$ is a terminal independent set of size $\sim t$ for a typical $A$, so this follows from contacts and the product projection. The same holds with $D,u$. Both lists must point to **the same vertex**. The $mL$ scale explains why even the polynomially sharp $b=1$ rank test can leave a squared logarithmic factor.

## A test with different orders of replacing the roots

Take a uniform ordered $(m+1)$-clique. A single update replaces one prescribed coordinate by a uniform point of the common neighborhood of the other $m$ coordinates, allowing the old value. Each update preserves the uniform clique law exactly. Consider the joint law of the initial and final cliques. Its distance from two independent uniform cliques has the following properties.

* A recursive sequence of $2^{m+1}-1$ single updates gives distance $o(1)$.
* Every fixed schedule with fewer than $(m+1)(m+2)/2$ updates gives distance $1-o(1)$.
* Regardless of length, distance is $1-o(1)$ if at some stage $b$ coordinates together are adjacent to all positions of a specified $k$-subclique of the initial state and a specified $k$-subclique of the final state, with $k+b=m+1$ and $2k>b+1$. It suffices that this happen with probability $1-o(1)$.

For the first assertion, on one coordinate perform one update. On more coordinates, keep the first fixed, run the recursive sequence on the others, update the first once, and repeat the recursive sequence on the others. The induction hypothesis in the typical link of the first vertex permits replacing the first recursive run by a fresh uniform clique conditional on this vertex. The total variation error averaged over the vertex is $o(1)$, because the vertex marginal of the stationary law is asymptotically uniform. The second run can also be replaced by a fresh conditional draw at this cost. To see this even in the presence of the original state, retain the entire history through the input to the run. Its effect on the error is exactly to average the distance between the transition law at that input and the fresh conditional law. The input has the stationary marginal. The central replacement now relates the old and new first vertices by sampling two independent pages of the same terminal set, with the terminal clique tilted by its order. This tilt costs $o(1)$. Equation (7) finishes the induction, since the other entries on the two sides are conditionally fresh given their respective first vertices.

For the second assertion each update has fewer than $t$ possible outputs, whereas $C_{m+1}=t^{(m+1)(m+2)/2+o(1)}$. The reachable pairs have product mass tending to zero. For the third, under independent endpoint states the two specified subcliques have the product law up to $o(1)$ in total variation. Their chance to share such a witness tends to zero by (14). For example at four one can keep a new first coordinate while the old second and third coordinates are replaced any number of times, then leave their final values fixed. The two pairs share that first coordinate forever as a witness, even if the first coordinate is later changed. Such a schedule cannot replace the recursive seven-update sequence. These conclusions concern a stationary initial clique, with no worst-case mixing assumption.

## Controls and remaining obligation

**An abstract law with the required dependence.** Let the exposed marks $u,y$ be independent uniform variables, and take $V,Z$ equal to the same independent uniform label in an alphabet of size $h$. One whole block and the exposed mark of the other have the required product laws. The full distribution is supported on a set of product mass $1/h$, and every conditional matrix has rank $h$. For the stronger requirement at two edges, where either coordinate can be retained, use independent uniform $u,v,y$ in $\mathbb Z/h\mathbb Z$ and set $z=u+v-y$. All three-coordinate projections are product, and the same support and rank conclusions hold. These examples have no common graph or independence cap. They show why the projection and support tests do not exclude one another.

**A common-law check on the standard models.**

* For the [label rule](label-links.md#independent-labels-reproduce-the-row-product) with fixed $m$ the first coordinate is a proper $(m+1)$-coloring. The resulting independent classes already violate uniform cuts. At the population level take alphabet sizes $d=m+1,\ldots,D$. For two independent rows the probability a third sees both, divided by the square of the one-row probability, is a product of independent factors. Each factor is $d/(d-1)$ with probability $1/d$ and $1-1/(d-1)^2$ otherwise. It has mean one and second moment $1+1/(d-1)^3$. The population four-cycle ratio is therefore at least $1+1/m^3$, whereas (6) requires one for fixed $m\ge3$. This calculation concerns the fixed-depth population, not the varying-depth assertion of the label note.
* The [spherical rule](spherical-links.md#construction) has a coordinate with inner products at most $-1/m$ on edges. At fixed $m$ a random hyperplane cuts each edge with probability at least $\arccos(-1/m)/\pi>1/2$. That would contradict the parent cut estimate. This difference can vanish with $m$ and gives no uniform-in-depth claim.
* For [ordered flags at four](flag-link-cuts.md#application-to-ordered-flags), label at a root $x$ the earlier neighbors by the line spanned with $x$ and the later ones by the line of intersection with the plane at $x$. Edges across the order cut have equal labels. For each earlier pair of neighbors with different labels there is no shared later neighbor. In a hypothetical saturated link with linear earlier and later parts, (8) forces almost all such earlier pairs to have the same label. A single label would then contain almost all the earlier part, contradicting the absence of within-side edges of the same label and uniform cuts in the link. Roots of middle rank have both parts linear for almost all such roots, by applying parent cut uniformity to a fixed first and last quarter. This checks the shared completions directly.

**What remains.** The most economical next obstruction from these tests is at $b=1$. At every typical $u,y$ the conditional matrix is a sum over $x\in N(u,y)$ of outer products supported on the two lists of $(m-1)$-cliques in $N(u,x)$ and $N(y,x)$. Its weights come from the single sampling rule at $x$. An approximation of vanishing total variation obtained by simultaneously compressing those sums to mean rank below $(1-\epsilon)t^{m-1}/(m!L^m)$ for a fixed $\epsilon>0$ would contradict (13)–(15). A proof would have to use overlap of the lists across **different** $u,y$ or a further restriction on the kernels. Neither the size of the common neighborhood nor the abstract incidence laws give that compression. I have no proof that it is always possible. No SAT or computational case exclusions enter these arguments.

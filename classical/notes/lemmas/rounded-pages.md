# A leading coefficient from two pages and integer degrees

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026. Mathematical draft. Proof flow · Arithmetic checks.
No claim of priority, independent review or Lean verification.

## Statement

Fix an integer $m\ge2$, write $L=\log t$, and let $G$ have independence
number below $t$. For an ordered clique $C$ write $h_C$ for the order of
its common neighborhood. Write $A_i$ for the number of ordered $i$-cliques
and $W_i=\sum_{|C|=i} h_C^2$, with $A_0=1$, $h_\emptyset=n$.
Suppose for a fixed $b\ge0$
$$
 W_m\le (b+o(1))\,\frac{t^2}{L}A_m .
$$
Then
$$
 \boxed{\displaystyle n\le
 \left(\frac{F(b)}{m!}+o(1)\right)\frac{t^{m+1}}{L^m},
 \qquad F(b)=\min_{j\in\mathbb N,\ j\ge1}
 \left(\frac{j+1}{4}+\frac{b}{2j}\right).} \tag{1}
$$
There is no clique exclusion or individual cap in this statement.
In fact under the looser $W_m=O(t^2 A_m)$ the same conclusion holds
if only the **ordered nonadjacent page pairs** number at most
$(b+o(1))t^2 A_m/L$. This counts induced $K_{m+2}$ minus one edge,
each with $2m!$ orderings.

Let $B_{m,s}$ be a clique of size $m$ joined to $s$ pages, with no
requirements among the pages in a copy. Absence of $B_{m,s}$ gives
$h_C<s$ for every $m$-clique. For $s=\lfloor t/\sqrt{2L}\rfloor$,
(1) gives
$$
 R(B_{m,s},K_t)\le
 \left(\frac{3}{4m!}+o(1)\right)\frac{t^{m+1}}{L^m}.
$$
For ordinary books ($m=2$) the coefficient is **$3/8$**. With a triangle
as spine it is **$1/8$**. The smooth two-root calculation would give
$(1+\sqrt5)/8$ and $(1+\sqrt5)/24$, respectively. These are comparisons
on the **same** varying-page problems. The relationship with ordinary
clique Ramsey numbers is discussed at the end.

## Pooled growth of clique counts

Let $D_i=A_{i+1}/A_i$ whenever $A_i>0$. We need only consider sequences
with $n\ge c_0 t^{m+1}/L^m$ for fixed $c_0>0$. Random-order independence
in each common neighborhood and Cauchy give
$$
 A_i D_i^2\le W_i\le t(A_{i+1}+A_{i+2}),\qquad
 D_{i+1}\ge D_i/t-1. \tag{2}
$$
In particular all required clique counts are positive for large $t$.
Starting from $D_0=n$ forwards and $D_m\le\sqrt{W_m/A_m}=O(t)$
backwards gives
$$
 \Omega(t^{m+1-i}/L^m)\le D_i\le O(t^{m+1-i})
 \quad(0\le i\le m).
$$
We prove the improvement
$$
 D_{i+1}\ge (m-i-o(1))\,\frac{L}{t}D_i
 \qquad(0\le i\le m-2). \tag{3}
$$
It is important that we need to estimate **sums** over links. A single
link can consume much more than its share of the page budget.

### A modification of the clique potential

We use [Ma and Yang, §4, especially Lemmas 4.3 and 4.4](https://arxiv.org/pdf/2612.22250#page=8)
for the ordinary clique potential. The modification below changes the
last penalty. The [static book calculation](static-books.md) motivates
the treatment of a pair of nonadjacent pages.

Take the fixed parameter $K=10(m+2)^2$ in their lemma and put
$p=L^{-2K^2}$, $q_j=p t^{3-j}$. Let $2\le r\le m$, $j=r+2$.
For $0<x\le q_j$ put
$$
 h=1+\log(p^{3(j-3)}q_3/x),\quad M=2x\sqrt h,\quad
 w=p^{-1}t^{\binom r2-1}x^{r+1}.
$$
Write $a_l$ for the number of ordered $l$-cliques in the current graph
$H$ and $P_r$ for the number of ordered $r$-cliques with two distinct
ordered common neighbors. Thus $P_r=\sum_C h_C(h_C-1)$, with no
adjacency requirement on the last pair. Set
$$
 \mathcal P(H,x)=M a_1-x^2 a_2-
 \sum_{l=3}^{r+1}p t^{\binom{l-1}2}x^l\frac{a_l}{l!}
 - w P_r .
$$
For $|H|\le t^K$ and $\alpha(H)\le t$, we claim
$$
 \mathcal P(H,x)\le (1+1/L)\alpha(H). \tag{4}
$$

At $x=q_j$, drop the last deduction. The result equals the expectation of
the ordinary potential of rank $j-1$ after retaining vertices independently
with probability $p^3$ and using argument $q_j/p^3$. This is exactly the
lower-rank calculation of Ma and Yang. Their ordinary lemma bounds the
expectation as required. At zero use continuity. In a smallest counterexample
maximize over $x$ and take an interior maximizer. Write $z_u$ for the
loss from deleting $u$ at fixed $x$ and $Q=\sqrt h/x$. Minimality gives
$0<z_u\le M-2x^2 d_u$, hence $d_u<Q$. Counting each penalty at all its
vertices and using the vanishing derivative gives
$$
 \sum z_u=a_1/Q-wP_r,\qquad \sum d_u z_u\le a_1-QwP_r. \tag{5}
$$
The last penalty has one fewer power of $x$ than vertices. Also
$M=O_K(x\sqrt L)$ since $a_1 M>1$ and $a_1\le t^K$ imply
$\log(1/x)=O_K(L)$.

Every edge now has fewer than $1/(xL^2)$ common neighbors. Indeed suppose
there are $u\ge1/(xL^2)\gg t^{r-1}$ common neighbors at an edge.
Within that set the same ratio argument (2) gives successive clique
ratios at least $u/(2t^i)$ through $i=r-2$. Extend the edge by an
ordered $(r-2)$-clique, then two distinct pages. By Cauchy on the page
counts the number of such configurations is at least
$$
 \Omega_r\left(\frac{u^{r-2}}{t^{\binom{r-2}2}}
 \frac{u^2}{t^{2(r-2)}}\right)
 =\Omega_r(u^r/t^{\binom r2-1}).
$$
For $r=2$ this just counts ordered distinct pages. At an endpoint their
weight is $\Omega_r(x/(p L^{2r}))>M$, impossible.

For a uniform pivot first delete its open neighborhood. The discrepancy
from summing individual costs is at most the sum of each penalty times
the number of pairs of its vertices removed. Each required edge is
removed together at fewer than $1/(xL^2)$ pivots. All penalty weights
times their respective numbers of vertices sum to at most $a_1M$
by positivity of the marginals. Thus these pairs cost only
$O_K(M/(xL^2))=O_K(L^{-3/2})$ on average. The one additional pair in
each marked configuration, namely its pages, has at most $Q$ common
neighbors even when nonadjacent. Its total average cost is at most
$QwP_r/a_1$, paid by (5). Deleting the pivot itself adds at most $M$.
The mean loss is at most $1+1/L$ for large $t$. Select a pivot achieving
this and use minimality on the remainder. This proves (4).

### Applying the potential at a common parameter

Fix $i\le m-2$ and put $r=m-i$, $U=D_{i+1}$, $x=\sqrt{rL}/U$,
$\pi=p^3$. Apply (4) in independent $\pi$-samples of every $i$-clique
link, at $x/\pi\le q_{r+2}$ for large $t$. Use $\alpha<t$ to bound
the sum of left side potentials by $(1+1/L)t A_i$ in expectation.
Here $h=rL+O_m(\log L)$, since $U$ is between constant multiples of
$t^r/L^m$ and $t^r$. Summing the vertex and edge terms gives
$$
 2x\sqrt h\, A_{i+1}-x^2 A_{i+2}
 =(rL+O_m(\log L)) A_{i+1}/U.
$$
For $3\le l\le r+1$ use
$A_{i+l}/A_{i+1}=O_m(t^{(l-1)r-\binom{l-1}2})$ by (2), allowing
constants depending on $b,c_0$. Each clique deduction divided by
$A_{i+1}$ is at most $O_m(p L^{(m+1)l} t^{-r})$. For the last deduction
the ordered prefix counts give at most
$$
 \frac{\pi}{p} t^{\binom r2-1} x^{r+1}\frac{W_m}{A_{i+1}}
 \le O_m\left(p^2 L^{(m+1)(r+1)} t^{-r}\right).
$$
Here $W_m\le O(t^2)A_m$ and the extra $\pi$ occurs because the two pages
are distinct. These are all $o(1/U)$. This gives (3).

## The two-root count

For each $(m-2)$-clique take its link $H$. For every ordered pair of
vertices $x,y$ of $H$, including repeats, put $J=H[N_H(x)\cap N_H(y)]$.
Write $h'=|J|$, $M'=2e(J)$. For every integer $j\ge1$,
$$
 2j h'\le M'+j(j+1)t.
$$
Indeed the slack equals
$$
 j(j+1)\left(t-\sum_{v\in J}\frac1{z_v}\right)
 +\sum_{v\in J}\frac{(z_v-j)(z_v-j-1)}{z_v},
 \qquad z_v=1+d_J(v).
$$
Use random-order independence and integrality. On summing, each vertex
of $J$ corresponds to one extra vertex in the prefix and two independent
choices in its new link. An oriented edge similarly contributes two
more prefix vertices. Therefore
$$
 2j W_{m-1}\le W_m+j(j+1)t W_{m-2}. \tag{6}
$$
In particular the first term of the slack measures how much the random
ordering falls short of $t$, and the second charges degrees outside
$\{j-1,j\}$.

### Bounding the number of root pairs

We need the additional inequality
$$
 W_{m-2}\le(1+o(1))\,\frac{t}{2L} A_m. \tag{7}
$$
For a link $H$ at this level write $u=|H|$, $E=2e(H)$, $Z$ for the sum
of squared codegrees on its oriented edges. Summing $u,E,Z$ gives
$A_{m-1},A_m,W_m$. If $u\le t^3/L^{m+3}$, the sum of $u^2$ on these
links is $o(tA_m/L)$ by the lower bound on $D_{m-1}$.
For larger links $u^2\le t(u+E)$ gives $u^2\le2tE$. Those with
$Z>t^2 L^2 E$ thus contribute $O(t A_m/L^3)$ in total.
On each remaining link $u/t-1\le E/u\le t(1+O(t L))$.
For the upper bound use (2) at the first vertex level within $H$
and $a_3/a_2\le\sqrt{Z/E}$. Now the calculation proving (3) applies
directly with $r=2$, $U=E/u$ and the looser $Z/E\le t^2L^2$.
Indeed $\log U=2L+O_m(\log L)$ and the factors $p,p^2$ absorb the
extra fixed powers of $L$. It gives $u^2\le(1+o(1))t E/(2L)$ uniformly.
This proves (7).

By Cauchy $W_{m-1}\ge A_m D_{m-1}$, and iterating (3) gives
$D_{m-1}\ge(1-o(1))m!\, n (L/t)^{m-1}$. Insert these and (7) in
(6), divide by $A_m t^2/L$, and minimize over fixed positive integers
$j$ to prove (1).

## Comparison and limitations

The minimizing integer satisfies $j(j-1)\le2b\le j(j+1)$.
The smooth estimate $h'^2\le t(h'+M')$ and Cauchy give the multiplier
$(1+\sqrt{1+8b})/4$. The integer estimate strictly improves this except
when $2b=j(j-1)$ for an integer $j$. At $b=1/2$ it changes the multiplier
from $(1+\sqrt5)/4$ to $3/4$. At that coefficient (6) forces almost all
vertex occurrences in $J$ to have degree zero or one. The total degree
on the higher-degree occurrences is negligible by the explicit slack.

### Counting only nonadjacent pages

Both (3) and (7) still hold under $W_m=O(t^2 A_m)$. In (7) the large
$Z$ contribution then becomes $O(t A_m/L^2)$, still negligible. Drop
all samples with equal or adjacent roots. The exact replacement for (6)
is
$$
 2j(W_{m-1}-A_m-A_{m+1})
 \le W_m-A_{m+1}-A_{m+2}
 +j(j+1)t(W_{m-2}-A_{m-1}-A_m).
$$
Indeed in a link, choosing two equal roots adds one vertex to the
prefix, and choosing adjacent distinct roots adds an ordered edge.
The first three terms on the right count exactly the ordered nonadjacent
page pairs. The subtraction on the left costs only $O_j(t A_m)$
by $D_m=O(t)$, negligible against $t^2 A_m/L$. This proves the stronger
form of (1). Conversely, at order $n\ge x t^{m+1}/(m!L^m)$ the number
of such pairs per ordered spine is at least
$$
 \left(\max_{j\ge1}\{2jx-j(j+1)/2\}-o(1)\right)t^2/L
$$
for any fixed $x>1/2$, under that looser moment bound.

## A different test at the ordinary clique scale

The pooled comparison (3) used only $W_m=O(t^2 A_m)$. Keep that weaker
assumption and suppose
$$
 A_{m+2}\le t^{1+\delta+o(1)} A_m,\qquad 0\le\delta<1.
$$
Then at positive order coefficient,
$$
 \boxed{\displaystyle
 \frac{A_{m+1}}{t A_m}
 \ge (1-\delta-o(1))\,m!\frac{n L^m}{t^{m+1}} .} \tag{8}
$$
Equivalently, if the mean page count is at most $a t$, the factorial
multiplier is at most $a/(1-\delta)+o(1)$. For ordinary $K_{m+2}$-free
graphs, take $\delta=0$ since $A_{m+2}=0$ and $h_C\le t-1$. For example
if one fifth of the $m$-cliques have at most $0.9t$ common neighbors,
the multiplier is at most $0.98$, giving $0.49$ at four. A second
consequence outside the clique-free setting is a supersaturation test.
If $W_m=O(t^2 A_m)$, $n\ge x t^{m+1}/(m!L^m)$ for fixed $x>0$, and
$A_{m+1}\le at A_m$ with fixed $0\le a<x$, then
$A_{m+2}/A_m\ge t^{2-a/x-o(1)}$. Indeed any fixed polynomial saving
from that power contradicts (8) at an intervening exponent.

To prove (8), use the ordinary rank-three potential of Ma and Yang on
the $(m-1)$-clique links. Put $U=D_m$, which lies between a constant
times $t/L^m$ and $O(t)$. Fix $\delta<\gamma<1$, set $\pi=t^{-\gamma}$
and $x=\sqrt{(1-\gamma)L}/U$. Sample each link with probability $\pi$
and use the parameter $x/\pi\le p$. At rank three the triangle
deduction has weight $p^{-1}(x/\pi)^2$ per unordered triangle.
Summing and taking expectations gives
$$
 (1+1/L)t A_{m-1}\ge
 2x\sqrt{1+\log(p\pi/x)} A_m-x^2 A_{m+1}
 -\frac{\pi x^2}{6p} A_{m+2}.
$$
The last term is $o(A_m/U)$ because $\gamma>\delta$.
Therefore $D_m\ge(1-\gamma-o(1))L D_{m-1}/t$. Apply (3) and let
$\gamma$ decrease to $\delta$. For a clique-free graph the linear
conclusion also follows by combining the preceding-row density bounds
with the triangle-free estimate in the final links.

At the ordinary $K_{m+2}$ ceiling nearly every $m$-clique has about $t$
common neighbors by [tightness down the links](uniform-links.md).
The normalized second moment in (1) then grows like $L$. The new
calculation applies at a different scale. In particular a $K_4$-free
graph with this small RMS codegree already has vanishing coefficient
at the four-clique scale by (8) and Cauchy. Thus the illustrated gain
for books does not improve ordinary
$R(4,t)$ or $R(5,t)$.

## Checks

diagnostics `roundpages1216a` and `roundpages1216b`.
The checker checked
108 graph and rank combinations, 6,020 ordered configurations (2,924
with nonadjacent pages) and 9,296 root samples. It tests prefix counts,
overlap charges, the exact integer slack, and the powers of $t$ in the
penalty estimates. The asymptotic arguments, including (8), are on paper.

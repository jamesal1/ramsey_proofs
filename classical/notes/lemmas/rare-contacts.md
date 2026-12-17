# A simultaneous test inside and outside one link

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 16 December 2026. This is a necessary condition for the
half coefficient.
It uses the portfolio's draft stability and deletion estimates. It has
not been independently reviewed or checked in Lean.

## Statement

Suppose $G$ is $K_4$-free, $\alpha(G)<t$, $L=\log t$, $q=L/t$,
$U=t^2/L$ and $n\sim t^3/(2L^2)$. Choose a uniform vertex $x$ and
let $H=G[N(x)]$. Sample an independent set $I$ in $H$ with probabilities
proportional to $\lambda^{|I|}$, where $\lambda=t^{s-1}$. Mark each member
independently with probability $1-r$, forming $J$. Fix
$$
 0<s<1/2,\qquad 0\le r<1,\qquad
 h=2s(1-r),\qquad 2h+2s<1 .
$$
With probability tending to one, $|I|\sim st$, $|J|\sim ht/2$ and
there exists a set $B$ outside $H\cup\{x\}$ such that
$$
\begin{aligned}
 |B|&=t^{3-h+o(1)},\qquad E(B,J)=\varnothing,\\
 |N(y)\cap I|&=(2rs+o(1))L\quad(y\in B),\\
 2e(B)/|B|^2&\sim 2q,\qquad
 \alpha(G[B])=(1-h/2+o(1))t. \tag{1}
\end{aligned}
$$
For $r=0$ all contact counts are exactly zero. Almost every edge of
$B$ still has $(1+o(1))t$ common neighbors **in the parent**. More
generally, any exceptional vertex and edge sets specified given $x$
before sampling and negligible on average remain negligible as
fractions of the vertices and edges of $B$, respectively.
Every subset $C\subseteq B$ of fixed positive relative size has
$2e(C)/|C|^2\ge(2-o(1))q$.

In particular take $s=1/8$, $r=0$. In the link the available set
$A=V(H)\setminus N_H[I]$ has size $(1/8+o(1))t^{15/8}$.
After removing a negligible fraction it has density $\sim q$ and
independence number $\sim 7t/8$ by [the link calculation](tilted-counts.md#what-is-left-after-sampling).
Indeed its identities give $\lambda|A|=|I|+o(t)$ in probability
and at most $o(t/\lambda)$ vertices above degree
$(sL+\sqrt L)/\lambda$ with high probability. With
$\alpha(A)\le t-|I|$, the triangle-free independence bound forces
the remaining mean degree to match this ceiling to first order.
Outside, (1) gives a set of size $t^{11/4+o(1)}$ of twice that
density and the same independence number to first order. In fact
every $y\in B$ has
$$
 |N(y)\cap A|=(1/4+o(1))t^{7/8}L. \tag{2}
$$
Here (2) uses $A$ before trimming. It does not assert that *all*
outside vertices missing $I$ belong to $B$.

## Cost of exposing several sets of contacts

Write $S_y=N(y)\cap H$, $K_y=|I\cap S_y|$ and
$$
 A_y=\{v\in S_y:N_H(v)\cap(I\setminus S_y)=\varnothing\}.
$$
Given $I\setminus S_y$, the law inside is the hard-core law on
$A_y$. Write $Z(D,z)$ for the independence polynomial on $H[D]$.
The inverse conditional probability weight
$$
 W_y=\mathbf1_{\{S_y\cap J=\varnothing\}}
             \frac{Z(A_y,\lambda)}{Z(A_y,r\lambda)}
$$
has mean one. Under this weight the outside law is unchanged and
the inside activity is $r\lambda$. This includes $r=0$.

For $k$ tests let $D$ be the union of their $S_y$,
$b=\sum |S_y|-|D|$, $a=\lambda^2 e_H(D)<1$. Then
$$
 \mathbb E\prod_y W_y\le (1+\lambda)^b(1-a)^{-k-1}. \tag{3}
$$
Indeed for every $F\subseteq D$ and $0\le z\le\lambda$,
$(1-a)(1+z)^{|F|}\le Z(F,z)\le(1+z)^{|F|}$ by the union bound
on edges for independent Bernoulli choices of probability $z/(1+z)$.
Expose $I$ outside $D$, leaving a set $D'$ available in $D$.
Each $A_y$ lies inside $D'\cap S_y$, so the product of the
partition ratios is at most
$(1-a)^{-k}((1+\lambda)/(1+r\lambda))^{|D'|+b}$.
The conditional probability of no mark in $D$ is
$Z(D',r\lambda)/Z(D',\lambda)$. This proves (3) without
assuming disjointness or independence between the tests.

## Four-cycles on actual edges

Write $c_{uv}=|N(u)\cap N(v)|$ including $u=v$. In this paragraph
all pairs and edges are ordered. The common neighborhood $F$ satisfies
$|F|^2\le t(|F|+2e(F))$ by the greedy independence bound. Hence
$$
 \sum_{u,v}c_{uv}^2\le
 t\left(\sum_v d_v^2+\sum_{uv\in E}c_{uv}^2\right)
 =O(t^8). \tag{4}
$$
The equality of the edge terms after summing follows by choosing the
edge in $F$ first. We used $\Delta=O(U)$ and $c_{uv}<t$ on edges.
For $e^\to$ counting ordered incidences, this gives
$$
 \sum_x\sum_{yz\in E} e_H^\to(S_y,S_z)
 \le t\sum_{u,v} c_{uv}^2 .
$$
Indeed each closed walk $yuvzy$ allows at most $t$ choices of
$x$ adjacent to $u,v$. This counts repeated vertices too.
For intersections, $\sum_{z\sim y}|S_y\cap S_z|\le t|S_y|$.
Also $\sum_y |S_y|\le |H|\Delta$ and
$\sum_y e_H(S_y)\le t e(H)$.

Consequently for a uniform root and a uniform oriented edge $yz$,
the mean intersection is $t^{o(1)}$ or smaller and the mean
edge count in $S_y\cup S_z$ is at most $t^{1+o(1)}$.
Here $2e(G)\sim nU$ by [link stability](uniform-links.md#tightness-in-every-preceding-row).
The same estimates hold for independent uniform vertices $y,z$,
using $|H|\Delta^2/n^2$ and $2e(H)\Delta^2/n^2$ for the two
cross terms. They hold for each pair in a uniform triangle as well,
since almost every edge has $(1+o(1))t$ completions and none has more
than $t$. Thus for a pair or a triangle the event
$$
 \lambda b+\lambda^2 e_H(D)>1/L
$$
has probability at most $t^{-1+2s+o(1)}$. On its complement (3)
is at most $1+o(1)$. Averaging over the root here is essential.

## Keeping the typical values under the new law

A typical link has order $\sim U$, $\alpha(H)\sim t$. By the
[independent set counts](independent-counts.md#main-consequence),
the log weight of size $ut$ divided by $tL$ is at most
$su-u^2/2+o(1)$ uniformly, with equality to leading order at a size
$\sim st$. The strict maximum gives $|I|/t\to s$ in probability.
The [uniform contact estimate](uniform-links.md#statements) in $G$
gives $K_y/L\to 2s$ in probability for a uniform test vertex.
Also $\lambda^2 e_H(S_y)=o(1)$ in probability by the preceding counts.

Given the exterior, $K_y$ has a binomial law with parameters
$|A_y|,\lambda/(1+\lambda)$ conditioned to avoid edges, an event
of probability $1-o(1)$ on typical rows. Thus
$\lambda|A_y|/L\to 2s$ in probability. Indeed whenever the mean
differs from $2sL$ by a fixed fraction of $L$, binomial concentration
makes the probability of the narrower typical interval tend to zero.
The same exterior estimate holds under $W_y$. Under that law
$K_y/L\to 2rs$ by the same reasoning and the log partition ratio
divided by $L$ tends to $h$. For $r=0$, $A_y=N(y)\cap A$ on
the event of no contacts, proving the degree assertion in (2).

Set $w_y=W_y$ on these typical rows with $\lambda^2e_H(S_y)\le1/L$
and zero otherwise, also zero on $H\cup\{x\}$. Use deterministic tolerances tending to zero
sufficiently slowly and an upper cutoff $P=t^{h+o(1)}$ on $W_y$.
Then $\sum_y\mathbb E w_y\sim n$, with each conditional mean
given the root at most one. For a group of $k$ vertices the bound
on any exceptional tuple is $P^{k-1}$ in conditional expectation
by keeping one weight. Since $2h+2s<1$, (3) and (4) imply
$$
 \mathbb E(\sum_y w_y)^2\le(1+o(1))n^2,\quad
 \mathbb E\sum_{yz\in E}w_yw_z\le(1+o(1))nU,\quad
 \mathbb E\sum_{\triangle}w_yw_zw_v=O(nUt).
$$
The same edge argument on any prescribed negligible family gives
$o(nU)$.

## The density is forced

Include vertices independently conditional on the marks and $I$
with probabilities $w_y/P$. The resulting set $B$ has size
$(1+o(1))n/P$ in probability by the second moment, expected
twice-edge count at most $(1+o(1))nU/P^2$ and expected triangle
count $O(nUt/P^3)$. With high probability its triangle count
is at most $LnUt/P^3$ and it has negligible exceptional vertex
and edge counts on the respective scales.

Now any $C\subseteq B$ of order at least $\epsilon n/P$ for fixed
$\epsilon>0$ has $\alpha(C)\le t-|J|$. If it had density below
$(2-\delta)q$ for fixed $0<\delta<2$, take
$D_0=(2-\delta)q|C|=t^{2-h+o(1)}$. Its triangle count divided by
$|C|D_0^2$ is at most $t^{-1+o(1)}$ and the edge codegree cap is
$t$. In [the two-input estimate (3)](discard-contacts.md#two-inputs-to-deletion)
the exponents are $(1-h)/(2-h)$ and $1/(2-h)$, adding to one.
Thus
$$
 \alpha(C)\ge ((2-h)/(2-\delta)-o(1))t
 > t-|J|,
$$
a contradiction for typical $J$. This proves the simultaneous
lower density statement. Applying it to $B$ and comparing with
the expectation upper bound forces $2e(B)/(nU/P^2)\to1$ in
probability by nonnegativity. Applying the same independence
estimate at this density gives (1). Removing the auxiliary
sampling coins leaves the stated existence result.

## What almost every original edge sees

The following strengthening uses the same $I$ for all edges. For a
uniform edge $uv$ of the **original graph**, put $F=N(u)\cap N(v)$.
With probability tending to one,
$$
 |F\cap B|=(1+o(1))\, t|B|/n . \tag{5}
$$
In particular this is a statement on almost all original edges for
typical samples, even though $|B|/n$ tends to zero polynomially.

Here is a general proof. Suppose $|B|=t^{3-h+o(1)}$, $0<h<1$,
and $e(B)=O(q|B|^2)$. For almost all vertices $u$ we have
$|B_u|=|N(u)\cap B|\sim 2q|B|$. Otherwise a positive fraction of
the vertices forms a set $T$ witnessing a one-sided discrepancy
by a fixed proportion. A positive fraction of $B$ must then have
a one-sided discrepancy into $T$ by a fixed proportion, since
$\Delta=O(qn)$. This latter set contains an independent set of
order $\Omega(t)$ by [discard deletion (1)](discard-deletion.md#statement)
at degree ceiling $Kq|B|=t^{2-h+o(1)}$ for sufficiently large fixed
$K$, with edge cap $t$ and exponent $(1-h)/(2-h)>0$.
Summing contacts of this independent set over $T$ contradicts
[uniform contacts](uniform-links.md#statements).

Also $\sum_u e(B_u)\le t e(B)=O(nq(2q|B|)^2)$.
Consequently outside an arbitrarily small fixed exceptional
fraction of roots we have $e(B_u)=O(q|B_u|^2)$, allowing the
constant to depend on that fraction. In the full triangle-free
link of such a typical root, $|B_u|=t^{2-h+o(1)}$. Apply the
[same contact argument in a link](anchor-groups.md#a-general-obstruction-in-a-triangle-free-link)
to $B_u$, testing the two sets of vertices of high and low
degree into $B_u$. It gives $|N(v)\cap B_u|\sim q|B_u|$ for
almost every $v\sim u$. The maximum degree bound in the parent
allows the exceptional fraction of roots to tend to zero also
under edge sampling. Now $2q^2\sim t/n$, proving (5).
This argument is uniform over $B$, including sample-dependent sets.

### A contact count on one common neighborhood

There is a wider range for the contact counts alone. For
$0<s<1/2$ take fixed $0\le r<1$ and put
$$
 D_r=2s(1-r+r\log r),\qquad 0\log 0=0 .
$$
Suppose $D_r+2s<1$. With high probability over $x,I$, for almost
every original edge,
$$
 \#\{y\in F\setminus(H\cup\{x\}):
       K_y=(2rs+o(1))L,\quad
       \lambda |A_y|=(2s+o(1))L,\quad
       \lambda^2 e_H(S_y)\le 1/L\}
   =t^{1-D_r+o(1)}. \tag{6}
$$
Use deterministic windows tending to zero slowly enough for the
truncation above, with $K_y=0$ required at $r=0$. The same statement
holds simultaneously for any fixed finite list of $r$'s. These are
the lower-tail exponents of a Poisson variable of mean $2sL$.
The two extra tests in (6) matter for the upper bound.

For the upper bound average $W_y$ over the marks given $I$.
On each row in (6) the result is
$r^{K_y}Z(A_y,\lambda)/Z(A_y,r\lambda)=t^{D_r+o(1)}$.
Its unconditional mean is one for every row given the root.
Summing over $F$ and applying Markov gives the upper exponent.
For the lower bound use the averaged weight just computed, truncated
to the rows in (6) outside $H\cup\{x\}$. As before its mean for a
uniform vertex tends to one, and now its maximum is bounded by
$P'=t^{D_r+o(1)}$. For a pair, the product of the two averaged
weights is at most the conditional average of the product of the
original weights, since $r^{K_y+K_z}\le r^{|I\cap(S_y\cup S_z)|}$.
Thus the pair estimates stay valid. The exceptional pairs cost
at most $P't^{-1+2s+o(1)}=o(1)$ on average under both pair laws.
Sampling with these truncated weights divided by $P'$ produces
a set $B'$ of order $\sim n/P'$ in probability with expected
twice-edge count at most $(1+o(1))nU/(P')^2$. No triangle estimate
is required. Outside an arbitrarily small fixed probability the
density is $O(q)$ by Markov. Apply (5) with $h$ replaced by $D_r$
and then let the exceptional probability tend to zero. Almost every
edge sees $t^{1-D_r+o(1)}$ members of $B'$, all qualifying for (6).
This proves the lower bound after forgetting the sampling coins.

For instance with $s=1/8$ almost every saturated common neighborhood
must have at least $t^{3/4-o(1)}$ points missing $I$ altogether.
With $r=1/2$ it must also have at least
$t^{(7+\log 2)/8-o(1)}$ points with about $L/8$ contacts.
The zero-contact conclusion alone works for every fixed $s<1/4$,
giving $t^{1-2s-o(1)}$ points.
A fixed polynomial deficit in either count on a positive fraction
of the edges for a nonvanishing probability of samples excludes the
half coefficient in that family.

### Edges with both ends in the sample

For almost all edges **of** $B$, the number of common neighbors
inside $B$ is $t^{1-h+o(1)}$. The upper exponent follows from the
triangle bound. For the lower one fix $0<\epsilon<1-h$.
For each $u\in B$ take the vertices $v\in N_B(u)$ of degree below
$t^{1-h-\epsilon}$ inside $N_B(u)$. This set has size at most
$t(1+t^{1-h-\epsilon})$ by the greedy bound. Summing over $u$
and dividing by $2e(B)\sim 2q|B|^2$ gives a vanishing fraction.
This controls the exponent, leaving the leading factor undetermined.

## A comparison and the remaining obstruction

For a prescribed saturated edge let $F$ be its common neighborhood.
Almost every outside vertex has $(2+o(1))L$ contacts with $F$ by
uniformity. For a uniform sample of $\lfloor st\rfloor$ members
of $F$, the probability of missing such a vertex is
$t^{2\log(1-s)+o(1)}$ by the hypergeometric product. This is
polynomially smaller than $t^{-2s}$. At $s=1/8$ the exponent
of the expected number missed among these typical vertices is
about $2.733$, compared with $2.75$ in (1). Exceptional vertices
can dominate that sample. The two sampling laws need not agree.

The leading terms in (1) add to exactly $t$. A fixed downward
density deviation on a positive fraction of the sampled vertices
would exclude the ceiling. Saturation alone has not forced one.
The common neighbors counted on a surviving edge can mostly lie
outside $B$, so the original codegree cannot be used as a lower
bound on its codegree in $B$.

Exact rational checks
on the complete tripartite graph with three vertices per part,
the join of a pentagon and an independent four-set, the complement
of a seven-cycle and the icosahedron passed 294 joint tests and
the four-cycle checks (priority-one job `rarecontacts1216a`).
These test finite identities only.

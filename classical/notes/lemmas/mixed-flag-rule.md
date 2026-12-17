# Mixed projective tests and the cost of clique exclusion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · [Problem and comparison](../targets/growing-flags.md#changing-the-adjacency-rule).
Mathematical draft. All logs are natural. Use the nonincident test of
[Bradač, §2.4](https://arxiv.org/pdf/2605.28793#page=8).
The earlier overlay used several incident tests
in fixed dimension. Here we keep track of mixed cliques in growing
dimension.

## Rule and conclusions

Let $q$ be a prime power, $d$ the projective dimension and $N=q^d$.
Each vertex $i$ carries $l$ pairs $(a_{ih},b_{ih})$ of a projective
point and dual point in dimension $d$, with $b_{ih}(a_{ih})\ne0$.
For $i<j$ make the edge eligible when
$$
 b_{jh}(a_{ih})=0\quad\text{for at least one }h\in[l].
$$
Keep eligible edges independently with probability $p$. In the random
model draw the pairs independently and uniformly subject to their own
nonincidence. The graph is simple and uses one common order.

For $q,d\to\infty$ the following hold.

* With $l=2$ and $p=1$, **every** list has $\omega\le(d+1)^2$.
  With high probability $\alpha\le Cqd\log q$.
* With $l=\lfloor\sqrt q\rfloor$ and $p=1/l$, with high probability
  $\alpha\le Cqd\log q$ and $\omega=(2+o(1))d$.
  In particular for each fixed $\epsilon>0$, $d=\lfloor k/(2+\epsilon)\rfloor$
  gives a $K_k$-free example for sufficiently large $k,q$.
* As an intermediate choice, $l=2$, $p=1/2$ gives the same
  independence bound and $\omega=O(d\sqrt{\log q})$ with high
  probability, in addition to the deterministic tensor bound.

Here $C$ is absolute. At polynomially related $q,d$, a single
ordered list at the same order has independence at least
$cqd\log q\log\log q$ by the [nested subspace argument](growing-flag-obstruction.md).
Thus the change really removes that obstruction at the **same**
dimension and field. A common trace in one layer no longer controls
the other tests. The linear clique cost in the second result is
still too large to match the factorial benchmark.

## The deterministic certificate

Represent each point and form by a nonzero vector. On a clique the
matrix of pairings between $\bigotimes_h a_{ih}$ and
$\bigotimes_h b_{jh}$ is triangular with nonzero diagonal. Its rank
is the clique size and at most $(d+1)^l$. This works after any thinning.
For the unthinned rule the universal bound is sharp whenever there
are enough positions. Take all words in $[d+1]^l$ and in each coordinate
use the indicated basis vector and its dual. Distinct words have
a coordinate with zero cross pairing. Thus using only this argument
to exclude $K_k$ for two layers requires $(d+1)^2<k$.

## A variance estimate for several layers

Write $Q=(q^{d+1}-1)/(q-1)$ and $\rho=(Q-1)/(qQ)$.
For $s$ independent coordinates let $Z(a,b)$ indicate a hit in
at least one coordinate, with $a,b$ independently uniform. Put
$\mu_s=1-(1-\rho)^s$. For every function $0\le w(b)\le1$ of mean
$W$,
$$
 \mathbb E_a \left(\mathbb E_b Z(a,b)w(b)-\mu_s W\right)^2
 \le q^{-d-1}W. \tag{1}
$$
Indeed the one-coordinate incidence operator with uniform averaging
has nonconstant singular values $q^{(d-1)/2}/Q$ by multiplying its
incidence matrix by its transpose. The no-hit operator is the tensor
power of the complement, so on nonconstants its norm is at most
$q^{(d-1)/2}/Q$. Subtracting from the constant kernel preserves
that bound, and $\mathbb E w^2\le W$.

For $s\le\sqrt q$ the density of the joint law of a vertex's two
labels relative to independent uniform marginals is at most
$(1-\rho)^{-s}\le2$ eventually. We use this only for a single step
conditional on earlier vertices.

## Independence after thinning

The following proof works for $2\le l\le\sqrt q$ and $p\ge1/l$.
Fix $t=\lceil Cqd\log q\rceil$ positions, ignoring the trivial case
$t>N$. Split the layers into two batches of sizes $s\ge l/3$.
Let $E_1,E_2$ count eligible pairs in the respective batches.
The probability of independence conditional on the labels is at most
$\exp(-(E_1+E_2)/(2l))$, since the union has at least their average
size. The two expectations factor.

In one batch expose vertices in time order, keeping weights
$$
 w(b)=\exp\left(-\frac1{2l}\sum_{i\text{ exposed}} Z(a_i,b)\right).
$$
Write $W=\mathbb E_b w(b)$, initially one. At each step the weight
$w(b_i)$ before the update pays for the incoming edges at that step.
Their product is $\exp(-E_j/(2l))$ for batch $j$.
Call a step good if $W\ge q^{-3d/4}$ and
$\mathbb E_b Z(a_i,b)w(b)\ge \mu_s W/2$.
Every good step reduces $W$ by a fraction at least $1/(100q)$
since $1-e^{-1/(2l)}\ge1/(4l)$ and $\mu_s\ge l/(12q)$
for large $q$. At most $100qd\log q$ steps are good.

At all other steps the conditional expectation of the payment
times the indicator of a nongood step is bounded as follows.
For $W<q^{-3d/4}$ it is $W$. Otherwise (1) and the density bound
give at most
$$
 2 W\frac{4q^{-d-1}}{\mu_s^2 W}\le 1152 q^{1-d}.
$$
Both bounds are at most $q^{-3d/4}$ eventually. Take $C=2000$.
Summing over the possible masks of good steps, with payment at most
one there, gives an expectation at most
$2^t q^{-(3d/4)(.95t)}$ per batch. Squaring this beats the at most
$q^{dt}$ choices of positions. In particular this argument does not
assume that the sets of eligible edges in different layers are disjoint.

## Upper bound on mixed cliques

For a fixed ordered set of $m$ vertices expose their labels in order.
Keep the set of dual tuples hit by **every** exposed point tuple,
of uniform mass $W$ starting at one. At the next step the new dual
tuple must lie in that set. Put $z=(l+1)/q$ and call a step regular
if the new mass is at most $zW$. If $W>0$, (1) with the set indicator,
$z-\mu_l\ge 1/q$ and the density bound give
$$
 \Pr(\text{eligible extension and irregular}\mid\text{past})
 \le 2 W q^{-d-1}q^2/W=2q^{1-d}.
$$
If $W=0$ no extension is possible. A regular eligible step after
$j$ regular steps costs at most $z^j$ in probability.
Thus with $a=\log(1/z)$, $B=(d-1)\log q-\log2$, the expected
number of $m$-cliques is at most
$$
 N^m 2^m p^{\binom m2}\max_{0\le g\le m}
 \exp\{-B(m-g)-a\tbinom g2\}. \tag{2}
$$
The log of (2) is at most
$$
 m(\log q+2\log2)+\frac{(B+a/2)^2}{2a}
 -\binom m2\log(1/p).
$$
For $l=\lfloor\sqrt q\rfloor$, $p=1/l$, $m=\lceil(2+\epsilon)d\rceil$,
division by $d^2\log q$ gives at most $1-(2+\epsilon)^2/4+o(1)<0$.
For $l=2$, $p=1/2$, use $m=\lceil 3d\sqrt{\log q}\rceil$.

## Mixed cliques really reach twice the dimension

In fact for **any** $64\le l\le\sqrt q$ and $p\ge1/l$, with high
probability there is a clique of size $m=\lfloor(2-\epsilon)d\rfloor$
for each fixed $0<\epsilon<1$. We count certificates, so a pair with
several hits is allowed to contribute in several ways.

**Probability of a bounded list of tests.** Consider the union of at
most two proposed certificates on at most $2m$ vertices. Each test
specifies a layer on an ordered pair, and duplicates are counted
once. Suppose at every vertex in every layer both the incoming and
outgoing counts are at most $D=\lfloor d/4\rfloor$. If there are
$e$ tests the probability all their incidences hold is
$$
 (1+o(1))q^{-e}, \tag{3}
$$
uniformly for these lists with $e\le2\binom m2$.

Expose the independent point vectors, using uniform nonzero
representatives. For each receiving vertex and layer let $h$ be the
incoming count and $r$ the rank of those $h$ vectors. Its dual must
annihilate their span. Normalize the form to be one on its own point.
The probability is zero if that point lies in the span, and $q^{-r}$
otherwise. Given the point vectors these events are independent across
receivers and layers. With probability $1-o(1)$ every nonempty list
is independent together with its own point, by a union bound over
$O(d^2)$ lists and sequential sampling. This gives the lower estimate.

For the upper estimate bound the expectation of the product of
$f=q^{h-r}$ over the nonempty lists. Each independent point variable
appears in at most $D$ functions. Thus the product expectation is at
most $\prod(\mathbb E f^D)^{1/D}$, by integrating one independent
variable at a time using Hölder, padding with constants if needed.
While exposing one list each next vector has conditional probability
at most $2q^{h-d-1}$ to lie in the preceding span. Hence
$$
 \mathbb E f^D\le (1+2q^{h-d-1+D})^h
 \le (1+2q^{-d/2})^h.
$$
The product costs $1+o(1)$, proving (3).

**Balanced assignments.** On each $m$-set assign one layer to each
of the $E=\binom m2$ pairs. Keep assignments in which the count at
each vertex in each layer, summing both directions, is at most
$\lfloor d/8\rfloor$. A $1-o(1)$ fraction qualify. Indeed the
chance of a violation under uniform assignments is at most
$m l\binom{m-1}{h}l^{-h}$ for $h=\lfloor d/8\rfloor+1$, which
tends to zero even at $l=64$ and decreases with $l$.
Two such assignments combined satisfy the hypotheses of (3).

Let $X$ count qualifying assignments with all specified hits and all
edge coins successful. By (3),
$\mathbb E X=(1+o(1))\binom Nm l^E p^E q^{-E}$.
For two sets sharing $j$ positions write $J=\binom j2$. Their joint
coin cost relative to the product is $p^{-J}$. Each common edge on
which the layers agree saves a factor $q$ in (3). To upper bound
the sum of these factors over qualifying assignments we can sum over
all assignments. Under the unrestricted choice the number of agreements
is binomial with parameters $J,1/l$. Thus
$$
 \frac{\mathbb E X^2}{(\mathbb E X)^2}
 \le (1+o(1))\sum_{j=0}^m
 \Pr(|S\cap T|=j)
 \left(\frac{1+(q-1)/l}{p}\right)^{\binom j2}
$$
for independent uniform $m$-sets $S,T$. Only the combinatorial sum
was enlarged here. We do not apply (3) to unrestricted assignments.
The base is at most $q+l-1\le 2q$. For $j\ge2$ use
$\Pr(|S\cap T|=j)\le(m^2/N)^j$. The terms are bounded by
$[m^2(2q)^{(m-1)/2}/N]^j$ with bracket tending to zero since
$m\le(2-\epsilon)d$. Hence the ratio tends to one and $X>0$ with
high probability.

This proves the claimed linear lower endpoint. It is a property of
the random model, not a universal lower bound on clique number for
all choices of labels.

## Why a small number of layers cannot repair the ratio

The preceding second moment needed many layers. There is a different
source of large cliques already with two. For any $l\ge2$ and
$0<p\le1$, write $a=\log(1/p)$ and suppose $a=o(\log q)$.
With high probability
$$
 \omega\ge c d\min\{\sqrt d,\sqrt{\log q/a}\}, \tag{4}
$$
using infinity when $p=1$. Hence the two-layer unthinned graph
typically has cliques of size $\Omega(d^{3/2})$. With $p=1/2$ and
$\log q=O(d)$ the bound $O(d\sqrt{\log q})$ above has the right
order. Together with the balanced certificates this excludes an
asymptotic clique cap $(1+o(1))d$ throughout $2\le l\le\sqrt q$,
$p\ge1/l$ for the independent model.

**Proof.** Take $s=\lfloor\min(\sqrt d,\sqrt{\log q/a})/10\rfloor$.
Build $\lfloor d/2\rfloor$ groups of $s$ vertices in order.
Give each slot in each group its own consecutive block of
$n=\lfloor N/(ds)\rfloor$ fresh positions. After $j$ groups the
first-layer points span a vector space $W$ of dimension $j$.
To add the next group require its first-layer forms to annihilate
$W$ and all its first-layer points to project to the same projective
point $u$ modulo $W$. This raises the dimension by exactly one.
All cross edges to the earlier groups are eligible. Use layer two
inside a group.

In each new block assign a label $u$ to a position if it satisfies
the first-layer test and all its coins to the $js$ chosen positions
succeed. Each specified label has probability
$$
 \pi=\frac{q^j}{Q}q^{-j}p^{js}=p^{js}/Q.
$$
There are $q^j$ point lifts and for each lift the normalized form
annihilates $W$ with probability $q^{-j}$. These trials are independent
over the fresh positions conditional on the prior choices.
There are at least $q^{d-j}$ labels. A label occurs in every one of
the $s$ blocks with probability at least $(n\pi/2)^s$, since
$n\pi\le1$. Two distinct labels have nonpositive covariance for
these occurrence events, first within a block by
$(1-2\pi)^n\le(1-\pi)^{2n}$ and then by independence across blocks.
Thus the count has variance at most its mean $M$, where
$$
 M\ge q^{d-j}(p^{js}/(8ds))^s\ge q^{.4d}
$$
eventually. Indeed $jas^2\le d\log q/200$ and
$s\log(8ds)=o(d\log q)$.

Except with probability at most $4/M$ there are $M/2$ or more
candidate labels. Choose the first occurrence per slot for each.
These groups are disjoint, and the second-layer labels and internal
coins are still fresh. Each has probability at least
$\tfrac12(p/q)^{\binom s2}$ of completing a clique by (3) applied
to its single layer. The trials are independent across groups, and
$\binom s2(\log q+a)\le .01d\log q$ eventually. The probability
that all fail is at most $\exp(-q^{.3d})$. Sum the conditional
failure bounds over the stages. This proves (4).

## A deterministic limitation on rules that only see forward hits

The tensor example for a union has a more general version. Let the
decision for $i<j$ be any fixed Boolean function of the hit set
$\{h:b_{jh}(a_{ih})=0\}$, with no edge coins. Write $\mathcal A$
for the family of accepted sets. The proof below assumes unrestricted
nonincident labels and a single decision function for all pairs.
It allows nonmonotone functions, for instance exactly one hit.

* If some layer belongs to every accepted set, the graph is a
  subgraph of a single list. The nested subspace obstruction applies.
* If $r$ accepted sets $S_1,\ldots,S_r$ have empty intersection, for
  **bounded** $r$ the rule admits lists with $\omega/d\to\infty$
  as $q,d\to\infty$. Thus no deterministic clique cap linear in $d$
  can hold for every labeling. If the empty set itself is accepted,
  repeat a single label to make a complete graph.

In particular these alternatives cover every fixed layer count.
They also cover $l\le\sqrt q$ whenever the edge probability under
independent uniform labels is at least $c/q$ with fixed $c>0$.
Indeed the chance of three or more hits is at most
$\binom l3 q^{-3}=o(1/q)$, so some accepted set has size at most two.
If there is no common layer, pick an accepted set omitting each of
its members. At most three sets now have empty intersection.

**Proof by prescribed first differences.** Assume $r\ge2$. Choose
an integer $s\to\infty$ sufficiently slowly that
$(1+s^2)^{r+1}<q$ and $s^{r-1}=o(d)$. Put
$B=\lfloor(d+1)/s^{r-1}\rfloor-2r$. Use $s^r B$ vertices labeled by
words in $[s]^r\times[B]$. The desired hit set between two words is
$S_i$ for their first different coordinate $i\le r$, and $S_1$ for
a first difference at the last coordinate. We prescribe this in
both directions.

For each layer $h$ construct a matrix with diagonal one whose zeros
are exactly these prescribed hits for $h$. Start at the last
coordinate with $I_B$ if $h\in S_1$, otherwise the all-ones matrix.
Prepend coordinates $i=r,r-1,\ldots,1$ to the suffix matrix $M$.

* For $h\in S_i$ take the block diagonal matrix with $s$ copies of
  $M$. This multiplies rank by $s$.
* For $h\notin S_i$ choose distinct field elements $x_1,\ldots,x_s$.
  In block $(u,v)$ put $M+\lambda(x_u-x_v)\mathbf1\mathbf1^\top$.
  This preserves the diagonal blocks and adds at most two to the
  rank of the repeated matrix. Choose $\lambda$ avoiding every
  $-z/(x_u-x_v)$ for an entry value $z$ of $M$ and $u\ne v$.
  All off-diagonal blocks then have no zeros. There are enough field
  elements since the initial number of values is at most two and each
  step multiplies it by at most $1+s^2$ (at a diagonal step one
  may add zero). In particular the number forbidden at the last
  step is at most $2(1+s^2)^{r-1}s(s-1)<q$.

Each layer misses at least one of the $r$ sets. Its final rank is
therefore at most $(B+2r)s^{r-1}\le d+1$. A rank factorization over
$\mathbb F_q$ gives point rows and form columns, padded by zeros to
dimension $d+1$. Diagonal one ensures valid nonincident pairs. Every
distinct pair of words is joined, giving a clique of order
$s^rB\sim sd$. Pad to $N=q^d$ positions arbitrarily.

This argument is a worst-case test. It does not assert that the large
prescribed configuration typically occurs. The earlier probabilistic
bounds are needed for that separate question.

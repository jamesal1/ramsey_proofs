# A fixed graph of extra edges on a random ordered list

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

[Lower-bound target](../targets/growing-flags.md#an-independent-graph-added-to-a-primary-list) · [Mixed layers](mixed-flag-rule.md) · [Sparse edits](growing-flag-obstruction.md#sparse-edits-at-the-proposed-scale)

**Mathematical draft.** Let $k,r=t/k\to\infty$, $b=r/\log r$,
$q\asymp b$ a prime power, $d=(1+o(1))k$ and
$N=t b^{k-2}\exp(O(k))$. Draw iid uniform nonincident pairs
$(a_i,H_i)$ in projective dimension $d$ over the field of size $q$.
A forward edge has $i<j$ and $a_i\in H_j$. Keep these edges with
independent probability $p=q^{-o(1)}$, including $p=1$.
Add **any** graph $J$ independent of the labels and thinning.
Its edges may be mutually dependent. Then with probability tending
to one the union contains a $K_k$ or an independent $t$-set.

This rules out arbitrary predetermined overlay graphs at the target
scale, including random overlays with correlated edges independent
of the primary stream. It permits a general choice of the second
graph in place of an iid second layer. It does not cover a repair
chosen from the primary labels.

## Dense intervals give cliques

Here only $d,q\to\infty$, $\log N=(1+o(1))d\log q$ and the
assumptions on $p,J$ are needed. Condition on $J$. Fix $0<\xi<1$.
Take $m=\lfloor(1-\xi)d\rfloor$ disjoint consecutive intervals of
length $\lfloor N/d\rfloor$. Suppose each contains at least
$N^{2-\xi/2}$ edges of $J$. With high probability the union has
a clique of size $2m$. The probability bound is uniform in $J$.

Induct in interval order. After $j$ pairs, their point vectors
span a $j$-dimensional vector space $W$. A fresh position qualifies
with label $u$ if its point projects to projective point $u$
modulo $W$, its hyperplane contains $W$, and all $2j$ cross coins
to the chosen vertices succeed. Toss coins even on unused pairs.
For each of the $Q'=(q^{d+1-j}-1)/(q-1)$ possible labels the
probability is
$$
 \pi=p^{2j}/Q,\qquad Q=(q^{d+1}-1)/(q-1).
$$
Indeed there are $q^j$ lifts and the normalized random form taking
value one at the point annihilates $W$ with probability $q^{-j}$.
The outcomes are conditionally independent across fresh positions.

Count edges of $J$ in this interval whose endpoints qualify with
the same label. If the interval contains $E$ edges the count $X$
has mean $E Q'\pi^2$. Disjoint edges use independent trials and
two edges sharing an endpoint have joint probability $Q'\pi^3$.
There are at most $2NE$ ordered pairs of distinct overlapping edges.
Consequently
$$
 \frac{\operatorname{Var} X}{(\mathbb EX)^2}
 \le\frac1{E Q'\pi^2}+\frac{2N}{E Q'\pi}
 \le N^{-\xi/2+o(1)} .
$$
Here $Q'\ge q^{\xi d}$ and $\pi=N^{-1+o(1)}$ uniformly.
Any successful edge extends the clique by two vertices and the
span by exactly one dimension. Chebyshev and summation over the
$m=N^{o(1)}$ conditional failure probabilities prove the assertion.
In particular if all $d$ intervals have $N^{2-o(1)}$ extra edges,
the clique size is at least $(2-o(1))d$ with high probability.
No degree regularity of the extra graph is used.

## A sparse interval gives an independent set or an earlier clique

In the first statement use $\xi=1/4$. A dense run gives $2m>k$.
Otherwise fix a deficient interval from $J$ before seeing the
primary labels. Its order $N'=\lfloor N/d\rfloor$ still equals
$t b^{k-2}\exp(O(k))$, with at most $(N')^{2-\xi/3}$ extra edges.
For $d=k-2$ the sparse edit result applies directly. We detail the
dimension adjustment when $d/k\to1$.

Both label multiplicities are $(N')^{o(1)}$ with high probability,
by the binomial tail and union bound since $Q=(N')^{1+o(1)}$.
Use the [nested subspace proof](growing-flag-obstruction.md#sparse-edits-at-the-proposed-scale)
with $\xi'=\xi/3$, deleting positions of extra degree above
$(N')^{1-\xi'/2}$. The only change to the parameters is to let
$R$ grow sufficiently slowly to ensure
$$
 R\,|d\log q-\log N'|=o(d\log q),\qquad
 R\le\min(d^{1/4},\sqrt{\log q}).
$$
Such a choice exists since $\log N'\sim d\log q$. With
$h=\lfloor\xi' d/(100R)\rfloor$, the loss in log order, the
extraction cost $O(R\log(k+R))$ for independent groups under
$K_k$ avoidance, and $\log(qdR\log q)$ are all $o(h\log q)$.
The same variance and incidence estimates therefore supply the
pools of size at least $(N')^{1-\xi'/40}$ and allow the same
stopping threshold $(N')^{1-\xi'/8}$. The selection yields
$\Omega_{\xi'}(qd\log q\log(1+R))$ independent positions.
This exceeds $t$ since $q\asymp b$. Only the sparse-interval
argument assumes $K_k$ avoidance.

## What dependence could avoid the pair argument?

For a successful pair the two-by-two matrix of evaluations of its
two forms on its two point vectors has zero determinant. Both forms
annihilate $W$ and the two points are proportional modulo $W$.
Consequently an auxiliary rule restricted to nonzero determinants
defeats **this** pair extension. It also keeps almost all potential
pairs in the iid nonincident model. For distinct points, normalize
each form to one on its own point. The two cross values are independent
uniform field elements. Their product is one with probability
$(q-1)/q^2$. Coincident points cost another $1/Q$. This suggests
checking triples before treating the restriction as a useful
construction. A nonsingular principal pair does not imply that
larger principal matrices are nonsingular.

## Three vertices bypass every invariant pair filter on extra edges

In fact the conclusion of the first statement survives the
following modification. For **each** edge $i<l$ of $J$, before
revealing the primary labels choose any nonempty set of allowed
values in the field. Add the edge only if $a_i\notin H_l$ and
$$
 \frac{b_i(a_l)b_l(a_i)}{b_i(a_i)b_l(a_l)}
$$
belongs to that set, where $b$ denotes a defining form.
This includes keeping only nonzero determinants and also the rule
requiring reverse incidence. The primary forward edges retain
their original independent thinning. The allowed set can vary
arbitrarily with the pair. This statement concerns the displayed
class of filters on extra edges.

Take $\xi=1/4$, $\kappa=\xi/10$, and
$m=\lfloor(1-\xi)d/2\rfloor$ intervals as before. If any has
fewer than $N^{2-\kappa}$ candidate edges the sparse argument
applies with $\xi'=\kappa/2$. Otherwise use triples $i<j<l$
with candidate edge $il$. Each interval has at least
$N^{3-2\kappa}/8$ such triples, by discarding edges of length
less than $N^{1-\kappa}/2$ and taking interior positions.

At a stage with earlier span $W$ of vector dimension $h\le(1-\xi)d$,
a position is usable if its form annihilates $W$ and all coins to
the preceding chosen vertices succeed. Write $U=Q_{d-h}$ for the
number of quotient labels, $Q_s=1+q+\cdots+q^s$, and
$a=(d-h)/d$. As in the pair proof the usability probability is
$\theta=U p^{3h/2}/Q=N^{a-1+o(1)}$. Conditional on usability
the projected point is uniform and the induced form is uniform
nonincident to it. This follows by fixing a point lift and
normalizing the form to one on that lift. All evaluations used
in the filter are preserved in the quotient.

Require the three quotient points to be distinct and collinear,
the two forward hits $ij,jl$ with their coins, and the filtered
edge $il$. Conditional on usability the point event has probability
$(1-1/U)(q-1)/U$. Given those points each of the two forward
hits costs $1/q$. The last form then automatically misses the
first point, since it misses its own point and vanishes on the
middle point. The first form has an independent uniform value on
the last point after normalization, so the filter succeeds with
probability at least $1/q$. Thus each triple succeeds with probability
at least $\theta^3 U^{-1} N^{-o(1)}$.

For the successful count $X$ this gives
$\mathbb EX\ge N^{2a-2\kappa-o(1)}$. Two triples sharing exactly
one or two positions require respectively five or four usable
positions. Conditional on these, the two point conditions cost
at most $(q/U)^2$ in either case, by exposing the shared points
first and requiring one new point per triple to lie on a prescribed
line. If two shared projections coincide, success is impossible.
Disjoint triples are independent given the previous stages.
Bound the numbers of overlapping pairs by $O(N^5)$ and $O(N^4)$.
It follows that
$$
 \frac{\operatorname{Var} X}{(\mathbb EX)^2}
 \le (\mathbb EX)^{-1}
     +N^{-a+4\kappa+o(1)}+N^{-2a+4\kappa+o(1)}=N^{-\Omega(1)}.
$$
Each success adds three clique vertices for two dimensions.
The conditional failure probabilities sum to $o(1)$ and
$3m>k$ eventually. This rules out the determinant restriction
above even for a sparse, irregular predetermined set of candidate
pairs. A rule using joint information on several primary labels
is outside this argument.

# What lower constructions force at a factorial ceiling

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft · Factorial gap

The [new hexagon preprint](https://arxiv.org/pdf/2612.25127#page=2)
claims the correct order of $R(4,t)$. The usual random vertex
sample of this construction has a structural upper coefficient
**at most $1/4$**, even if its independent-set counting estimates
can be improved. A different obstruction, suggested by repeated
positions in ordered flag constructions, applies to **all graphs**
at any fixed factorial ceiling. In any linear-sized set, only
$o(n)$ disjoint pairs can share more than half their expected
degree there by a fixed margin. In triangle-free links even
smaller positive overlaps require many edges between the
exclusive neighborhoods.

These results do not establish a strict gain in general. A
[construction below](#a-counterexample-to-forcing-the-overlap-from-local-counts)
combines the hexagon and independent words. It meets the local
counts, link cuts and separation bounds at the four-clique ceiling
and has large independent sets. The new deductions are not verified
in Lean. The overlap argument uses the portfolio's draft stability
theorems. The literature comparison checks the cited statements
and mechanisms. A complete audit of the source proofs remains
outside its scope.

## Cover and proof flow

Put $L=\log t$, $s_j=t^{j+1}/(j!L^j)$ and $m=k-2$.
A sequence at the ceiling has $G$ free of $K_{m+2}$,
$\alpha(G)<t$ and $n\sim s_m$.

1. First test whether ordinary edges have approximately the
   common-neighbor count predicted by the density. At four that
   much triangle mass is too expensive. Apply this to the new
   lower construction and to a spectral sufficient condition.
2. In graphs passing the first test, retain the
   [saturated links](uniform-links.md#statements) down to the
   triangle-free row. Test for pairs sharing neighbors in any
   one large set. To select many pairs simultaneously, use a
   common neighbor as an independent-set witness.
3. Activate pairs together. Compensate for correlations on edges
   between their private neighborhoods by opposite random weights.
   Use only the typical logarithm of the weights. A failure of the
   resulting inequality excludes the entire sequence.
4. Test the proposed transfer on a construction meeting the
   local conditions. This distinguishes the part of the argument
   that uses the global independence cap from what the clique
   prohibition and low-order counts can force.

## Where the logarithms went

* [Mattheus and Verstraëte](https://arxiv.org/pdf/2306.04007)
  obtained $\Omega(t^3/L^4)$ using Hermitian unitals. In
  [Bradač, §2.5](https://arxiv.org/pdf/2605.28793v3) the ordered
  incident point–hyperplane construction excludes $K_k$ by
  linear independence in projective dimension $k-1$. Keeping
  track of $O(q\log q)$ expensive positions at $O(\log q)$
  cost each is a bottleneck in the original counting argument.
  The exponent $2k-4$ in that lower bound is not intrinsic to
  those ordered graphs.
* OpenAI's [five-clique paper, §§3–9](https://github.com/openai/math/tree/main/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026)
  and [higher-dimensional paper, §1.2](https://github.com/openai/math/tree/main/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026)
  use entropy under selection, repeated descriptions in smaller
  domains and sparse incidence estimates. With about
  $q^{k-1}\log q$ positions they reach independence below
  $q(\log q)^{1+\eta}$ up to rounding, for fixed small $\eta>0$.
  The higher-dimensional argument needs new projections and
  rich-subspace estimates. [Lin and Zhang](https://arxiv.org/pdf/2610.17891)
  and [Chen](https://arxiv.org/pdf/2610.15293) obtain the
  four-clique exponent by neighborhood descent.
* The [Davis and Codex draft](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/)
  reports a further improvement and an opposing
  [deterministic bound](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/flag-obstruction/).
  In a long stream, restricting to a plane allows the selection
  of groups on the same line, backwards through several scales.
  Sharing the earlier incidence test permits selecting many
  positions together. The claimed iterated-logarithm loss is
  specific to that family. In particular, an incidence giving
  a potential edge still has a reverse test that can veto the edge.
* [Shangguan, Theorems 1.1–1.2 and §1.2](https://arxiv.org/pdf/2612.25127#page=2)
  takes a different host. Random signs at midpoints of distance-four
  pairs of points of the dual split Cayley hexagon give a $K_4$-free
  graph of order $N\sim q^5$, degree $d\sim q^4/2$. The graph
  has at most $(Cq^3/h)^h$ independent $h$-sets at
  $h=\lceil A_0 q\log q\rceil$. A key saving is to describe the
  recorded vertices of a greedy independent-set search as if the
  choices came from order $q^3$, up to an $\exp(O(q\log q))$
  multiplier. A small family of sets meeting much of the residual
  set enables a second sampling argument. The geometric input
  controls simultaneous intersections with four prescribed points.
  The improvement from $q\log^2 q$ to $q\log q$ in $h$ changes the
  sampled order $\Theta(hq^2)$ by two logarithms at fixed $h$.
  Thus the previously reported iterated-log loss at four can be
  avoided in general, assuming the new preprint.

## A factor of two lost in the random sample

For a $K_4$-free graph with $\alpha<t$ and $n\sim c t^3/L^2$,
$c>0$, write $D$ for its mean degree and
$\rho=\operatorname{tr}(A^3)/D^3$ for its normalized triangle
count, where $A$ is adjacency. The preceding row bounds
$D\le (1+o(1))t^2/L$. By
[Ma and Yang, Theorem 4.1](https://arxiv.org/pdf/2612.22250#page=7),
$D\ge (2-o(1))nL/t$. Indeed if this fails, apply their theorem at
a fixed slightly smaller multiple of $2nL/t$ that still bounds
the mean degree. Each edge has fewer than $t$ common neighbors.
Consequently
$$
 \rho D^3\le nDt,\qquad 4c\rho\le 1+o(1).               \tag{1}
$$
The average local density in the vertex links has to be small.
In particular $\rho\ge1-o(1)$ forces $c\le1/4$. At $c=1/2$,
degree and link saturation instead imply $\rho\to1/2$.

This has a one-sided spectral version even without regularity.
Write $b=\max(0,-\lambda_{\min}(A)) n/D^2$. The largest eigenvalue
is at least $D$, and the remaining squared eigenvalues sum to
at most $nD$. Hence $\rho\ge 1-b$. In particular $b\le1/2-\epsilon$
would suffice for a strict improvement in that family. At the
ceiling $-\lambda_{\min}(A)\ge(1-o(1))t$. This exceeds $\sqrt D$
by order $\sqrt L$.

For any regular hexagon host as in Shangguan's Theorem 1.2,
the nonprincipal eigenvalues are $O(q^2)$. Thus
$\operatorname{tr}(A^3)=d^3+O(q^2Nd)=(1+o(1))d^3$.
Independently sample points with probability $\pi$ giving expected
order $n_0=\Theta(q^3\log q)$. The normalized triangle count still
tends to one in probability. To see this, let $T=\Theta(d^3)$ be
the host triangle count. For the retained count, pairs of triangles
with disjoint vertex sets have zero covariance. The variance is
$$
 O(T\pi^3+Td\pi^4+Td^2\pi^5)=o((T\pi^3)^2),
$$
by bounding the number of other triangles sharing an edge or a
vertex with a given triangle. The order and all retained degrees
concentrate by Chernoff bounds. The same calculation works for
a uniform fixed-size sample, using negative covariance on disjoint
sets and hypergeometric tails. With $t=\Theta(q\log q)$, (1)
therefore applies to every typical outcome also satisfying the
independence cap. This limits **ordinary random sampling**, including
a change in its constant. Atypical or adaptive samples and coordinated
edge removals may have a different $\rho$.

## A universal overlap inequality in a triangle-free link

In this section $H$ is triangle-free, $\alpha(H)<t$,
$n=|H|\sim t^2/L$, $p=L/t$. Let $A$ be any subset of size
$a n$ with $a$ bounded below by a positive constant.
The [uniformity and contact estimates](uniform-links.md#statements)
give, uniformly over linear sets $B$ and independent sets $I$,
$$
 2e(B)=(1+o(1))p|B|^2,\quad
 \sum_{v\in V(H)}\big||N(v)\cap I|-p|I|\big|=o(nL).             \tag{2}
$$
Take any independent $I$ partitioned into unordered pairs $P=ij$.
Use $A\setminus I$ as the exterior. For each pair put
$$
 C_P=A\cap N(i)\cap N(j),\qquad
 X_P=A\cap(N(i)\setminus N(j)),\qquad
 Y_P=A\cap(N(j)\setminus N(i)).
$$
These sets automatically avoid $I$. Fix $\delta>0$. In the
bipartite graph between $X_P,Y_P$ allow up to $t^{2-\delta}$
edges to be ignored, separately for each $P$. Give private
vertices $v\in X_P\cup Y_P$ nonnegative numbers $b_{Pv}$ bounded
by a fixed constant, requiring
$b_{Pv} b_{Pw}\ge1$ on every unignored edge of this bipartite graph.
Then
$$
 \boxed{\quad
 \sum_P|C_P|\ \le\
 \frac12\sum_P\sum_{v\in X_P\cup Y_P} b_{Pv}^2 + o(t^2).
 \quad}                                                     \tag{3}
$$
The same $A$ is used for all pairs. Taking every $b=1$ and using
(2), at most half the contacts can be in pairs that hit twice,
up to $o(t^2)$ contacts. A small vertex cover between private
neighborhoods allows a much cheaper choice of the $b$'s.

### Random weights for private contacts

Suppose the left side exceeds the right side without its error
by $\epsilon t^2$ along a sequence. Pass to $|I|/t\to u>0$.
For each pair independently select both members with probability
$r$, where $r>0$ is small and fixed. Their union $J$ is independent
and $|J|/t=ru+o(1)$ with high probability.

At each exterior vertex multiply factors from the pairs to give a
weight $W_v$. For each pair set the factor to one off
$C_P\cup X_P\cup Y_P$ and to zero on this union if selected.
Otherwise draw a single independent fair sign $\xi_P$ and use
$$
 \frac{1}{1-r}
 \begin{cases}
 1 & v\in C_P,\\
 1+\sqrt r\, b_{Pv}\xi_P & v\in X_P,\\
 1-\sqrt r\, b_{Pv}\xi_P & v\in Y_P.
 \end{cases}
$$
Choose $r$ so all numerators are positive. Each factor has mean one.
On an edge the two contacts with a pair, if both present, must be
on opposite private sides by triangle-freeness. Their product has
expectation $(1-r b_{Pv}b_{Pw})/(1-r)\le1$ on unignored edges.
Thus $\mathbb E W_v=1$ and $\mathbb E W_v W_w\le1$ on every
edge outside the union of ignored edges. Positive weights avoid
all of $J$.

Under the probability measure multiplied by $W_v$, the factors at
$v$ remain independent. The expected log factor on a double hit
is $-\log(1-r)=r+O(r^2)$, and on a private hit it is
$$
 -\log(1-r)+
 \frac{(1+z)\log(1+z)+(1-z)\log(1-z)}2
 =r(1+b_{Pv}^2/2)+O(r^2),\qquad z=\sqrt r\, b_{Pv}.
$$
Use $K_v$ for the number of pairs meeting $N(v)$ plus
half the sum of squared private coefficients there. Then
$$
 \sum_{v\in A\setminus I} K_v
  =e^\to(A,I)-\sum_P|C_P|+\tfrac12\sum_{P,v} b_{Pv}^2
  \le (u+o(1))L|A|-\epsilon t^2
$$
by (2). Thus for some fixed $\gamma>0$ there is a linear set
$B\subseteq A\setminus I$ with $K_v\le(u-2\gamma)L$ throughout.
Each of these vertices meets $O(L)$ pairs. Under its changed
measure, $\log W_v$ has mean at most $r(u-2\gamma)L+O(r^2L)$
and variance $O(L)$. Choose $r$ sufficiently small and put
$h=r(u-\gamma)<\min(1/2,\delta)$. Chebyshev gives
$\mathbb E[W_v\mathbf1_{W_v>t^h}]=o(1)$ uniformly on $B$.

### Completion and the contradiction

Retain vertices of $B$ independently conditional on the weights,
with probabilities $\min(1,t^{-h}W_v)$. For the result $Z$,
write $M=t^{-h}|B|$. We have
$$
 \mathbb E|Z|\sim M,\qquad
 \mathbb E\,2e(Z)\le (1+o(1))pM^2+O(t^{3-\delta-h})
                    =(1+o(1))pM^2.
$$
Here an ignored edge costs at most $t^{-h}$ by a single marginal.
The order concentrates. Each vertex depends on $O(L)$ pairs,
each pair affects at most $2t$ vertices, and all other dependencies
are private. Hence $\operatorname{Var}|Z|=O(ntL)=o(M^2)$.
Markov and the two concentration estimates give an outcome with
$|J|/t=ru+o(1)$, $|Z|\sim M$ and $2e(Z)\le(1+o(1))pM^2$.
For example, condition on the two typical sizes and use the mean
there. The triangle-free independence bound in $Z$ gives
$\alpha(Z)\ge(1-h-o(1))t$, since $pM=t^{1-h+o(1)}$.
Combining with $J$ beats $t$ by $(r\gamma-o(1))t$. This proves (3).

The use of the log under the changed measure matters. Bounding every
private multiplier by its maximum would incur order $\sqrt r$
per private hit, larger than the order-$r$ reward.

### Arbitrary bounded groups and disjoint contact sets

More generally partition $I$ into groups $P$ of bounded order.
For $S_{Pv}=P\cap N(v)\ne\varnothing$ assign a vector $g_{Pv}$
in a fixed-dimensional Euclidean space with uniformly bounded
norm. Require $\langle g_{Pv},g_{Pw}\rangle\le-1$ when both
contacts are nonempty and $vw$ is an edge, allowing the same
exceptional budget per group. Then
$$
 \sum_{P,v:\ S_{Pv}\ne\varnothing}
 \left(|S_{Pv}|-1-\tfrac12\|g_{Pv}\|^2\right)\le o(t^2).    \tag{3a}
$$
Here $v$ ranges over $A\setminus I$. Activate the whole group
with probability $r$, and otherwise use numerator
$1+\sqrt r\langle g_{Pv},\xi_P\rangle$ with independent fair
signs in each coordinate. Its second moment term on an edge
uses the dot product, and the log cost uses the squared norm
since the signs have identity covariance and sign symmetry.
All bounds above persist since group size, dimension and norms
are bounded.

For a group of size $s$, the explicit vectors
$g_S=\sqrt{s}(\mathbf1_S/|S|-\mathbf1/s)$ work because adjacent
contact sets are disjoint. The contribution per nonempty contact
set in (3a) becomes $|S|-1/2-s/(2|S|)$. This tests many hits on
the same group, even without a representation of the graph by
points or lines. For $s=2$ the vectors give exactly the private
sign rule with $b=1$.

## Separation on any prescribed linear set

For any graph at the fixed row $m\ge1$ ceiling, put $D=s_{m-1}$.
For every fixed $\epsilon>0$ and $A$ of size $an$, $a$ bounded
away from zero, we have uniformly over sets and collections
of vertex-disjoint pairs
$$
 \boxed{\quad
 \#\{ij\text{ in the collection}:
    |A\cap N(i)\cap N(j)|\ge(1/2+\epsilon)aD\}=o(n).
 \quad}                                                     \tag{4}
$$
In particular, in **every** order, a fixed positive fraction of
the vertices cannot be paired with identical neighborhoods on a
common linear prefix. The degrees into that prefix concentrate by
cut uniformity. This extends the [paired selection argument](paired-reconstruction.md#separation-of-full-neighborhoods)
to an arbitrary linear prefix, allowing unrelated neighborhoods
outside that prefix.

**Triangle-free row.** Suppose instead there are $\Omega(n)$ such
disjoint pairs. By (2) applied to cuts we can discard $o(n)$
vertices so all remaining degrees into $A$ are $(a+o(1))t$.
Indeed take the cut against the set of vertices with positive
deviation and then with negative deviation. Some $x\in A$ lies
in $\Omega(t)$ of the common neighborhoods by averaging. The
endpoints of those pairs form an independent set $I\subset N(x)$.
For each such pair
$$
 \tfrac12(|X_P|+|Y_P|)
   =(a+o(1))t-|C_P|\le|C_P|-(2\epsilon a-o(1))t.
$$
This violates (3) with all private coefficients one.

**Higher rows.** Assume (4) for $m-1$ and a counterexample at
$m$. Discard the $o(n)$ pairs involving vertices without saturated
links. Put $C=A\cap N(i)\cap N(j)$ for each remaining pair,
and $D'=s_{m-2}$. In the saturated link $G[N(i)]$, $C$ is a
linear set. Uniform cuts there give
$$
 |C\cap N(z)|\ge (1/2+\epsilon/2)aD'
$$
at all but $o(D)$ of its members $z$. These statements for typical
links are uniform by subsequence selection. There are therefore
$\Omega(nD)$ good incidences $(ij,z)$, with any $z$ in at most
$O(D)$ of them since the pairs are disjoint. For almost all $z$,
$N(z)$ is saturated and $|A\cap N(z)|\sim aD$ by parent cut
uniformity. Some such link has $\Omega(D)$ disjoint pairs
contradicting (4) there with the set $A\cap N(z)$ and a smaller
fixed tolerance.

There is also a bound for arbitrary partners. Write
$d_A(j)=|A\cap N(j)|$. At all but $o(n)$ vertices $i$, for every
$j\ne i$ we have
$$
 |A\cap N(i)\cap N(j)|^2\le (1/2+o(1))aD d_A(j).             \tag{4a}
$$
Indeed a violation with constant $1/2+\eta$ forces both
$d_A(j)$ and the common order above $(1/2+\eta)aD$.
Take a maximal matching of violating pairs. It has $o(n)$
endpoints by (4), and every unmatched violating source can be
assigned to one such endpoint as its partner $j$. Discard groups
of bounded size. In a group of size $r$ all $r$ neighborhoods in
$A$ meet the partner's neighborhood in at least
$\sqrt{(1/2+\eta)aD d_A(j)}$ points. Cauchy on these incidences
gives mean intersection over distinct group members at least
$(1/2+\eta-O(1/r))aD$. Each intersection is $O(D)$, so for
sufficiently large $r$ a fixed fraction of pairs in the group
are above $(1/2+\eta/2)aD$. A maximal matching among them covers
a fixed fraction of the group. If there were linearly many
violating sources this would contradict (4).

Using $d_A(i)\sim aD$ and minimizing
$aD+d_A(j)-\sqrt{2aD d_A(j)}$ gives
$|A\cap(N(i)\triangle N(j))|\ge(1/2-o(1))aD$ for almost every
$i$ and **every** $j\ne i$. If $d_A(j)\sim aD$ the factor
improves to $2-\sqrt2-o(1)$.

### A necessary matching between the private sides

At $m=1$ write $c=|C_P|/(at)$. In a collection of disjoint pairs
with $c$ bounded below by a positive constant, take out up to
$t^{2-\delta}$ arbitrary edges per pair between the private sides.
If $z$ denotes the maximum matching size there divided by $at$,
then, except on $o(n)$ pairs,
$$
 c^2\le z(2-2c-z)+o(1).                                      \tag{5}
$$
For a proof, if there are linearly many violations by a fixed
margin, restrict to typical degrees into $A$ and a subsequence
with $c,z$ in arbitrarily small intervals about limits $c_0,z_0$.
Use a minimum vertex cover of the remaining bipartite graph,
of size $z at$ by the bipartite matching theorem. Assign $b^2=1/v$
on the cover and $b^2=v$ elsewhere, for any fixed $0<v\le1$.
The right side of (3) per pair divided by $at$ is
$$
 \tfrac12\{z/v+(2-2c-z+o(1))v\}.
$$
Since $z_0\le1-c_0$, its infimum in the limit is
$\sqrt{z_0(2-2c_0-z_0)}$. Choose one fixed $v$ witnessing the
strict violation throughout a small interval. Use the same
averaging over $x\in A$ to contradict (3).
Thus even a small positive overlap requires
$t^{2-o(1)}$ edges between the private neighborhoods for most
pairs in any linear matching of that type. A fixed positive
overlap with only $O(t^{1.9})$ such edges is already excluded.

### A limitation of the weighting argument

The half threshold is exact for a restricted local design where
every private contact on the left receives the same factor, and
likewise on the right. Suppose whole-pair activation has probability
$r$, zeroing both private factors and the shared factor. Require
mean one for each factor and expected product at most one for the
two private factors. Conditional on no activation write those
private factors as $U/(1-r),V/(1-r)$. Then
$\mathbb E U=\mathbb E V=1$, $\mathbb E UV\le1-r$. With
$\phi(u)=u\log u-u+1$,
$$
 \phi(u)+\phi(v)\ge -(u-1)(v-1)\qquad(u,v\ge0).
$$
Indeed minimizing the difference in $v$ gives
$\phi(u)+1-e^{1-u}-(u-1)$, convex because
$1/u\ge e^{1-u}$, with value and derivative zero at one.
Consequently the sum of the two changed-measure log costs is
at least $-2\log(1-r)+r$ and the shared cost at least
$-\log(1-r)$ by Jensen. With equal normalized degrees one
and common part $c$, the cost per pair is at least
$(2-c)(-\log(1-r))+(1-c)r\ge (3-2c)r$ against reward $2r$.
Our random signs attain this first derivative. Improving (4)
with this approach would require information about the actual
edges between the private sets or dependence across different
pairs.

## A counterexample to forcing the overlap from local counts

At four, can the triangle deficit in (1), together with the
usual extension scales and uniform cuts in the links, force the
pairs in (4)? The following graphs show the need for further
input. They improve the set of simultaneous controls in the
[ordered flags and words example](flag-link-cuts.md#a-construction-matching-the-three-intersection-scales),
whose links had large cuts.

There are $K_4$-free graphs with $n\sim t^3/(2L^2)$, $D=t^2/L$,
with the following properties.

* All degrees are $(1+o(1))D$ and at most $D$. All edge
  codegrees are $(1+o(1))t$ and less than $t$.
* A uniform pair has $(2+o_{\mathbb P}(1))t$ common neighbors.
  A uniform edge and independent uniform vertex have
  $(2+o_{\mathbb P}(1))L$ common neighbors.
* In a typical vertex link, a uniform pair has
  $(1+o_{\mathbb P}(1))L$ common neighbors there. The parent
  and typical links have uniform cuts on the relative density
  scale, so the aggregate link maximum-cut fraction tends to
  $1/2$.
* **Every** pair of distinct vertices has codegree $o(D)$.
  Inside every link every such pair has codegree $o(t)$.
  Thus (4) holds even without restricting to disjoint pairs.
* Nevertheless $\alpha/t\to\infty$. These graphs serve as controls
  for the listed tests.

### A uniformly controlled base

Use the random hexagon graph $F$ in
[Shangguan, §§2.1 and 3, Proposition 3.1(i)](https://arxiv.org/pdf/2612.25127#page=8).
Here $q$ tends to infinity through odd powers of two,
$N=1+q+\cdots+q^5$, $d=q^3(q+1)/2$,
$\theta=d/N\sim 1/(2q)$ and the nonprincipal eigenvalues have
absolute value $O(q^2)$ with high probability.
We also need every edge to have codegree
$(1+O(q^{-1/4}))N\theta^2$. The following verification uses
the random signs and the generalized hexagon parameters, independently
of the independent-set counting part of the preprint.

In the point graph whose edges are pairs at incidence distance
two, write $A_j$ for the distance-$j$ matrices, $A=A_1$.
Unique geodesics below incidence distance six give
$$
 A^2=q(q+1)I+(q-1)A+A_2,\qquad
 AA_2=q^2A+(q-1)A_2+(q+1)A_3,\qquad
 AA_3=q^2 A_2+(q^2-1)A_3 .
$$
Indeed a point at distance one or two in the point graph has
one neighbor towards the root, $q-1$ at its own distance on the
same line, and $q^2$ farther away. At distance three every line
through the point gives one neighbor closer by the unique path
from the root to that line. Thus the coefficient of $A_2$ in
$A_2^2$ is $q^3+q^2-q$. For any potential edge $xy$ this counts
possible common neighbors $z$ before applying the signs.

There are only $O(q^2)$ choices where the paths from $x,y$ to
$z$ have the same midpoint, as it would be the unique midpoint
of $x,y$. Otherwise the two opposite-sign tests occur at distinct
midpoints and have joint probability $1/4$. Reveal all random
choices at one midpoint as a single independent variable.
If $k_b$ tests of candidate vertices involve midpoint $b$,
then $k_b=O(q^2)$ since such vertices lie on lines through $b$.
Also $\sum k_b=O(q^3)$. Bounded differences with
$\sum k_b^2=O(q^5)$ gives deviations at most $q^{11/4}$ with
failure probability $\exp(-\Omega(\sqrt q))$. A union bound
over all potential edges proves the assertion. Fix one such base
also satisfying the spectral bound.

For any set $S$ of base points the spectral bound gives
$$
 \sum_z (|N_F(z)\cap S|-\theta |S|)^2=O(q^4 |S|).              \tag{6}
$$
Take $S=N_F(x)$ to get the ordinary pair estimate. Take
$S=N_F(x)\cap N_F(y)$ at any edge to see that its intersection
with the neighborhood of a random $z$ has size
$(1+o_{\mathbb P}(1))N\theta^3$. This holds even when $z$ is
uniform in $N_F(x)$ since $|S|=\Theta(q^3)$,
$|N_F(x)|=\Theta(q^4)$ and the expected size scale is
$\Theta(q^2)$. In both applications the bounds are uniform
in the fixed marks.

### Word thinning and verification

Let $b=\lfloor(\log 2)q^2\rfloor$, $B=(1-1/q)^b$,
$p=\theta B$. Take $t$ the ceiling of the larger real solution
of $2\log x/x=p$, so $L\sim q\log 2$, and take
$n=\lfloor(1-q^{-1/8})t^3/(2L^2)\rfloor$. Give each position
independently a uniform base point and a uniform word in $[q]^b$.
Join two positions when their base points are adjacent and their
words differ at every coordinate. Projection to $F$ rules out
$K_4$. One letter class at the first coordinate contains at least
$n/q\gg t$ positions and is independent.

Given fixed marked positions, the other positions pass all
required adjacency tests independently of one another.
A single mark has success probability $p$. At a marked edge,
the word probability is $(1-2/q)^b=(1/2+O(1/q))B^2$.
Together with the base estimate this gives mean codegree
$(1+O(q^{-1/4}))np^2/2$. Since $np\sim D$,
$np^2/2\sim t$ and the factor $1-q^{-1/8}$ dominates the
errors, Chernoff and a union bound give both simultaneous
ceilings and lower estimates.

For the typical common-neighbor calculations, let $r$ be the
number of marked positions and $R$ the sum, over coordinates,
of $r$ minus the number of distinct marked letters there. Write
$P$ for the probability that a fresh word avoids all marks. In
the three experiments below, $R=O_{\mathbb P}(q)$, and Taylor
expansion of the product over coordinates gives
$$
 \log(P/B^r)=-\binom r2 b/q^2+R/q+o_{\mathbb P}(1).
$$

| Marks | Law of $R$ | Limit of $P/B^r$ |
|---|---|---|
| Independent pair | $\operatorname{Bin}(b,1/q)$ | $1$ |
| Edge and independent vertex | $\operatorname{Bin}(b,2/q)$ | $1/2$ |
| Center and two independently sampled neighbors | $\operatorname{Bin}(b,1/(q-1))$ | $1/4$ |

The last line uses two independent letters each avoiding the
center's letter. Combine with (6). The common orders concentrate
by conditional binomial variance since their means are asymptotic
in probability to $np^2\sim2t$, $np^3/2\sim2L$ and
$np^3/4\sim L$ respectively. The sampling here first marks random
positions, conditioning on the indicated edges. In the realized
graph we can use a uniform edge or uniform ordered wedge since
the simultaneous degree bounds give total counts asymptotic to
$n^2p$ and $n^3p^2$. Markov on the number of bad marks for each
fixed tolerance and a diagonal choice give the claims in typical
realizations, including the assertion for typical individual links.

For clarity, if an $M$-vertex graph has degrees uniformly
$(1+o(1))d_*$ and a uniform pair has codegree asymptotic in
probability to $d_*^2/M$, then the pair convergence is also in
relative mean absolute deviation. The mean including the diagonal
is $M^{-2}\sum d_v^2\sim d_*^2/M$. For any set $U$,
summing the codegrees over $U^2$ gives
$\sum_v (d_U(v)-d_*|U|/M)^2=o(M d_*^2)$ uniformly, after
expanding the square. Cauchy gives all cut discrepancies
$o(Md_*)$. Apply this to the parent and to typical links with
$d_*=t$. The links failing any fixed tolerance carry a vanishing
fraction of all triangles because their degrees and orders have
the same asymptotics as the others.

Finally, with high probability no two positions agree in more
than $b/2$ letters by a binomial tail and a union bound over
$\exp(O(q))$ pairs. Given a first mark, requiring a new word
already avoiding it to avoid a second costs a further factor at
most $(1-1/(q-1))^{b/2}=o(1)$. Inside a link, given the center
and a first neighbor, the word of a second neighbor differs from
the center everywhere and from the first neighbor on at least
$b/2$ coordinates. The additional factor is at most
$(1-1/(q-2))^{b/2}$. For each fixed choice of the two or three
marks meeting these conditions, binomial tails bound the chance
of codegree above any fixed positive fraction of $D$ or $t$ by
$\exp(-\Omega(t))$. Union bound over the marks before conditioning
on global word separation. This proves the simultaneous separation
assertions.

## What remains

The density loss of the ordinary hexagon sample is independent
of the fingerprint argument. To force a strict gain through (1)
one needs a fixed average excess of $\rho$ over $1/2$ under the
full independence cap, or another obstruction when $\rho\to1/2$.
The overlap inequality excludes repetitions even with substantial
errors on a linear set. It has no force when most pairs have
sublinear overlap relative to the degree. The example above
achieves that separation and the triangle deficit together.
Its independence cap already fails in a letter class, which
is a subset of polynomially large order. The missing step is
to derive a similarly large sparse subset or a violation of
(3) from the triangle deficit in an arbitrary host. No such
inverse implication is proved here.

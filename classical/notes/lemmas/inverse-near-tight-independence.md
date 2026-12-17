# Random restrictions of graphs near equality in the independence bound

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft, outside Lean · Factorial question · [Independent hitters](independent-hitters.md#24-the-random-subset-value-and-the-second-moment)

**Result.** Suppose a triangle-free sequence has $\alpha=t$, order
$t^{2+o(1)}$ and the full interior independent-set count profile. This
includes a putative Ramsey equality sequence at three, hence a typical
triangle-free terminal link at equality in any higher fixed row. Keep
vertices independently at rate $t^{-\beta}$ to obtain $W$. Then
$$
 \boxed{\quad \alpha(G[W])/t\ \longrightarrow\ \min\{1,2(1-\beta)\}\quad} \tag{1}
$$
in probability for every fixed $0<\beta<1$. Below this curve, the
log count at each fixed positive size agrees with its first-moment
upper bound to $o(t\log t)$. The lower tail for independence is small
enough to work simultaneously for **all** tight residuals reached
by independent prefixes of a prescribed size, on the same sample.

**Inverse theorem.** At density $t^{-1+x/2}$ where the optimum is
$(x+o(1))t$ for $0<x<1$, two near-optima sharing a fraction
$0<\theta<1$ at probability $\exp(-o(t\log t))$ are equivalent
to a [two-part decomposition](#overlap-at-the-threshold-forces-a-decomposition)
of an induced subgraph on $t^{2-o(1)}$ vertices. Each part is itself
near equality in the independence bound. Their independence numbers
are $(\theta+o(1))t$ and $(1-\theta+o(1))t$, with internal
edge densities asymptotic to $(\log t)/(\theta t)$ and
$(\log t)/((1-\theta)t)$ and cross density $o((\log t)/t)$.
In that case a pair with that overlap exists
with high probability at **every** interior threshold. The
[simultaneous version](#several-overlaps-with-one-distinguished-optimum)
recovers the individual cells specified by several overlaps.
At the actual triangle Ramsey ceiling the [biased-deletion
draft](biased-deletion.md#what-is-excluded) rules out the decomposable
alternative. The [resulting overlap gap](#overlap-gap-at-the-ramsey-ceiling)
is compatible with many nearly disjoint solutions. There is no strict
coefficient saving here.

## Proof flow

1. Use the global independence cap and triangle-freeness in a
   partition-function comparison on every induced graph. The order
   exponent will vary so the comparison also applies inside residuals.
2. Mark a shared part of several completions. Allow a real power just
   above one. This reaches the first-moment threshold even when the
   ordinary second moment estimate loses a fixed amount there.
3. Plant a full-size independent set in a slightly sparser product
   sample. The entropy cost of the planted **sample** is small.
   Couple to the stated density one coordinate at a time. Almost the
   whole planted set then survives. Concentrate and repeat on disjoint
   portions of the probability budget.
4. Use a shared product sample to charge entropy for every part
   of two or more solutions. Recover a sparse cut by revealing
   the shared entries faster and reverse the implication by
   building one larger triangle-free graph.
5. Compare this construction with the restrictions imposed by
   independent vertices of the same host. This identifies a remaining
   obstruction in passing from product sampling to neighborhood
   deletion.

No local occupancy fluctuation or asymptotic normality test is used.
In particular [bounded-activity prediction](hidden-size-response.md#a-common-host-obstruction-at-bounded-activities),
[shore fluctuations](shore-imbalance.md) and [exterior swaps](exterior-swaps.md)
can give the predicted behavior on hosts without the cap.

## General form

Write $L=\log t$, $M=tL$, fix $b,d>0$ and put
$$
 h(x)=b(x-x^2/(2d)),\qquad B(x)=h(x)/x=b(1-x/(2d)).
$$
Suppose $H$ is triangle-free with $|H|\le t^{1+b+o(1)}$ and
$\alpha(H)\le(d+o(1))t$. For $k/t\to x\in(0,d)$ write $i_k=i_k(H)$.
The count upper bound is $\log i_k\le(h(x)+o(1))M$. Assume equality
to this precision. At any $0\le\beta<B(x)$ the product sample of
density $t^{-\beta}$ satisfies
$$
 \alpha(H[W])\ge (x-o(1))t\quad\text{in probability}. \tag{2}
$$
If equality holds at every interior size then
$$
 \frac{\log i_k(H[W])}{M}\ \longrightarrow\ h(x)-\beta x
 \quad(0<x<d,\ 0\le\beta<B(x)) \tag{3}
$$
in probability, and for $0\le\beta<b$,
$$
 \alpha(H[W])/t\ \longrightarrow\ \min\{d,2d(1-\beta/b)\}. \tag{4}
$$
There is no assertion about the number of sets at the endpoint.
The [profile argument](tilted-counts.md#sharp-residual-graphs-and-a-converse)
gives the hypotheses of (1) also for $D\to\infty$, $n=D^{2+o(1)}$,
$\Delta\le D$ and $\alpha\sim n\log D/D$, taking $t=\alpha$.

## Comparison on all induced graphs

For $J\subseteq H$ induced let
$$
 \lambda_u=t^{b(u-1)},\qquad
 F_J(u)=M^{-1}\log Z_J(\lambda_u),\qquad
 Z_J(\lambda)=\sum_I\lambda^{|I|},
$$
summing over independent sets. The [squared-parameter comparison](tilted-counts.md#rigidity-and-convexity)
gives, uniformly in $J$,
$$
 F_J(f)\le(f/u)^2 F_J(u)+o(1),\qquad
 F_J(u)\le bd u^2/2+o(1)\qquad (0\le f\le u\le1,\ u>0).
 \tag{5}
$$
Here are details with the changed order exponent. Any sequence of
these functions has a uniformly convergent subsequence by the cap
and $F_J(0)=o(1)$. For the latter use $Z_J(\lambda_0)\le
\sum_{j\le(d+o(1))t}(|H|\lambda_0)^j/j!$ and Stirling.
Fix $0<u<s<1$. Draw $I$ at $\lambda=\lambda_u$, let
$K=|I|$, $U=J-N[I]$, $X=|U|$, $Y=2e(U)$. Adding one or two points,
and removing the contacts of a marked vertex, give
$$
 \lambda\mathbb E X=\mathbb E K,\qquad
 \mathbb E(\lambda X-K)^2=(1+\lambda)\mathbb E K+\lambda^2\mathbb E Y,
 \qquad
 \mathbb E\sum_{v\in U}(1+\lambda)^{d_U(v)}=|J|-\mathbb E K .
$$
The last identity uses independence of every neighborhood. Jensen
under the law marking a vertex of $U$ gives
$\lambda^2\mathbb E Y=O(tL)$, since for $m=\mathbb E K$ it is at most
$(\lambda/\log(1+\lambda))m\log(\lambda |J|/m)$ when $m>0$.
For fixed $\epsilon>0$ trim vertices of degree above
$(bu+\epsilon)L/\lambda$. The last identity bounds the expected
number trimmed by $o(t/\lambda)$. Hence with high probability the
remaining order $N$ satisfies $\lambda N=K+o(t)$.

On this event if $K\ge\epsilon t$, the [occupancy inequality (7)](tilted-counts.md#bounding-the-size-and-counting-extensions)
applied to the trimmed graph at $z=\lambda_v$, $u\le v\le s$, gives
for its mean $\nu$
$$
 \nu\ge K\frac{b(v-u)}{bu+\epsilon}-o(t).
$$
Indeed $\nu=O(t)$ by the cap, and
$\log(z(N-\nu)/\nu)\ge b(v-u)L-O_\epsilon(1)$. Integrate against
$bL\,dv$, ignoring the nonnegative initial log partition function.
The untrimmed $U$ has at least this partition function. Take
expectations and then $\epsilon\downarrow0$. Using Jensen in
$$
 Z_J(2\lambda_s)=Z_J(\lambda_u)\,
 \mathbb E[(\lambda_s/\lambda_u)^K Z_U(\lambda_s)]
$$
and the cap to drop the factor two at cost $O(t)$ in the logarithm,
one gets at each differentiability point $u$ of a uniform limit $F$
$$
 F(s)\ge F(u)+F'(u)(s^2-u^2)/(2u).
$$
Here $F'_J(u)=b\mathbb E K/t$ converges by convexity. Thus
$P(z)=F(\sqrt z)$ is convex. Indeed, for fixed $y$ the slope
$(P(y)-P(z))/(y-z)$ is nondecreasing for $0<z<y$, by its derivative
almost everywhere and local absolute continuity. Its endpoint slopes
at one are bounded by $bd/2$ by the cap on $F'_J$. Since $P(0)=0$,
this gives (5), with uniformity by subsequences. Taking $u=x/d$ in
the one-term bound gives the stated coefficient upper bound.

## A real power of the number of completions

For a set $P$ of $j$ vertices let $C(P)$ count independent
$k$-sets containing $P$. For real $q>1$ with $\sqrt q\,x<d$,
$j/t\to y\in[0,x]$, we have
$$
 \frac1M\log\sum_{|P|=j}C(P)^q\le
 b\left[y+q(x-y)-\frac{(y+\sqrt q(x-y))^2}{2d}\right]+o(1).
 \tag{6}
$$
Set $u=(y+\sqrt q(x-y))/d$, $f=u/\sqrt q$.
For independent $P$, (5) compares the $q$th power of
$Z_{H-N[P]}(\lambda_f)$ to $Z_{H-N[P]}(\lambda_u)$ with a factor
$\exp(o(M))$. Multiply by $\lambda_u^j$ and sum over $P$. The latter
sum is at most $2^{\alpha(H)}Z_H(\lambda_u)$ by marking part of
one independent set. The former is at least
$\lambda_u^j\lambda_f^{q(k-j)}\sum C(P)^q$. Substitute (5) again.
This is the same convexity used for [two completions](union-path.md#two-consequences-of-convexity)
with the power allowed to vary.

For uniform independent $S$ of size $k$ write
$\mu(P)=\Pr(P\subseteq S)$. At the assumed count equality, subtraction
of $qh(x)$ in (6) gives
$$
 \frac1M\log\sum_{|P|=j}\mu(P)^q\le
 -(q-1)y\left[B(x)-
 \frac{b(x-y)(\sqrt q-1)}{2d(\sqrt q+1)}\right]+o(1).
 \tag{7}
$$
All errors are uniform in $0\le j\le k$ with $y=j/t$, by compactness.
In particular given $\beta'<B(x)$ choose a fixed $1<q<2$ close enough
to one to keep the bracket above $\beta'$ for every $y$.
This is where a second moment at $q=2$ can miss the threshold.

## Planting and recovering an independent set

Take $\beta<\beta'<B(x)$, $p'=t^{-\beta'}$, $p=t^{-\beta}$.
Write $P'$ for the product law at $p'$. Plant $S$ by adjoining
it to an independent draw from $P'$. Denote the resulting set by $V$,
its law by $Q$, and $A=dQ/dP'$. Then
$$
 A(V)=\frac{i_k(H[V])}{i_k(H)(p')^k},\qquad
 \mathbb E_{Q}[A(V)\mid S]=
 \mathbb E_T (p')^{-|S\cap T|}
 =\sum_{P\subseteq S}((p')^{-1}-1)^{|P|}\mu(P),
$$
where $T$ is an independent copy of $S$. Apply conditional Jensen
and subadditivity at exponent $q-1\in(0,1)$ to get
$$
 \mathbb E_Q A^{q-1}\le
 \sum_{j=0}^k(p')^{-(q-1)j}\sum_{|P|=j}\mu(P)^q
 \le \exp(o(M)).
$$
Consequently $D(Q\Vert P')\le(\log\mathbb E_Q A^{q-1})/(q-1)=o(M)$.

Fix an ordering of all vertices. Generate $V$ sequentially from $Q$,
using fresh uniform numbers and its conditional probabilities $a_i$
given earlier bits. Use the same numbers with constant threshold $p$
for $W$. The latter has product law. For $a_i>p$, binary relative
entropy satisfies
$$
 D(\operatorname{Ber}(a_i)\Vert\operatorname{Ber}(p'))
 \ge a_i\log(a_i/p')-a_i
 \ge a_i((\beta'-\beta)L-1).
$$
For $a_i\le p$ there is no loss. Thus the chain rule gives
$$
 \mathbb E|V\setminus W|=\sum_i\mathbb E(a_i-p)_+
 \le\frac{D(Q\Vert P')}{(\beta'-\beta)L-1}=o(t). \tag{8}
$$
Conditional on $V$, draw $S$ uniformly among its independent $k$-sets.
This recovers the joint planted law, and $S\cap W$ proves (2).
The step (8) uses a polynomial increase in the sampling probability.
An estimate on the scale $o(t)$ for the original log second moment
is unnecessary.

For (3), plant instead at a slightly larger fixed $x'>x$, keeping
$\beta<\beta'<B(x')$. With $Q$-probability at least $1-e^{-\epsilon M}$
we have $A(V)\ge e^{-\epsilon M}$ by change of measure. Hence $V$
contains at least $\exp((h(x')-\beta'x'-\epsilon-o(1))M)$ planted-size
sets. By (8) with high probability each can be restricted to size $k$
inside $W$. Each image has at most
$\binom{|H|}{\lfloor x't\rfloor-k}\le
 \exp((b(x'-x)+o(1))M)$ preimages. Let $x'\downarrow x$,
$\beta'\downarrow\beta$, $\epsilon\downarrow0$. Markov's inequality
using $\mathbb E i_k(H[W])=p^ki_k(H)$ gives the upper bound and also
excludes each interior size above the threshold. This proves (3)–(4).

## One sample for all the residual graphs

Fix $x<d$ with count equality, $\beta<B(x)$ and $0<\epsilon<x$.
For $0<\gamma<B(x)-\beta$,
$$
 \Pr\{\alpha(H[W])<(x-\epsilon)t\}\le
 \exp(-c t^{1+\gamma}) \tag{9}
$$
for some $c>0$ and all sufficiently large $t$.

To see this, first draw a single sample at rate $t^{-\beta-\gamma}$.
Let $Z$ denote its independence number, with $Z_i$ the value if
coordinate $i$ is set to zero. Then $0\le Z-Z_i\le1$ and
$\sum_i(Z-Z_i)\le Z$, since any fixed maximum set contains every
point whose removal decreases the optimum. Write
$\operatorname{Ent}(Y)=\mathbb E(Y\log Y)-\mathbb E Y\log\mathbb E Y$.
For independent coordinates,
$\operatorname{Ent}(Y)\le\sum_i\mathbb E\operatorname{Ent}_i(Y)$,
where the subscript averages over coordinate $i$ only. Indeed after
normalizing $\mathbb E Y=1$ this follows by the chain rule for the
relative entropy of the tilted distribution, conditioning each bit
on all others instead of its predecessors and using convexity.
For $Y=e^{-sZ}$, $0<s\le1$, bound the conditional entropy from above
by $\mathbb E_i[Y\log(Y/c_i)-Y+c_i]$ at $c_i=e^{-sZ_i}$.
The integrand is at most $Y(e^s-1-s)(Z-Z_i)$. Thus, for
$g(s)=\log\mathbb E e^{-sZ}$,
$$
 s g'(s)-g(s)\le (d+o(1))t s^2 .
$$
Integrate $(g(s)/s)'$ from zero, and use $\mathbb E Z\ge(x-o(1))t$
from (2). Markov with sufficiently small fixed $s>0$ gives failure
probability at most $\exp(-c' t)$. The union of
$\lfloor t^\gamma\rfloor$ independent samples has density at most
$t^{-\beta}$ and independent coordinates. Couple the union inside
$W$. Failure needs every sample to fail, giving (9).

In particular fix $0<u<1$ and let $P$ range over independent
$\lfloor ut\rfloor$-sets of a graph satisfying (1)'s hypotheses.
For $H_P=G-N[P]$ take $b=d=1-u$. The [fixed-size residual result](fixed-size-residuals.md#result)
gives $|H_P|=t^{1+b+o(1)}$ and count equality at every fixed
$0<x<d$ for typical $P$. Fix one such $x$ and deterministic
vanishing tolerances for the order upper bound and count lower
bound, chosen slowly enough to hold with probability tending to
one. Call those prefixes qualifying. For any fixed
$\beta<1-u-x/2$, with high probability a **single** product sample
$W$ satisfies
$$
 \forall\ \text{qualifying }P,\qquad
 \alpha(H_P[W])\ge(x-o(1))t. \tag{10}
$$
Indeed the estimates are uniform by applying the proof to any
sequence of qualifying prefixes, and there are $\exp(O(M))$
prefixes. Union bound (9) for fixed $\epsilon$, then let it decrease
slowly. The prefix itself need not lie in $W$. For
$\beta<(1-u)/2$ take $x$ arbitrarily close to $1-u$. This gives
nearly full refills from one graph of polynomially smaller order,
even if the prefix is chosen after seeing $W$ among those with the
specified order and count. Exceptional prefixes without these
properties are not covered.

## Overlap at the threshold forces a decomposition

Here take $b=d=1$, $\alpha(G)=t$, and keep each vertex with
probability $t^{-B(x)+o(1)}$, where $0<x<1$ and $B(x)=1-x/2$.
No count equality is assumed in advance. Suppose with probability
$\exp(-o(M))$ there are independent sets $S,T$ in this **same**
sample with
$$
 |S|,|T|=(x+o(1))t,\qquad |S\cap T|=(\theta x+o(1))t,
 \qquad 0<\theta<1 .
$$
Use deterministic tolerances tending to zero. Write $p_0=L/t$,
$D(A,B)=e^\to(A,B)/(p_0|A||B|)$, counting both orientations within
a set. Then the original graph contains disjoint sets $U,V$ with
$$
 \boxed{|U|,|V|=t^{2-o(1)},\qquad
 D(U,U)=1/\theta+o(1),\quad D(V,V)=1/(1-\theta)+o(1),
 \quad D(U,V)=o(1).} \tag{11}
$$
Thus in the absence of such a decomposition, intermediate overlaps
have an exponential penalty on the $t\log t$ scale. For example,
if every pair of disjoint sets of order at least $t^{2-\delta}$
has $D(U,V)\ge\delta$ for some fixed $\delta>0$, the penalty is
uniform on any compact interval of overlap fractions in $(0,1)$.
This follows by taking a subsequence of violations with tolerances
and penalty tending to zero. Under the interior profile, (1)
puts the optimum at $(x+o(1))t$ in probability at this density.
This dichotomy concerns the geometry of near-optimal solutions
at a power-law restriction, far from bounded activities.

### Entropy of the shared part

Fix the three integer sizes at cost $O(\log t)$ in the negative
log probability. Condition on success and choose a witnessing pair
by any rule. Put $P=S\cap T$, $R=S\setminus P$, $y=\theta x$.
Every possible value of a selected subset of the sample with
$zt+o(t)$ elements has conditional probability at most
$\exp((-zB(x)+o(1))M)$, since all its vertices must survive. Use this
for $S,T,P,S\cup T$. The count bound on the original graph gives
$$
 H(S)=H(T)+o(M)=(h(x)+o(1))M.
$$
As $P$ is a subset of either row, $H(P\mid S),H(P\mid T)=O(t)$.
Consequently
$$
 B(x)(2x-y)M-o(M)\le H(S,T)\le H(S)+H(T)-H(P)+O(t).
$$
The lower bound for $H(P)$ forces
$$
 H(P)=(B(x)y+o(1))M. \tag{12}
$$
It also follows that $I(S;T\mid P)=o(M)$. There is no assumption
that the two rows were drawn independently. The next argument uses
only (12), the full entropy of $S$ and $P\subseteq S$.

### Reveal the shared part faster

Order $P,R$ uniformly and independently. For $0\le i\le |P|$,
$0\le j\le |R|$ let $A(i,j)$ be the entropy of the next entry of
$P$ given both ordered prefixes of lengths $i,j$ and define $C(i,j)$
for the next entry of $R$. Use these functions only where the
entry exists. Both are nonincreasing in each index by exchangeability
and conditioning. With $i/|P|\to u$, $j/|R|\to v$ one has
$$
 \boxed{ A(i,j)/L\to 2-xu,\qquad C(i,j)/L\to 2-xv
       \qquad (0<v<u<1).} \tag{13}
$$

First verify both limits on the diagonal $u=v$.
Uniformly interleave the two orders by a word independent of
them. The uncolored result is a uniform order of $S$.
[Conditioned erasure (2)](conditioned-erasure.md#statement)
implies that at rank $l$ the next surprisal divided by $L$ differs
from $2-l/t$ by $o(1)$ in mean absolute value, uniformly on compact
interior intervals of $l/|S|$. Revealing the entire word changes the
next log probability by $o(L)$ in mean absolute value **averaged
over such an interval**. Indeed the sum of the expected log
likelihood ratios is at most the entropy of the word, $O(t)$.
The negative part has expectation at most one per step since the
reverse likelihood ratio has expectation at most one. Conditional
on the word the expected next surprisal is $A(i,j)$ or $C(i,j)$ at
the two prefix lengths specified by the word. Their fractions
concentrate at $l/|S|$ by hypergeometric sampling, and each next
color has probability bounded below. By monotonicity this proves
the diagonal limits. For instance an excess at a diagonal sequence
persists on a short fixed interval immediately to its left on all
words having both prefix lengths smaller, and a deficit persists
to its right. Either contradicts the averaged estimate.

Now $\sum_i A(i,0)=H(P)+\log |P|!$. By (12) this equals
$|P|L(2-x/2+o(1))$, the same to $o(M)$ as
$\sum_i A(i,\lfloor i|R|/|P|\rfloor)$ by the diagonal limits.
The differences are nonnegative. All entropies are at most
$\log |G|\le (2+o(1))L$, so the endpoints do not affect the
integral. Monotonicity in $i$ forces $A(i,0)/L\to2-xu$ for
each interior $u$. Squeezing proves the first assertion in (13).
For the other, use
$$
 A(i,j)-A(i,j+1)=C(i,j)-C(i+1,j)\ge0 .
$$
This common difference is the conditional mutual information
of the two next entries. Its sum over the strict lower triangle
$j<\lfloor i|R|/|P|\rfloor$ is $o(M)$ by the preceding estimate.
Thus at any fixed $u$ the total drop in $C(i,j)$ from the diagonal
to $i=\lfloor u |P|\rfloor$, summed over any compact subinterval
of $0<j/|R|<u$, is $o(M)$. For the diagonal start use
$i_j=\lceil(j+1)|P|/|R|\rceil$ so all summands lie inside the
triangle. Monotonicity in $j$ then gives the second limit in (13),
and in $i$ handles varying sequences.

### From unequal reveals to the graph

Choose $i/|P|,j/|R|$ independently uniformly on grids in
$[3\delta,4\delta]$, $[\delta,2\delta]$ for fixed small $\delta$.
Given the two prefixes let $\pi,\sigma$ be the respective next
laws. Write $E(\pi,\sigma)=\sum_{a\sim b}\pi_a\sigma_b/p_0$
with ordered pairs. The mutual information of two successive
$P$ entries, conditional on the prefixes and averaged over them,
is $A(i,j)-A(i+1,j)$. The product of the next marginals gives
edges mass $p_0 E(\pi,\pi)$, whereas the joint law forbids
them. By restriction of relative entropy to this event the
information is at least $p_0\mathbb E E(\pi,\pi)$. Likewise
for $R$ and for the mixed pair. Telescoping (13) over the rectangle
and using the $o(M)$ sum of mixed informations therefore gives
$$
 \mathbb E E(\pi,\pi)\le 1/\theta+o(1),\qquad
 \mathbb E E(\sigma,\sigma)\le 1/(1-\theta)+o(1),\qquad
 \mathbb E E(\pi,\sigma)=o(1).
$$
For the first bound the numerator of the telescoped average is
$(x\delta+o(1))L$ and the number of steps is
$(\theta x\delta+o(1))t$. The second uses the complementary fraction.

Let $\delta\downarrow0$ sufficiently slowly. Both expected next
entropies become $(2-o(1))L$. Discard atoms above $t^{-2+\eta}$
for $\eta\downarrow0$ sufficiently slowly. The discarded mass
is $o(1)$ in probability by splitting entropy over those atoms
and their complement. As in [marked class extraction](marked-sparse-cuts.md#a-single-simultaneous-realization),
choose a state with these properties, mixed density $o(1)$, and
$$
 \theta^2 E(\pi,\pi)+(1-\theta)^2 E(\sigma,\sigma)\le1+o(1),
$$
by taking at most the conditional mean on the high-probability
event. Normalize the trimmed laws, costing a factor $1+o(1)$.
At each vertex $a$ independently assign it to the first or second
class with probabilities $m\pi_a,m\sigma_a$ respectively, leaving
it unused otherwise, for $m=t^{2-\eta}/5$ using the trimmed laws.
Sizes concentrate at $m$ and ordered edge counts divided by
$p_0m^2$ have expectations exactly the corresponding densities.
Choose again a realization with typical sizes, small mixed density
and weighted sum at most $1+o(1)$. The
[class inequality (6)](residual-contacts.md#an-independence-bound-for-several-order-scales)
gives $z^TDz\ge(z_1+z_2)^2-o(1)$ for every bounded nonnegative
$z$, where $D$ is the resulting two-class density matrix.
In any subsequential limit there is equality at
$z=(\theta,1-\theta)$, an interior point. Differentiating and
using the zero mixed entry gives (11).

### The two parts have their own caps

There is a converse to the overlap implication. The following
extra feature of (11) is useful in both directions. Discarding
$o(|U|)$ and $o(|V|)$ vertices, we can require
$$
 \alpha(G[U])\le(\theta+o(1))t,\qquad
 \alpha(G[V])\le(1-\theta+o(1))t. \tag{14}
$$
In fact each bound is tight. This step uses the cap on the
original graph even when both parts are a vanishing fraction
of its vertices.

Trim vertices of either part with more than $o(p_0)$ times
the opposite order in cross neighbors, taking the tolerance to
zero slowly using (11). For any independent $I\subseteq V$,
$\sum_{w\in U}|N(w)\cap I|=o(L|U|)$. Discard $o(|U|)$ further
vertices for this test alone so every remaining contact count
$c_w$ is at most $m=o(L)$. Write $U_0$ for this test set.
Fix $0<\epsilon<1$. Keep each point of $I$ with probability
$1-\epsilon$ independently to form $I'$. Keep a point $w$ of
$U_0$ if it misses $I'$ and passes a private coin of probability
$\epsilon^{m-c_w}$. Let $Y$ be the set so obtained. Each point
survives with probability $r=\epsilon^m=t^{-o(1)}$. The two
ends of an edge have disjoint contact sets by triangle-freeness,
so $\mathbb E e(Y)=r^2 e(U_0)$. Also
$\operatorname{Var}|Y|\le |U_0|+t^3$, since at most $t$
contacts each have degree at most $t$. This is $o(r^2|U_0|^2)$.
Thus for some realization with both orders typical we have
$D(Y,Y)\le 1/\theta+o(1)$, by conditioning the expected edge
count on typical orders. The triangle-free independence bound
gives $\alpha(Y)\ge(\theta-o(1))t$ since $|Y|=t^{2-o(1)}$.
Adding $I'$ and letting $\epsilon\downarrow0$ proves the second
bound in (14). Exchange the parts for the first. Direct application
of the same independence bound to each trimmed part forces
equality in (14) and in the two internal density limits.

### Reversing the construction

Assume (11). For **every** fixed $0<x<1$ there are, with
probability tending to one, independent sets $S,T$ of sizes
$(x+o(1))t$ in one sample of density $t^{-1+x/2+o(1)}$ with
intersection $(\theta x+o(1))t$. Here the tolerances can be
chosen sufficiently slowly. Thus a pair at subexponential cost
at one threshold implies a pair with high probability at every
threshold.

After (14) choose disjoint classes $A\subseteq U$, $B,C\subseteq V$
with sizes proportional to
$c_A=\theta$, $c_B=c_C=1-\theta$, all $t^{2-o(1)}$.
Take a common scale sufficiently small, assign independently
at each vertex with the probabilities giving the desired
expected sizes, and use the same concentration and edge averaging
as before. Form $J$ on these classes by deleting all $B$–$C$
edges and keeping the others. It is triangle-free. Write
$d_*=2-\theta$. The sum of the individual caps gives
$\alpha(J)\le(d_*+o(1))t$. We can achieve
$$
 2e(J)/|J|^2\le(1/d_*+o(1))p_0
$$
since the internal contributions to the weighted numerator
are $\sum_i c_i^2/c_i=d_*$ and the retained cross contributions
are $o(1)$. The [count lower bound](independent-counts.md#a-lower-bound-for-each-coefficient)
at this average degree gives the full profile $z-z^2/(2d_*)$
for $0<z<d_*$, with (5) for the reverse bound.
Indeed at $k\sim zt$ the positive term in that lower bound
before taking the power $k/2$ is $|J|^2t^{-z/d_*+o(1)}$
or larger, whereas the subtraction is $O(t|J|)$, negligible
for $z<d_*$. Apply (4) to $J$ with $b=1,d=d_*$, taking a fixed
slightly smaller sampling probability if needed. Its optimum
in the sample is $(d_*x+o(1))t$ with high probability. In
each class separately the cap and first moment upper bound
give at most $(c_i x+o(1))t$. All three must therefore attain
their shares in one independent set of the sampled $J$.
The restrictions to $A\cup B$ and $A\cup C$ are the required
sets in the original graph. Edges deleted between $B$ and $C$
are irrelevant to both restrictions.

This proof also works with one common class and any fixed
number of private copies of the other. The general decomposition
allows both sets in (11) to have vanishing relative size.

## Overlap gap at the Ramsey ceiling

Assume now $n\sim t^2/L$, $\alpha(G)=t$ and triangle-freeness.
The stronger [weighted cut conclusion (1)](biased-deletion.md#what-is-excluded)
applies even to the possibly sublinear sets in (11). Put mass
$\theta$ uniformly on $U$ and $1-\theta$ uniformly on $V$, giving
a probability measure $\mu$ of maximum atom at most $t^{-2+o(1)}$.
Its normalized energy is
$$
 Q(\mu)=\theta^2/\theta+(1-\theta)^2/(1-\theta)+o(1)=1+o(1).
$$
Testing the weighted cut conclusion on the two indicators now
gives $\theta(1-\theta)D(U,V)=\theta(1-\theta)+o(1)$, contradicting
(11). This step uses the draft biased-deletion theorem. The
weaker order assumption $n=t^{2+o(1)}$ alone does not justify it.

Fix $0<x<1$ and $0<\epsilon<x/3$. At sampling rate $t^{-1+x/2}$
there are constants $\eta,c>0$ such that with probability at least
$1-\exp(-ctL)$ no two independent sets of sizes within $\eta t$
of $xt$ have intersection in $[\epsilon t,(x-\epsilon)t]$.
Otherwise send the two constants to zero along a subsequence,
extract a limiting overlap and apply (11).

There are many solutions on the small-overlap side. For every
fixed $0<\eta'<\min(\eta,\epsilon)$, with high probability $W$
contains $\exp(\Omega_{\epsilon,\eta',x}(tL))$ independent sets of
size $\lceil(x-\eta')t\rceil$ with pairwise intersections below
$\epsilon t$. Indeed retain each vertex of $W$ independently with
probability $t^{-\delta}$ for $0<2\delta<\eta'$. By (1) the
resulting sample admits such a set with probability tending to one,
so for typical $W$ its conditional success probability exceeds $1/2$.
For any previously chosen set the probability of retaining at least
$\epsilon t$ of its vertices is at most $2^t t^{-\delta\epsilon t}$.
Even for $\exp(\delta\epsilon tL/2)$ previous sets the union bound
is $o(1)$, proving the claim by successive choice. Each of these
sets lies in a different component under single-vertex additions
and removals constrained to the size window, since overlap with
the starting set changes by at most one per move.

## Different thresholds give almost disjoint solutions

Use one uniform random number per vertex to generate nested samples
$W_x\subset W_z$ at rates $t^{-1+x/2+o(1)}$, $t^{-1+z/2+o(1)}$,
$0<x<z<1$. For each fixed $a>0$, the probability that some
independent $(z+o(1))t$-set in $W_z$ contains at least $at$
vertices of $W_x$ is at most
$$
 \exp\big((-a(z-x)/2+o(1))M\big). \tag{15}
$$
By the first moment the expected number of such independent sets
before the intersection test is $\exp(o(M))$ or smaller. Given
$W_z$, each of their vertices survives in $W_x$ independently at
rate $t^{-(z-x)/2+o(1)}$. Union bound over the $\exp(O(t))$ choices
of which points survive, then average. Integer size windows cost
only a polynomial factor. Thus for a fixed finite list of distinct
thresholds under the full profile, **every** choice of approximate
optima at the different thresholds has pairwise $o(t)$ overlaps
with high probability. This last test uses only the upper counts
once the typical optimum is known.

## Several overlaps with one distinguished optimum

The decomposition can be made simultaneous. Keep a fixed number
of other independent sets $T_1,\ldots,T_r$ besides $S$, all of size
$(x+o(1))t$ in the same threshold sample. Partition $S$ according
to the list of $T_i$ containing each point. Prescribe the limiting
fractions of these membership patterns, keeping the positive ones
$\theta_1,\ldots,\theta_m$ (sum one). No conditions are imposed on
the intersections of the $T_i$ outside $S$. Then the following
three properties are equivalent along a sequence.

* The pattern occurs at probability $\exp(-o(M))$ at some fixed
  $0<x<1$.
* There exist disjoint sets $U_a$ of order $t^{2-o(1)}$ with
  $D(U_a,U_c)=\mathbf1_{a=c}/\theta_a+o(1)$ simultaneously and
  $\alpha(G[U_a])=(\theta_a+o(1))t$.
* The pattern occurs with probability tending to one for every
  fixed $0<x<1$, allowing sufficiently slow vanishing tolerances.

In particular a sampled solution with two alternative overlaps
partitioning it into four equal cells would require four disjoint
parts with internal densities $4p_0$ and every mixed density
$o(p_0)$. Separate two-part decompositions would not certify this.

**Minimal entropy for a chain of parts.** As before, condition
on success with all integer region sizes fixed at polynomial
cost. Call an unordered region $A$ of the sample minimal if
$H(A)=B(x)|A|L+o(M)$. Every optimum is minimal. If two regions
are minimal then so are their union and intersection, since
$$
 H(A\cup C)+H(A\cap C)\le H(A)+H(C)+O(t)
$$
by the same shared-part inequality as for (12), and the sampling
lower bounds sum to the right side up to $o(M)$. Order the
positive patterns by decreasing number of memberships, breaking
ties arbitrarily. Let $(P_a)_{a=1}^m$ be the resulting ordered list of cells
of $S$, with sizes $n_a\sim \theta_a xt$. Discard the $o(t)$
vertices of zero limiting patterns at entropy cost $o(M)$. Every
initial union of cells is minimal. Indeed within $S$ it is the
union over those patterns of the intersections of their listed
$T_i$, up to the discarded cells. The empty intersection denotes
all of $S$. Thus the chain has the minimal entropy property even
when the pattern regions are selected adaptively.

**Ordered reveal fractions.** Independently order each cell
uniformly. Let $A_a(\mathbf i)$ denote the entropy of the next
entry of cell $a$ given all ordered prefixes of lengths $i_c$.
At any $i_c/n_c\to u_c$ with $1>u_1>\cdots>u_m>0$,
$$
 A_a(\mathbf i)/L\to 2-xu_a. \tag{16}
$$
Here are details to handle the extra conditionings. The proof
on the diagonal in (13) applies with the full finite color
word. For a fixed $j$, interleave the first $j$ colors at
proportional rates with all later prefixes empty. At every
step the next entropy is at least what it would be if all
later colors were also exposed at the current proportional
rank, by monotonicity. The lower bounds sum to
$(2-x/2)L\sum_{a\le j}n_a+o(M)$ by the diagonal estimate.
This equals the actual ordered entropy of the first $j$
cells by minimality of their union, since describing their
assignment costs $O(t)$ and ordering adds $\sum_{a\le j}\log n_a!$.
For precision one can use a deterministic word merging the
entries in increasing order of their rank divided by their
cell size, breaking ties by color. The proportions at each
step then agree up to $O(1/t)$. The nonnegative gaps have
sum $o(M)$, so the same monotonicity in the proportional
rank yields the diagonal estimate for every color $a\le j$
with all later prefixes empty.

Now grow all colors together to fraction $u_m$, then the
first $m-1$ together to $u_{m-1}$, and so on. During a stage
on the first $j$ colors, conditioning on the slower colors
gives entropies between the two diagonal estimates just
proved, with those slower prefixes either empty or at the
current proportional rank. Integrating on each stage gives
the joint entropy of the ordered prefixes divided by $M$ as
$$
 \sum_{a=1}^m \theta_a x(2u_a-xu_a^2/2)+o(1).
$$
Taking secants before and after each chosen fraction inside
the strict chamber, and using monotonicity of the increments,
proves (16).

**Class extraction and converse.** Use one disjoint interval
of length $\delta$ per fraction in decreasing order, all within
$(0,(2m+1)\delta)$. Telescope (16) separately in each variable.
In its own variable the entropy drop is $(x\delta+o(1))L$,
and in any other it is $o(L)$, uniformly on the box. The
mutual information comparison following (13) gives expected
internal normalized density at most $1/\theta_a+o(1)$ and all
mixed densities $o(1)$. The same trimming, sampling and class
inequality with the vector $(\theta_a)$ give the claimed
densities simultaneously. Use a smaller common sampling
scale, for example $t^{2-\eta}/(3m)$, to fit all the classes.

Trim each class to have small cross degrees into every other
one. To bound an independent set $I$ in class $a$ take all
other classes in proportions $\theta_c$ by independent vertex
sampling at a common sufficiently small order scale
$t^{2-o(1)}$. The normalized density of their union can be
taken at most $1/(1-\theta_a)+o(1)$ by the same edge averaging,
and its mean contact into $I$ is $o(L)$ by Markov since this
already holds in each class. Apply the proof of (14) with
this union as the test set to get $|I|\le(\theta_a+o(1))t$.
For $m=1$ this is the original cap.

For the converse take one distinguished copy of each class and
one private copy for each row missing that pattern. These copies
are disjoint vertex subsets of the class, sampled in proportions
$\theta_a$ per copy at a common scale as in the two-part converse.
Remove all edges between distinct copies of the same class.
Again the sum $d_*$ of the copy weights bounds the independence
number in units of $t$, the density is at most
$(1/d_*+o(1))p_0$, and one independent set in the restricted
graph attains all the separate copy quotas with high probability.
Use all distinguished copies for $S$. For $T_i$ use the
distinguished copy exactly in classes whose pattern contains
$i$, and otherwise use its private copy. No deleted edges lie
inside any of the resulting rows. This proves the equivalence.

## A two-density exclusion test

Fix the overlap pattern with one distinguished set above. For
$0<x<1$ let $E_x(\eta)$ be the event that the product sample
at rate $t^{-1+x/2}$ contains sets of that pattern with all size
errors at most $\eta t$, comparing row sizes to $xt$ and cell
sizes to $\theta_a xt$, including the cells of limiting fraction
zero. For any fixed $0<x,z<1$ and $\epsilon>0$ there is
$c>0$ such that uniformly over triangle-free graphs of independence
number $t$ and **every coupling** of the two product samples,
$$
 \boxed{\Pr\big(E_x(c)\setminus E_z(\epsilon)\big)
             \le \exp(-c\,t\log t)} \tag{17}
$$
for all large $t$. The same statement holds with $x,z$ exchanged.
This compares existence of witnesses in the samples. It does not
claim the same vertices work in both, which (15) precludes at
distinct thresholds.

Indeed otherwise pass to a sequence of violations with $c\to0$.
The forward implication gives the simultaneous decomposition.
In the converse construction at $z$, fix a sufficiently small
constant $\delta>0$. The sum of all copy quotas is $d_*zt$.
By (9) at an interior target slightly below $d_*z$, the probability
that the optimum in $J$ falls below $(d_*z-\delta)t$ is
$\exp(-\Omega(t^{1+\gamma}))$ or less for some $\gamma>0$.
For each copy of weight $w>0$ the probability of exceeding
$(wz+\delta)t$ is at most $\exp(-\Omega(M))$ by the first
moment. In fact the exponent at $u=wz+\delta<w$ is
$u(z-u/w)/2<0$, and we may take $\delta$ small enough to have
$u<w$ for every copy. There are only finitely many copies.
Off these exceptional events each quota is attained to within
a constant times $\delta t$, so $E_z(\epsilon)$ holds.
This contradicts the lower probability of the violating event.

## Countertests and the outstanding step

The [ordered flag example](flag-link-cuts.md#a-construction-matching-the-three-intersection-scales)
is a useful control for bounded-activity statistics at four.
Its large independent classes prevent applying the all-induced
comparison (5) with the required cap. There is a different
control that obeys the cap and the sampling curve exactly to
leading order, at the price of many triangles.

Take $t$ cliques of $m=\lfloor t/L\rfloor$ vertices and include
each edge between distinct cliques independently with probability
$L/t$. The order is $\sim t^2/L$, all degrees are $(1+o(1))t$
with high probability by binomial concentration, and $\alpha\le t$
deterministically. For a sample at rate $t^{-\beta}$,
$0\le\beta<1$, with high probability each part has at least
$r=\lfloor mt^{-\beta}/2\rfloor$ survivors. Use just $r$ of them,
chosen before inspecting the cross edges. For fixed
$x<\min(1,2(1-\beta))$ and $k=\lfloor xt\rfloor$, count independent
transversals of any fixed $k$ parts. Their second moment divided by
the squared mean is at most
$$
 \sum_{j=0}^k\binom{k}{j}r^{-j}(1-L/t)^{-\binom j2}
 \le (1+t^{-(1-\beta-x/2)+o(1)})^k=\exp(o(t)).
$$
Indeed two choices agree at each selected part with probability
$1/r$ and only edges within the overlap are tested twice.
This gives success probability $\exp(-o(t))$. Conditional on
the retained vertices, expose the cross edges in $t$ independent
groups according to the earlier endpoint part. Changing one group
changes the optimum by at most one, since any independent set loses
at most one point on discarding that part. The bounded differences
inequality upgrades this to an optimum of at least $(x-o(1))t$
with high probability. The reverse bound follows from the
first moment counting all independent transversals. Thus (1)
holds jointly over the graph and sample, and hence along a
deterministic graph sequence by diagonal selection at rational
densities and monotonicity.

At the threshold $\beta=1-x/2$ the expected number of pairs of
independent $(x+o(1))t$-sets with overlap $(y+o(1))t$,
$0<y<x$, in the sample is at most
$$
 \exp\left(\left[(1-\beta)(2x-y)-x^2+y^2/2+o(1)\right]M\right)
 =\exp\left((-y(x-y)/2+o(1))M\right).
$$
Use the subset count for the union, mark the two parts at cost
$\exp(O(t))$, and test the distinct required cross edges. So
there is an exponential overlap gap. A union bound with the
binomial lower tail also excludes a sparse cut (11), since even
on disjoint sets of order at least $t^{7/4}$ the expected number
of cross edges from different parts is $\Omega(t^{5/2}L)$.
This control realizes the replacement behavior in (15) as well.
It shows why the overlap-gap alternative needs to be tested using
clique exclusion or another property absent from this model.

For the [independent-hitter test](independent-hitters.md#3-transference)
at four, suppose $G$ is $K_4$-free with $\alpha(G)<t$ at the
hypothetical factorial ceiling. Let $H=G[N(v)]$ be a typical
triangle-free link and $A$ any independent set of $at+o(t)$
vertices outside $N[v]$,
$0<a<1/3$. At density $t^{-2a+o(1)}$ the product-sample optimum
is now proved to be $(\min\{1,2(1-2a)\}+o(1))t$, strictly above
$(1-a)t$. But the actual set $F_A=V(H)\setminus N(A)$ has
independence at most $(1-a+o(1))t$. In particular every coupling
of a product sample $W$ at this density with any such choice
of $A$ loses at least
$$
 (\min\{1,2(1-2a)\}-(1-a)-o(1))t
$$
points of **every** maximum independent set in $H[W]$ with high
probability. Here $N(A)$ denotes the union of the open neighborhoods.
The two-label control in the independent-hitter note illustrates
how traces alone could impose such a loss. Coupling the two masks
by their one-vertex marginals does not justify (8) for this law.

One sufficient route at three is to force a change in *which
overlaps occur* at two fixed sampling densities. For instance
take $x=1/3$, $z=2/3$ and half overlap. It would suffice to force
the half-overlap event to vanishing tolerance at the first density
and its failure to fixed tolerance at the second with joint
probability $\exp(-o(M))$ along every proposed equality sequence.
By (17) this would contradict equality. This specific comparison
is a proposed test only. Alternatively the product construction would transfer
to four if, using the graph on the outside vertices as well as
their traces, an outside independent set could be chosen losing
strictly less than the displayed number of points from a sampled
optimum. This has not been shown. No strict saving below
$1/(k-2)!$ follows here.

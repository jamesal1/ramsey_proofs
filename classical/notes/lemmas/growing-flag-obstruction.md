# An independence obstruction in growing projective dimension

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Problem and comparison](../targets/growing-flags.md).
Mathematical draft, not independently verified. All logarithms are natural.

Use either ordered construction of [Bradač, §§2.4–2.5](https://arxiv.org/pdf/2605.28793)
in projective dimension $d$ over $\mathbb F_q$. The positions are pairs
$(a_i,H_i)$ of a point and a hyperplane. For $i<j$ the rules are

* **Incident** ($a_i\in H_i$). Join if $a_i\in H_j$ and $a_j\notin H_i$.
  Set $k=d+1$.
* **Nonincident** ($a_i\notin H_i$). Join if $a_i\in H_j$. Set $k=d+2$.

Both graphs are $K_k$-free. In the incident case the preceding
hyperplane contains the preceding points of a clique and misses the
new one, and the last hyperplane contains the entire independent
vector system. In the nonincident case the new hyperplane itself
separates the new point from its predecessors. In either case positions
with a common point or with a common hyperplane form an independent set.

The use of groups in reverse time at several scales comes from
[Cinna Davis's project, flag obstruction](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/flag-obstruction/).
Here groups agree only on a smaller space. We use different spaces
in successive intervals, and allow quadratic cost inside an interval.
This works below the length at which identical hyperplanes have to repeat.

## Statement

Let $D=d\log q$, with $d,q\to\infty$. Let $R\ge1$ be an integer with
$$
 100R\le d,\qquad 100R^2\le q,\qquad
 R\log(d+R+2)+\log(qDR)\le D/(1000R).
 \tag{1}
$$
For **every** ordered list of length
$N\ge \exp(D-D/(100R))$, even with repetitions, either rule gives
$$
 \alpha(G)\ge c qD\log(1+R)
 \tag{2}
$$
for an absolute $c>0$ and all sufficiently large parameters. Edge
deletions preserve this conclusion. For example if $d$ and $q$ are
polynomially related and $N\ge q^d e^{-Cd}$ for fixed $C>0$, we can
take $R=\lfloor\log q/(200(C+1))\rfloor$.

## Building groups

Assume both label multiplicities are at most $M=qDR$, as otherwise
we are done. Put $h=\lfloor d/(20R)\rfloor$, and choose a uniformly
random nested sequence of projective subspaces
$$
 V_0\subset V_1\subset\cdots\subset V_R,\qquad
 \dim V_r=d-(R-r)h.
$$
Use $R$ consecutive disjoint intervals of length $\lfloor N/R\rfloor$,
increasing in time. In interval $r$ keep the positions with $a_i\in V_r$.

Here are details ensuring one chain works for all intervals. Write
$Q_j=(q^{j+1}-1)/(q-1)$. For $v=\dim V_r$ the mean count is
$\mu_r=\lfloor N/R\rfloor Q_v/Q_d\ge q^v e^{-D/(100R)}/(4R)$.
Two distinct point labels are negatively correlated or independent
under this test since their joint retention probability is
$Q_v(Q_v-1)/(Q_d(Q_d-1))$. Thus the variance is at most $M\mu_r$.
The expected number retained with $V_{r-1}\subset H_i$ is
$O(q^{-\dim V_{r-1}})\mu_r$. Indeed conditional on retaining the
point, a random $V_r$ lies in its specified hyperplane with probability
at most $O(q^{-v})$, by counting hyperplanes through the point and
through the space. Otherwise $H_i$ cuts out a fixed hyperplane of
$V_r$, and a uniform $V_{r-1}$ inside $V_r$ lies in it with probability
$Q_{v-\dim V_{r-1}-1}/Q_v$. Chebyshev, Markov and a union bound give
a chain with at least $\mu_r/4$ usable positions in every interval.

Group these positions by the hyperplane $H_i\cap V_{r-1}$ of
$V_{r-1}$. There are at most $2q^{v-h}$ labels. From each class
repeatedly extract an independent group of $r$ positions while at
least $(d+R+2)^R$ remain. This suffices by the ordinary binomial Ramsey
bound $R(k,r)\le\binom{k+r-2}{r-1}$ (use singletons at $r=1$).
The total left over is at most
$$
 2q^{v-h}(d+R+2)^R=o(\mu_r)
$$
by (1) and $h\ge d/(25R)$. Consequently each interval starts with
at least $e^{.9D}$ disjoint groups. We need no control on the order
within or between groups of the same interval.

## Keeping all earlier pools large

We use one consequence of projective incidence. For any multiset of
$W$ point labels of maximum multiplicity $M$, at most
$$
 4 q^{d+1}M/W
 \tag{3}
$$
hyperplanes contain more than $2W/q$ of them. The dual estimate also
holds. Indeed the incidence matrix times its transpose equals
$q^{d-1}I+Q_{d-2}\mathbf1\mathbf1^\top$. The squared deviations
from the mean sum to at most $q^{d-1}MW$, and the mean is at most
$W/q$. We allow the extra factor four in (3).

Work in order $R,R-1,\ldots,1$. In interval $r$ pick
$$
 m_r=\left\lfloor\eta qD/r^2\right\rfloor,\qquad \eta=10^{-3},
$$
groups successively. Call the remaining candidates in each interval
its pool. As long as all active pools have at least $e^{.7D}$ groups,
choose a group in the current pool such that

* each of its hyperplanes hits at most a $2/q$ fraction of the point
  positions in **each** active pool, including its own,
* each of its points lies on at most a $2/q$ fraction of the
  hyperplane positions in the current pool.

Indeed (3) and the original multiplicity bound disqualify at most
$4(R+1)q^{d+1}M^2 e^{-.7D}=o(e^{.7D})$ groups, since the groups
are disjoint. The pools can be arbitrary subsets after all prior steps.

Remove the chosen group and every other group in the current pool
having a cross incidence in either direction with it. The fraction
lost is at most $4r^2/q+e^{-.7D}\le5r^2/q$. For any earlier pool
$s<r$ remove groups with a point on a chosen hyperplane. All its
points are in $V_s\subseteq V_{r-1}$, so **one** of the chosen
hyperplanes tests them all. The loss is at most $2s/q$ of that pool.
This ensures independence across intervals because all their edges
require the forward incidence.

For a pool $s$, the total decrease of its log size before and during
its turn is at most
$$
 \frac{4s}{q}\sum_{r>s}m_r+\frac{10s^2}{q}m_s
 \le 14\eta D
$$
using $-\log(1-x)\le2x$ and $\sum_{r>s}r^{-2}\le1/s$.
This rules out a first drop below $e^{.7D}$. The number of positions
selected is at least $(\eta/2) qD\sum_{r=1}^R 1/r$, proving (2).

## Field sizes for two growing parameters

Let $k,r=t/k\to\infty$, and put
$b=r/\log r$ and $Y=\min(\log k,\log\log r)$. For either rule and
any fixed $0<\delta<1$, there is a constant $A=A(\delta)$ such that
$$
 q\le b^{2-\delta},\quad \alpha(G)<t
 \quad\Longrightarrow\quad
 N< t(A b/Y)^{k-2}.
 \tag{4}
$$

Suppose otherwise, with $A\ge1$ to be chosen. Put $B=b/Y$ and
$D=d\log q$. We have $N\le 4t q^{k-2}$ in both cases. For the
nonincident rule count the positions at a point. For the incident
rule choose a uniform projective line and keep the positions whose
point is on the line and whose hyperplane does not contain it.
They are independent because each retained trace is just its own
point. The retention probability is
$(Q_1/Q_d)(1-Q_{d-2}/Q_{d-1})\ge q^{1-d}/4$.
This small distinction matters when $k$ grows slowly.
Thus $q\ge (1-o(1)) A B$ and $\log q\asymp\log r$.
First we show $q\le C_\delta b$. In any remaining
pool of at least $W_0=B^{(1-\delta/4)k}$ positions, both applications
of (3) with $M=t$ exclude fewer than the whole pool, since
$q^{d+1}t^2=o(W_0^2)$. Select a position good in both directions,
discard it and all cross incidences, and repeat. Each step removes
at most a $5/q$ fraction. This yields at least
$\lfloor(q/10)\log(N/W_0)\rfloor$ independent positions. Since
$\log(N/W_0)\ge(\delta/8)k\log r$ eventually, this forces the
claimed inequality.
In particular $D-\log N\le k\log(C_\delta Y)$, using $q<t$.
Now use (2) with $R=\lfloor\min(d^{1/4},\sqrt{\log q})\rfloor$.
For (1), $R^2\log(d+R+2)=o(D)$ and $R\log(qDR)=o(D)$.
Also $D/(100R)$ dominates the last shortfall and $\log(1+R)\gg Y$.
We obtain $t>c q k\log r\, Y$, contradicting
$q\ge(1-o(1))A B$ for sufficiently large $A$.

## Uniform random lists over arbitrarily large fields

For **independent uniform** pairs with the prescribed diagonal relation,
(4) holds with probability tending to one even without a field ceiling.
It suffices to handle $q>b^{3/2}$, with $A$ chosen for $\delta=1/2$.
Process the list backwards in $t$ disjoint consecutive blocks of
$\lfloor N/t\rfloor$ positions. Keep the set $S$ of points outside
all previously selected hyperplanes. In each block seek one pair
with $a\in S$ and $|S\cap H|\le 4|S|/q$.
Given $a\in S$, the expected intersection size is at most
$1+|S|/q$ since every other fixed point belongs to $H$ with
probability at most $1/q$ in either model. For the nonincident rule
this follows by normalizing the linear functional to be one on a
representative of $a$. For the incident rule use $Q_{d-2}/Q_{d-1}$.
Throughout successful steps,
$$
 |S|/Q_d\ge (1-4/q)^t\ge e^{-8t/q},
 \qquad t/q=o(k\log r).
$$
In particular $|S|\ge q$. Markov gives success probability at least
$e^{-8t/q}/2$ per trial, conditional on the previous blocks. The
failure probability is at most
$t\exp(-\lfloor N/t\rfloor e^{-8t/q}/2)=o(1)$.
The selected points avoid all later hyperplanes.

This last conclusion concerns typical lists in their sampled order.
For deterministic lists above the mixing range the argument leaves
open exceptional incidence patterns.

## Sparse edits at the proposed scale

Here is a variant for attempts to change the adjacency rule. Let
$k,t/k\to\infty$, $b=(t/k)/\log(t/k)$, $N=t b^{k-2}e^{O(k)}$
and $q\ge c_0 b$ for a fixed $c_0>0$. Fix $0<\xi<1$.
Allow a graph $J$ on the list to have up to $N^{2-\xi}$ edges $i<j$
with $a_i\notin H_j$. All other edges may be chosen freely, including
both mutual incidences and arbitrary deletions. Require $J$ to be
$K_k$-free. Then $\alpha(J)\ge t$ in each of these settings.

1. For $q\le b^{2-\delta}$ it suffices that the largest point or
   hyperplane multiplicity is $N^{o(1)}$.
2. For independent uniform pairs over any such $q\ge c_0 b$, the
   conclusion holds with high probability **simultaneously** for all
   these edits, even if chosen after seeing the sample.

We count exceptions to the forward test as in the
[fixed-dimensional repair question](flag-repair.md). Discard positions
with exceptional degree above $N^{1-\xi/2}$, at most $2N^{1-\xi/2}$
positions. After any selection, each chosen position can spoil at
most $N^{1-\xi/2}$ additional groups per pool.

For the first setting apply the single-position argument of (4) down
to $W_0=N^{1-\min(\delta,\xi)/8}$. Indeed
$q^{d+1}N^{o(1)}=o(W_0^2)$, and the extra proportion removed per
step is at most $N^{1-\xi/2}/W_0=o(1/q)$.
If $\alpha(J)<t$ this again forces $q=O_{\delta,\xi}(b)$.
Hence $D=\log N+O(k)$ and $\log N\sim k\log b$.
In the nested subspace proof take the same $R$ as in (4), but set
$h=\lfloor \xi d/(100R)\rfloor$. Now
$h\log q\gg_\xi D/R$ dominates both $O(k)$ and $R\log(d+R+2)$.
Consequently the initial pools have size at least
$N^{1-\xi/40}$, using the variance argument with $M=N^{o(1)}$
and extracting the independent groups in $J$ by the binomial bound.
Use stopping threshold $N^{1-\xi/8}$ and $\eta=10^{-4}\xi$.
The additional proportion lost in any step is at most
$R N^{-3\xi/8}=o(1/q)$, and the incidence exceptions in (3) still
disqualify a negligible fraction of the groups. The total decrease
in log size is at most $20\eta D$ (use losses $6r^2/q$ and $3s/q$
in place of $5r^2/q$ and $2s/q$). Thus (2) holds with a constant
depending on $\xi$. Since $q\ge c_0 b$ and $R\to\infty$, it gives
more than $t$ positions.

For the second setting both multiplicities are $N^{o(1)}$ with high
probability. Each marginal is uniform on $Q_d\ge N^{1-o(1)}$ labels.
Condition on any one slot and use the binomial tail for its number of
matches, then take a union bound over the $N$ slots and both sides.
This settles $q\le b^{3/2}$. For larger fields strengthen the backward
block argument. For each block and any choice of at most $t$ indices
in later blocks, first expose just those later pairs. If their uncovered
set has fraction at least $e^{-8t/q}$ then the expected number of
usable positions in the current block is at least
$\lfloor N/t\rfloor e^{-8t/q}/2=N^{1-o(1)}$.
The independent trials and a Chernoff bound ensure at least
$N^{1-\xi/4}$ usable positions simultaneously in every such test,
since the number of tests is at most $t(t+1)N^t$ and
$t\log N=N^{o(1)}$. Even after the initial degree trimming and
avoiding all exceptional neighbors of previously chosen positions,
at most $(2+t)N^{1-\xi/2}$ of these candidates are disallowed.
The backward selection therefore still succeeds.

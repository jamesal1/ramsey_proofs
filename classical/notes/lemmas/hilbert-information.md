# Predicting Hilbert vectors before choosing their joint law

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Sharpness](feature-lower-bound.md) · [Information identity](square-root-information.md#a-one-observation-information-identity)

**Mathematical draft for review.** All logarithms are natural.

**Prior work.** The [literature comparison and short proof](hilbert-prior-art.md)
derive the upper bound, even in root mean square, from
[Boedihardjo, Strohmer and Vershynin, Theorem 4.1](https://arxiv.org/pdf/2301.02705#page=5).
The transcript argument below is an alternative proof. Priority for the
matching lower bounds remains open.

## Theorem

Fix a budget $H\ge1$. For each probability distribution on the unit
ball of a real separable Hilbert space choose a **deterministic partition**
into at most $\lfloor e^H\rfloor$ measurable cells. Predict a vector by
the mean in its cell. The partitions can be chosen, each using its own
distribution alone, so that the following holds simultaneously.

Take any two such random vectors $X,Y$, possibly in different spaces.
Choose **any joint law** with those marginals and **any bilinear form**
$B$ of norm at most one. Write $\widehat X,\widehat Y$ for the two
predictors. Then
$$
 \boxed{\displaystyle
 \mathbb E\left|B(X-\widehat X,Y-\widehat Y)\right|
 \le A\min\left\{1,\sqrt{\frac{1+I(X;Y)}{H}}\right\}}
 \tag{1}
$$
for a universal constant $A$. The two distributions can be identical
with the same partition. No dimension, density cap or choice of
coordinates enters the estimate.

For example, take two distributions on square-integrable functions
with each function of norm at most one. Integrating products under
any coupling of their argument spaces gives such a $B$ by Cauchy-Schwarz.
One may center the functions first since centering is a contraction.
The [sparse counterexample](feature-information.md) allows individual
norms to grow. Its bounded first moments alone cannot substitute for
the norm hypothesis here.

The key choice is to **keep the two cell labels out of the common
observations**. Each side uses its own label privately to predict.
The other side's label never has to be communicated.

## Partitions that resist further prediction

First use finitely supported laws. For each marginal maximize over
deterministic partitions $Z=Z(X)$ with $m$ nonempty cells
$$
 \mathbb E\|\mathbb E[X\mid Z]\|^2-\frac{\log m}{H}.
$$
This maximum exists. The first term is at most one and the constant
partition scores at least zero, so $\log m\le H$. Put
$U=(X-\widehat X)/2$, and similarly $V=(Y-\widehat Y)/2$. Both lie
in the unit ball. For **any** randomized message $L$ with at most $N$
values, under any extension of the marginal law,
$$
  \mathbb E\|\mathbb E[U\mid L]\|^2
  \le\mathbb E\|\mathbb E[U\mid Z,L]\|^2
  \le\frac{\log N}{4H}. \tag{2}
$$
For a deterministic message the second inequality follows by comparing
the partition with its refinement by $L$ and using the Pythagorean
identity for the change in conditional mean. For a randomized message
simulate its law given $X$ using independent randomness. Reveal this
randomness as well, which can only increase the left prediction energy,
and apply the deterministic bound for each fixed seed. The same
argument works for $V$ separately.

## Bounded signs representing the bilinear form

We give details of [Krivine's tensor trick](https://www.stat.uchicago.edu/~lekheng/work/elementary.pdf#page=12)
to make the reduction explicit. For the finitely many possible values
$u,v$, there is a common finite probability space with law $\xi$ and
mean-zero signs $p_u,q_v$ such that
$$
 \mathbb E_\xi p_u q_v=B(u,v)/\pi . \tag{3}
$$
Write $B(u,v)=\langle u,Tv\rangle$ for a contraction $T$. For odd
$j\ge1$ use the direct sum of the tensor powers $u^{\otimes j}$ and
$(Tv)^{\otimes j}$ with respective coefficients
$\sqrt{2^{-j}/j!}$ and $(-1)^{(j-1)/2}\sqrt{2^{-j}/j!}$.
Each squared norm is at most $\sinh(1/2)<1$. Pad the two families
to unit length along mutually orthogonal extra directions. Their
cross inner products are $\sin(B(u,v)/2)$. Take signs of projections
onto a standard Gaussian in the span of the finitely many resulting
vectors. Two unit vectors at angle $\phi$ give opposite signs with
probability $\phi/\pi$ by rotation invariance. This proves (3), and
only the finite sign pattern needs to be retained.

## A common experiment

Let $S$ be the sign of $B(U,V)$, taking $+1$ at zero. Then
$I(X;Y\mid S)\le I(X;Y)+\log 2$ by the chain rule.
Condition on $S$ and put
$$
 h_x=1+p_{U(x)}/2,\quad g_y=1+S q_{V(y)}/2,\quad
 D_{xy}=\mathbb E_\xi h_xg_y .
$$
On the actual pairs $D_{XY}=1+|B(U,V)|/(4\pi)$. Given the pair,
sample $n$ independent observations with density $h_Xg_Y/D_{XY}$
relative to $\xi$. Each density is at most $9/4$.

Let $F_j$ consist of $S$ and the first $j$ observations. Conditional
on this history, replace the joint law of $X,Y$ by the product of
its two conditional marginals to evaluate the average normalizer.
By (3) it is
$$
 \bar D_j=1+\frac{S}{4\pi}
 B(\mathbb E[U\mid F_j],\mathbb E[V\mid F_j]).
$$
The [one-observation inequality](square-root-information.md#a-one-observation-information-identity)
gives
$$
 \mathbb E[\log D_{XY}-\log\bar D_j]
 \le I(X;Y\mid F_j)-I(X;Y\mid F_{j+1}).
$$
Indeed the comparison law multiplies the product of the conditional
marginals times $\xi$ by $h_xg_y/\bar D_j$. Its endpoints are independent
given the observation. Expanding relative entropy to this law in two
orders gives the displayed inequality.

Use $\log(1+t)\ge t/2$ for $0\le t\le1$, $\log s\le s-1$ and
$2|B(u,v)|\le\|u\|^2+\|v\|^2$. The prediction energies increase with
the history. Summing and dropping the final information gives
$$
 \mathbb E|B(U,V)|\le
 \frac{8\pi(I(X;Y)+\log 2)}{n}
 +\mathbb E\|\mathbb E[U\mid F_n]\|^2
 +\mathbb E\|\mathbb E[V\mid F_n]\|^2. \tag{4}
$$

## Compressing the observations

The alphabet of each observation could be huge. Put $D_*=(9/4)^n$.
Draw a public list of $k=\lceil nD_*\rceil$ independent proposals
from $\xi^n$, independently of the pair. Accept each with probability
equal to its target density divided by $D_*$, using fresh coins,
and use the first acceptance. For each pair success has the same
probability $p=1-(1-1/D_*)^k\ge 1-e^{-n}$, and conditional on success
the accepted observations have exactly the desired law.

Send only $S$ and the first accepted index or a failure symbol.
For each fixed public list this message has at most $2(k+1)$ values
and the input marginal is unchanged. By (2) the energy of predicting
$U$ from the message and list is at most $\log(2(k+1))/(4H)$ after
averaging over lists. On success these data determine $F_n$, and
the success event has constant conditional probability. Thus
$$
 p\,\mathbb E\|\mathbb E[U\mid F_n]\|^2
 \le\frac{\log(2(k+1))}{4H}=O(n/H).
$$
The same proof applies to $V$. Taking
$n=\lceil\sqrt{H(1+I(X;Y))}\rceil$ in (4) and undoing the factors of
two proves (1) for finite information. The trivial bound by four
covers infinite information and supplies the constant cutoff.

## Choosing a test after seeing both samples

For any menu of $L\ge1$ bilinear forms $B_1,\ldots,B_L$ of norm at
most one, the **same partitions** satisfy
$$
 \mathbb E\max_{\ell\le L}|B_\ell(X-\widehat X,Y-\widehat Y)|
 \le A'\min\left\{1,\sqrt{\frac{1+I(X;Y)+\log L}{H}}\right\}.
$$
Choose the first maximizing index on the pair and include it with
the sign in $F_0$. The initial conditional information is at most
$I(X;Y)+\log(2L)$. Given this index, use its own sign representation
and public list. Draw all lists independently of the pair in advance.
The transmitted alphabet grows by a factor of $L$, so the energy
bound is now $O((n+\log L)/H)$. Choose
$n=\lceil\sqrt{H(1+I(X;Y)+\log L)}\rceil$. When the numerator inside
the square root in the displayed estimate is at most $H$, the added
term $\log L/H$ is absorbed by that estimate. Otherwise use the
trivial bound. The approximation below works uniformly over the menu
since the pointwise change of the maximum is bounded by the maximum
of the changes.

## General distributions and sharpness

Approximate each vector by a finite-valued measurable function of
itself in the unit ball with mean norm error at most $1/H$. This is
possible by separability and boundedness. Lift its partition and
recompute cell means. Conditional averaging is contractive in mean
norm, so each residual changes by at most $2/H$ in mean norm.
All residual norms are at most two. The change in (1) is therefore
at most $8/H$ uniformly in the coupling and form, and information
cannot increase upon applying the two finite maps.

For the [matching example](feature-lower-bound.md) take the vector
$X/\sqrt d$ for a row of independent uniform signs. Use
$B(u,v)=\langle Pu,Pv\rangle$ with $P$ projection off the constants.
The displayed density cap $e^R$ there implies $I(X;Y)\le R$, and
every partition here has label entropy at most $H$. Thus the worst
error under $I(X;Y)\le R$ has order
$\min\{1,\sqrt{(1+R)/H}\}$, using the example at $R=H$ for larger
budgets. Even a single fixed bilinear form suffices for this lower bound.
The [block sign construction](feature-lower-bound.md#sharpness-for-a-menu-of-tests)
also matches the dependence on $\log L$ for a menu of forms.

## Local verification

The exact diagnostic
uses two signed coordinate directions, the coordinate axis as a
private cell label and a public list of three proposals. For this
small example it uses the two coordinates of a random sign vector
directly, so the sign representation has a different scale from (3).
Over all 64 lists, the recovered law on success is exactly the target
law times $604/729$. On both sides the energy of this recovered
subprobability is at most the energy given the public list and
message, which in turn is at most the energy with the private label
also revealed. job `hilbertinfo1216a` exited 0.
This checks the compression step on a finite example.

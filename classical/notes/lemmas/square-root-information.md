# A square-root bound for shared features

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Two-table formulation](feature-information.md) · [Ramsey application](square-root-ramsey.md)

**Mathematical draft for review.** This improves the exponent in the
two-table formulation from $1/3$ to $1/2$. It keeps the separate
predictors and allows both row and column pairings to be chosen after
the predictors. The new step is the information identity (3) below.
All logs are natural.

## Statement

A table has row law $\mu$ on $X$, column law $\lambda$ on $I$, and a
nonnegative feature $a_x(i)\le M$. Take $C\ge2$, $H$ large, $M\ge1$
and $\log M\le H/100$. We require $\int a_x\,d\lambda\le C$ almost
surely and
$$
 \lambda\{i:\mathbb E_{x\sim\mu'}a_x(i)>C\}\le e^{-H/2}
 \quad\text{whenever }\mu'\le e^{10H}\mu . \tag{1}
$$
This follows from the rectangle hypothesis of the [two-table
draft](feature-information.md#statement) by conditioning the column
law on the exceptional set. In the finite proof only (1) is used.
For general probability spaces assume that rectangle hypothesis, to
pass to finite partitions.

There is a randomized label $Z$ assigned to a row $X$ by a channel
chosen for this table alone. It can have at most $\lceil e^{2H}\rceil+1$
labels, with $P(z|x)\le e^{H/4}\rho(z)$ for a reference probability
$\rho$. Under its original labeled law $\alpha$
define
$$
 A_z=\mathbb E[a_X\mid Z=z],\quad
 r_{xz}=\mathcal P_\lambda(a_x-\min(A_z,C)),\qquad
 \mathcal P_\lambda f=f-\mathbb E_\lambda f .
$$
For another table $(Y,\nu;J,\kappa;b)$ with the same parameters, use
its own label $W$, law $\beta$, prediction $B_w$ and residual $s_{yw}$.
The tables may be identical. Couple the columns by **any** law $\xi$
with marginals $\lambda,\kappa$. On this common space write
$K(x,z,y,w)=\langle r_{xz},s_{yw}\rangle_\xi$, lifting by projections.

For every nonnegative measure $\pi$ on labeled row pairs with
$\pi_{XZ}\le\alpha$, $\pi_{YW}\le\beta$ and
$\pi\le e^R\alpha\otimes\beta$, $R\ge0$, we have
$$
 \boxed{\displaystyle
 \int K_+\,d\pi\le O_C\left(\sqrt{\frac{(1+R)\log(2M)}H}\right).
 } \tag{2}
$$
Here $(1+R)\log(2M)\le c_C H$ for a sufficiently small fixed $c_C>0$.
The same predictors work simultaneously for all these tests. The
positive part is taken **after** integrating over columns but **before**
averaging over the labeled row pairs. This is a one-sided result.

The [random sign example](feature-lower-bound.md) shows that for
$M=C=2$ the dependence $\sqrt{(1+R)/H}$ is sharp up to constants
for these predictors, even with identical column matching. Whether
$\sqrt{\log(2M)}$ is needed for growing $M$ remains open.

A deterministic version uses $u_x=\mathbb E[\mathcal P_\lambda
\min(A_Z,C)\mid X=x]$ and the corresponding $v_y$. These are centered
and bounded in absolute value by $C$. For any admissible pairing of
the unlabeled rows, draw independent labels conditional on the rows.
By Jensen, (2) bounds the positive part of the inner product of
$\mathcal P_\lambda a_x-u_x$ and $\mathcal P_\kappa b_y-v_y$ as well.

## A one-observation information identity

Take any joint law $P$ of two finite random variables $X,Y$. For
strictly positive functions $h_x,g_y$ on a common probability space
with law $\xi$, set
$$
 D_{xy}=\langle h_x,g_y\rangle_\xi,\quad
 \bar h=\mathbb E h_X,\quad \bar g=\mathbb E g_Y,\quad
 \bar D=\langle\bar h,\bar g\rangle_\xi .
$$
Given $X,Y$, draw $J$ with density $h_X g_Y/D_{XY}$ relative to $\xi$.
For finite spaces with all functions finite,
$$
 \boxed{\displaystyle
 \mathbb E\log D_{XY}-\log\bar D
 \le I(X;Y)-I(X;Y\mid J).} \tag{3}
$$
In fact define a comparison law $Q$ by drawing $J$ with density
$\bar h\bar g/\bar D$ and then drawing the endpoints independently
with laws $P_X(x)h_x(J)/\bar h(J)$ and $P_Y(y)g_y(J)/\bar g(J)$.
In the likelihood ratio for the triple the two feature factors cancel,
giving
$$
 {\rm KL}(P_{XYJ}\Vert Q)
 = I(X;Y)-\mathbb E\log D_{XY}+\log\bar D .
$$
By the chain rule this equals $I(X;Y\mid J)$ plus
$$
 {\rm KL}(P_J\Vert Q_J)
 +\mathbb E_J\left[
 {\rm KL}(P_{X|J}\Vert Q_{X|J})+
 {\rm KL}(P_{Y|J}\Vert Q_{Y|J})\right].
$$
This proves (3), including its direction, under any fixed conditioning
history. No independence of $X,Y$ was assumed.

The [earlier transcript proof](edge-information.md#sampling-the-two-endpoints-together)
discarded the endpoint divergences before bounding the output law.
Keeping both gives a payment involving only the product of the
predicted means. There is no fourth-order error per observation.
We can use a fixed tilt because we select positive bounded $K$ before
starting the experiment.

## Preparing each predictor

Here are the details of the [penalized channel argument](feature-information.md#choosing-the-predictor-before-the-pairing)
used in the proof. Work first on finite tables. Say the channel has
cost $l$ if $P(z|x)\le e^l\rho(z)$ for some reference probability
$\rho$. Set $\mathcal E=\mathbb E\|A_Z\|_2^2$. For cost at most $H$,
labels with probability below $e^{-H}\rho(z)$ have total mass at
most $e^{-H}$. Other posterior densities relative to $\mu$ are at
most $e^{2H}$. Therefore (1) gives
$$
 \mathcal E\le C^2+1,\qquad
 \mathbb E\|A_Z-\min(A_Z,C)\|_2^2
 \le M^2(e^{-H}+e^{-H/2}) . \tag{4}
$$
Choose a finite channel within $1/H$ of the supremum of
$\mathcal E-16(C^2+1)l/H$ over costs $0\le l\le H$. Comparison to
the constant channel gives $l\le H/8$ eventually. Thus any refinement
retaining the label at cost at most $l+d\le H$ satisfies
$$
 \mathbb E\|\mathbb E[a_X|Z']-A_Z\|_2^2
 =\mathcal E'-\mathcal E\le O_C((1+d)/H). \tag{5}
$$
The finite alphabet reduction in the two-table argument can also be
used here. It changes $l$ by at most $\log 2$ and the optimization
error to $O_C(1/H)$, leaving (5) valid with $l\le H/4$.
The other table is treated independently.

## The pairing argument

Put $\delta=\sqrt{(1+R)\log(2M)/H}$. By taking $c_C$ small we may
suppose $R\le H/16$. Discard pairs with $K\le0$ and those with
$K>10C^2$. The latter cost exponentially little. Indeed for each
$x$, the set of $y$ with $\langle a_x,b_y\rangle_\xi>C^2+1$ has
$\nu$-mass below $e^{-10H}$, since otherwise (1) applied on that
set gives a mean inner product at most $C^2+M^2 e^{-H/2}$.
Now $|r_{xz}-a_x|,|s_{yw}-b_y|\le2C$ and the row means are at most
$C$. Thus $K\le10C^2$ outside this exception, and the integral over
the exception costs at most $e^{R-10H}(M+2C)^2$.

Let $m$ be the remaining mass. If it is below $e^{-H/4}$ we are done.
Normalize the restriction to a law $P_*$. Set
$$
 \epsilon=1/(4C),\quad n=\lceil(1+R)/\delta\rceil,\quad
 h=1+\epsilon r_{XZ},\quad g=1+\epsilon s_{YW}.
$$
These densities have values between $1/2$ and $2M$.
Given the labeled pair, sample $n$ independent column pairs with
density $hg/D$ relative to $\xi$, where
$D=1+\epsilon^2 K$. Let $H_j$ denote both labels and the first $j$
observations, and $F=H_n$. Under this experiment define
$$
 G_X=\mathbb E_*\|\mathbb E_*[a_X|F]-A_Z\|_2^2,\quad
 G_Y=\mathbb E_*\|\mathbb E_*[b_Y|F]-B_W\|_2^2 .
$$

Apply (3) conditionally on $H_j$, for $0\le j<n$. Both labels are
known, so $h$ and $g$ depend on one unknown endpoint apiece.
The product normalizer for the predicted means is exactly
$$
 \bar D_j=1+\epsilon^2
 \langle\mathbb E_*[r_{XZ}|H_j],\mathbb E_*[s_{YW}|H_j]\rangle_\xi.
$$
We have $\log D\ge\epsilon^2 K/2$ since $0<\epsilon^2 K\le10/16$.
Also $\log\bar D_j\le\bar D_j-1$ and the inner product is bounded
above by half the sum of squared norms. By conditional Jensen and
contraction of centering,
$$
 \mathbb E_*\|\mathbb E_*[r_{XZ}|H_j]\|_2^2
 \le 2G_X+2 M^2(e^{-H}+e^{-H/2})/m .
$$
Here we used (4) and the fact that the new labeled marginal is
dominated by $\alpha/m$. The error is exponentially small even after
normalization. The same holds on the other side.

Sum over $j$. The information differences telescope, starting from
$$
 I_*(X;Y|Z,W)\le I_*((X,Z);(Y,W))\le R+\log(1/m)
$$
by comparison with $\alpha\otimes\beta$. Conditional independence of
the labels given the rows is unnecessary. Dropping the final
nonnegative information gives
$$
 m\,\mathbb E_* K\le O_C\left(
 \frac{mR+m\log(1/m)}n+mG_X+mG_Y+e^{-\Omega(H)}\right). \tag{6}
$$

To refine the first channel, start with $(X,Z)\sim\alpha$. Given
$x,z$, use the conditional subprobabilities
$mP_*(x,z,y,w)/\alpha(x,z)$ for success with other row and label
$y,w$. These sum to at most one. Generate the transcript on success.
Retain the old label and the flag, appending $W$ and the transcript
on success. This branch has mass $m$ and the conditional law of the
experiment. The left side of (5) is at least $mG_X$.
Use the old reference times a fair flag, appending the original
marginal $\beta_W$ and $\xi^n$ on success. Before the transcript the
success mass with label $w$ given $x,z$ is at most $e^R\beta_W(w)$.
Each observation costs at most $\log(4M^2)$ since $D\ge1$. Thus
$$
 d=\log 2+R+n\log(4M^2)=O(\delta H).
$$
This fits the budget $l+d\le H$ for sufficiently small $c_C$.
Interchanging the tables gives the same cost on the other side.
Equation (5) now gives $m(G_X+G_Y)=O_C(\delta)$, even when the two
channels coincide, since each proposed refinement is tested separately.
As $m\log(1/m)\le1/e$ and $(1+R)/n\le\delta$, (6) proves (2).

For general probability spaces, impose the rectangle hypothesis and
apply the [finite approximation argument](feature-information.md#general-probability-spaces).
In brief, approximate each table in product $L^1$ to $e^{-H}$ by
conditional means on a finite product partition. The hypotheses
pass to the partition by lifting bounded changes of measure.
Lift the channels by row cells and recompute the clipped predictions.
The labeled row times column $L^1$ error in each residual is at most
$4e^{-H}$ by contraction of averaging, clipping and centering.
The integrated error in $K_+$ is $O_C(Me^{-H})$ by marginal domination
and the separate column coupling. Push both test laws to cells to
apply the finite result. No posterior on an infinite transcript space
is required.

## Two-sided estimate with one bounded table

As in the [two-table formulation](feature-information.md#bounded-features-give-a-two-sided-statement),
if $b_y\le C$ everywhere, the same predictors bound $\int |K|\,d\pi$
at the rate in (2). On $K<0$ use $g=1-\epsilon s_{YW}$.
Here $|s_{YW}|\le2C$ and $\|r_{XZ}\|_1\le 2C$ since the positive
and negative parts before centering each have integral at most $C$.
Thus $|K|\le4C^2$ and $D=1+\epsilon^2|K|$. The argument for (6)
applies unchanged with the opposite sign on one conditional mean.
Add the two estimates. For uniformly bounded signed tables shift the
entries and increase $C$ so that clipping is inactive. Centering
removes the shift.

## Local verification

The exact check
uses two different tables, randomized labels and five supported
column pairs. Restriction to positive correlations keeps 24 of 48
labeled pairs with mass $403/1080$. Two observations give 24 prefixes
and 100 complete histories. The check verifies 720 pointwise likelihood
identities underlying (3) and the two refinement energy decompositions.
job `rootinfo1216a` exited successfully. This checks the local
algebra on one instance. The uniform bound relies on the proof above.

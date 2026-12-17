# A spectral floor and wider rectangles at the square

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four targets · [Gaussian pivot](../lemmas/gaussian-pivot.md) · [Short cliques](../lemmas/short-clique-density.md)

**Mathematical draft, outside Lean.** The aim is a divisor
$(1-\delta)\log k$ at $t\sim k^2$. This note strengthens the
necessary conditions for failure. Both alternatives remain open.

**Proof flow.** Cover a failure by the first failing clique row
above the half-product seed. Minimize density plus a power of the
weights very close to the first power. This gives the degree cap,
atom cap and a lower spectral bound together. Keep the large
positive directions, but permit a small error in their energy norm
when deleting a neighborhood. If there are few such directions,
apply the Gaussian reporting argument to a separating test.
The spectral floor limits how much of that test can lie on any
small row set. Cap the reported density there, then use the
rectangle test on the remaining pivots. The short-clique estimate
restricts when those rectangles can first occur.

## Result

Take $0<\delta<1/2$, $t\sim k^2$, $P=(1-\delta)\log k$,
$Q(j,t)=\binom{t+j-2}{j-1}$. Suppose
$R(k,t)>\lceil Q(k,t)P^{-(k-1)}\rceil$. At some
$t^{1/3}<j\le k$ there is an avoiding graph of order
$n=\lceil Q(j,t)P^{-(j-1)}\rceil$ and a probability law $\mu$
on common nonneighbors of an independent prefix of length $v<t$.
Write $q=Pj/t$, $T=A/q$ for looped adjacency acting on
$L^2(\mu)$, and $T_c$ for its compression off constants.
With constants depending only on $\delta$,
$$
 \max_x \mu_x\le \exp(-(\delta/2)j\log k),\qquad
 T1\le 2,\qquad T_c\succeq -\frac{C_\delta}{Pj}I .
$$
The degree bound is on the support. At this same law either

1. $T_c$ has at least $c_\delta t/\log^2 k$ eigenvalues above
   $c'_\delta/(Pj)$, or
2. there are disjoint pivot sets $B_i$ of total mass at least
   $c_\delta$, each of mass between $e^{-j}$ and $C_\delta q$.
   For each $i$ there is a row law $\xi_i$ with
   $$
    \frac{d\xi_i}{d\mu}\le \frac{C_\delta\sqrt{Pj}}q,\qquad
    \Pr_{x\sim\xi_i}(x\sim b\text{ by an open edge})\ge c_\delta
        \quad (b\in B_i).
   $$

Thus the dense witness needs row mass at least
$c_\delta q/\sqrt{Pj}=c_\delta\sqrt{Pj}/t$, polynomial in $k$.
For instance, one can take an actual row set of that order in
$\mu$-mass with constant average density to $\mu(\cdot\mid B_i)$.
Order the rows by their degree into this conditional law and fill
the allowed density cap greedily. Including the one fractional
boundary point in full changes the resulting average by $o(1)$
by the atom bound. The former [square test](../lemmas/gaussian-pivot.md#what-a-failure-at-the-square-would-require)
allowed row mass exponentially small in $j$. Here the pivot side
can still be exponentially small.

## Changing the penalty

Take the [same seed and first failing row](../lemmas/short-clique-divisor.md#seed-and-induction).
The preceding row bounds open degree by $qn$. Fix
$0<\alpha<\delta/100$, $\eta=\alpha/20$, and a sufficiently large
constant $K$ with $\log(4/\eta)/K\le\alpha$. Set
$$
 \varepsilon=\frac K{Pj},\qquad
 \lambda_v=\eta n^\varepsilon\exp(-(1+4\alpha)\varepsilon qv).
$$
Before each pivot minimize on the remaining simplex
$$
 F_v(\mu)=\langle1,T1\rangle_\mu+B,\qquad
 B=\lambda_v\sum_x\mu_x^{1+\varepsilon}.
$$
Initially $F_0\le 1+\eta+o(1)$ by the uniform trial law. While
$F_v\le1+\alpha$, stationarity on its positive support gives
$$
 2T1+(1+\varepsilon)\lambda_v\mu^\varepsilon=2F_v-(1-\varepsilon)B.
$$
In particular $T1\le1+\alpha$, $\lambda_v\mu^\varepsilon\le 4$ and
$$
 \max\mu\le n^{-1}\exp((1+4\alpha)qv+\alpha Pj).
$$
Since $\log n\ge j(\log(t/j)-\log P)-O(j)$, this implies the
claimed atom bound. Also $B\ge\eta\exp(-(1+4\alpha)K)>0$
by convexity. On every mean-zero direction $g$ use feasible
perturbations $\mu(1+s g)$ for both signs of small $s$. The
second derivative gives
$$
 \langle g,Tg\rangle\ge
 -\frac{\varepsilon(1+\varepsilon)}2\int \lambda_v\mu_x^\varepsilon g_x^2\,d\mu(x)
 \ge -4\varepsilon\|g\|_2^2 .
$$
In contrast the quadratic penalty bounds the negative part by
a multiplication operator that can be of constant size here.

## Permitting an error in the positive directions

Put $\theta=\alpha/(100Pj)$. Let $V$ be the span of the
eigenvectors of $T_c$ above $\theta$, and $H$ the operator retaining
just these eigenvalues and setting all others to zero. We have
$$
 H\preceq T_c+4\varepsilon I,\qquad T_c\preceq H+\theta I .
$$
Try to find a pivot $i$ with
$$
 \int A_{xi}\lambda_v\mu_x^\varepsilon\,d\mu(x)\le(1+2\alpha)qB
$$
and an adjustment
$$
 h=-A_i+(1-A_i)z,\quad |z|\le\zeta,\quad
 \int z^2\,d\mu\le\zeta^2 q,\quad
 \|H^{1/2}h\|_2\le\sqrt{\theta q}.                    \tag{1}
$$
Here $\zeta>0$ is sufficiently small in terms of $\alpha,K,\eta$.
The pivot condition alone holds on mass at least
$\alpha/(1+2\alpha)$ by averaging. On success put
$m=\int h\,d\mu$ and $g=(h-m)/(1+m)$, so that $\mu(1+g)$
is a probability law after deleting the closed neighborhood.
We have $|m|\le2q+\zeta\sqrt q$ and $\|h\|^2\le 2q$.
Stationarity cancels all first-order terms in $g$, and
$$
 \langle g,Tg\rangle
 =\langle h,T_ch\rangle/(1+m)^2\le 4\theta q.
$$

For the power penalty the remainder
$(1+g)^{1+\varepsilon}-1-(1+\varepsilon)g$ is exactly $\varepsilon$ on deleted rows.
On allowed rows it is at most $2\varepsilon g^2$ by Taylor's theorem
since $|g|<1/2$. Their weighted squared norm is at most
$O(\zeta^2 q+q^2)$ by $\lambda_v\mu_x^\varepsilon\le4$ and the bound on
$m$. Thus the total remainder is at most $(1+3\alpha)\varepsilon q B$,
using the constant lower bound on $B$ and choosing $\zeta$ small.
The penalty evaluated on the new law before changing $\lambda_v$
is at least $(1-O(\zeta)-o(1))B$ by the pivot condition and
$1+g\ge(1-\zeta)/(1+m)$ on allowed rows. The fractional decrease
in $\lambda_v$ is $(1+4\alpha+o(1))\varepsilon q$, paying the remainder.
The total increase after reminimizing is at most $4\theta q$.
Since $qt=Pj$, this maintains $F_v\le1+\alpha$ through $t$
selections if (1) always succeeds on an eligible pivot. Such a
path would contradict avoidance.

## Restricting the row mass of the test

Suppose the rank alternative fails, so $D=\dim V\le c j/(qR)$,
where $R=\log(1/q)\asymp\log k$ and $c$ will be taken small.
The case $D=0$ is immediate. Use the [coordinates and reporting
scheme](../lemmas/gaussian-pivot.md#choosing-the-coordinates)
with $J=j$ and $\nu=\mu$. Its height condition holds since
$T_c$ has kernel bounded by $4/q$, and every $v\in V$ can
be written as $T_c u$ with $\|u\|_2\le\|v\|_2/\theta$.
As in that argument, use $\|v\|_2^2\le\|v\|_\infty\|v\|_1$.
The coordinate law $\rho$ satisfies $\rho\ge\mu/2$.

At a pivot with no adjustment (1), separate the compact convex
set of possible $H^{1/2}h$ from the closed ball of radius
$\sqrt{\theta q}$. After orienting the separator $u\in V$,
put $v=H^{1/2}u$ and $w=(\mu/\rho)v$. Then
$$
 \int A_i v\,d\mu>
 \sqrt{\theta q}\,\|u\|_2+
 \sup_z\int (1-A_i)z v\,d\mu ,
$$
where $z$ satisfies the two adjustment bounds. Scale $u$ so
$$
 \int A_i |w|\,d\rho+\int(1-A_i)\min(w^2,|w|)\,d\rho=q.
$$
Testing $z=(\zeta/2)\operatorname{sign}(w)\min(|w|,1)$ gives
$\int A_i|w|\,d\rho\ge\zeta q/4$ and
$\|u\|_2\le\sqrt{q/\theta}$. For every set $S$ of mass $s$,
put $f=1_S\operatorname{sign}(v)$. Then
$$
 \int_S|w|\,d\rho=\langle f,H^{1/2}u\rangle
 \le\sqrt{q/\theta}\sqrt{4s^2/q+4\varepsilon s}.                 \tag{2}
$$
Here the first term uses the kernel bound on $T_c$ and the
second the spectral floor. In particular this is below
$\zeta q/256$ whenever $s\le s_0=c_* q\sqrt\theta$ for a
sufficiently small fixed $c_*>0$. Indeed $\varepsilon/\theta$ is constant.
This step uses both the approximate balance and the new penalty.

## Capping the decoded test

Discard pivots with $\int A_i\,d\rho>M_0 q$ for $M_0=100/\alpha$,
costing mass at most $2/M_0$. For each remaining failure send the
[Gaussian and signed sample message](../lemmas/gaussian-pivot.md#reporting-a-dual-test)
for the chosen $w$. Its likelihood second moment against the fixed
reference is at most $e^{j/4}$. Write the decoded function as
$\widehat w=w+E+\sigma G_x$. The sampling error is centered and
$$
 \mathbb E\int E^2 d\rho\le O(D q^2\log j/j)\le O(cq).
$$
The Gaussian marginals have variance $\sigma^2=\gamma^2/R$ after
padding, possible for sufficiently small $c$ given $\gamma$.
Take $a=\zeta/(32M_0)$ and put
$d=(|\widehat w|-a)_+$. For
$N=(|E|-a/2)_++(|\sigma G_x|-a/2)_+$,
$$
 d\le |w|+N,\qquad
 \mathbb E\int N\,d\rho\le O_a(cq)+O(q^2).
$$
The latter uses the second moment and Gaussian tails with
$\gamma$ small. Also $\int (|w|-a/2)_+ d\rho\le C_a q$
by the normalization. Splitting the noise at $a/4$ in the same
calculation gives a random $N'$ with
$\int d\,d\rho\le C_a q+\int N'\,d\rho$ and the same expectation
bound on $N'$. In fact one can use $N'$ in both inequalities.

Make the following test from the message alone. First cap the
measure $d\,d\rho$ at density $L_*=2C_a q/s_0$ relative to
$\mu$, then scale down if necessary to total mass $C_a q$.
Call the resulting measure $\chi$. Put $Z=\int N'\,d\rho$.
If $Z\le C_a q$, the capped region has mass at most $s_0$,
so (2) bounds the first loss by $\zeta q/256+Z$. If $Z>C_a q$
the whole original mass is at most $2Z$. Scaling down costs at
most $Z$. Therefore the expected total loss is at most
$\zeta q/256+3\mathbb E Z\le\zeta q/64$ for small $c$ and large $j$.
Jensen and the forbidden mass lower bound now give
$$
 \mathbb E\int A_i\,d\chi
 \ge \int A_i(|w|-a)_+\,d\rho-\zeta q/64
 \ge \zeta q/8 .
$$

Complete $\chi/(C_a q)$ to a probability law $\xi$ by adding
the missing mass times $\mu$. Thus $d\xi/d\mu\le 1+2/s_0$.
For every failed pivot under consideration, the event
$\int A_i d\xi\ge \zeta/(16 C_a)$ has probability bounded below
by a positive constant under its actual message. By
Cauchy-Schwarz it has probability at least $c_1\exp(-j/4)$
under the **same reference** for every pivot.

Whenever the remaining failures have mass at least $\alpha/4$,
averaging over this reference gives a single row law hitting a
set of those failures of mass at least $\exp(-j)$. Remove all
such pivots as one block and repeat. Its mass is at most
$O_\delta(q)$ by the degree cap. The diagonal contribution is
at most $(1+2/s_0)\max\mu=o(1)$, so the same witnesses have the
stated open density. At a state with no possible eligible pivot
the failed mass after the first discard exceeds $\alpha/2$.
Consequently the blocks cover at least $\alpha/4$ as claimed.

## Scope and surviving cases

The [short-clique bound for laws](../lemmas/short-clique-density.md#probability-laws-and-information)
applied to $\xi_i$ and $\mu(\cdot\mid B_i)$ shows that the
rectangle alternative requires
$$
 (1+4\alpha)Pv/t+\alpha P
 \ge \tfrac12\log(t/j)-O(\log\log k).
$$
Indeed $\log(M/n)\le j\log P+o(j)$ for the binomial tangent,
and the two density caps cost $O(1)$ in each normalized deficit.
The term $\alpha P$ comes from the power penalty's atom bound.
One can choose $\alpha$ arbitrarily small and fixed before the
other constants.

For a growing divisor $P\le(1/2-\delta)\log(t/k)$ in the
[polynomial ratio range](../lemmas/gaussian-pivot.md#growing-divisor),
the same penalty and (1) give the earlier rank count
$\Omega(t\log(t/k)/P^3)$ **together with** the floor
$-O_\delta(1/(Pj))$ at that law. Indeed the deficits after
$e^{10j}$ tilts are at most $(1+5\alpha)P+\log P+O(1)$.
Thus the original Gaussian extension lemma applies directly
with $\log C=O(P)$, $Cq\le q^\delta$, $\nu=\mu$, and yields
exact balance if the dimension is below its threshold.

The power penalty and the wider rectangle test impose necessary
conditions only. The trace bound still allows the high-rank
family. The broad row law does not force a comparably broad pivot
block, so applying the spectral floor to the two sides directly
can cost more than the density gain. A new estimate on the
collective overlap of the row laws would address this gap.

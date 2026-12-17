# Balancing a single pivot with a quadratic budget

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four targets · Earlier rank bound · [Rectangle estimate](short-clique-density.md)

**Mathematical draft.** Let $Q(j,t)=\binom{t+j-2}{j-1}$ and
$B=1-1/e$. Write $r=t/k$ and keep $k^\epsilon\le r\le k^2$
for fixed $\epsilon>0$. The following are necessary conditions
for counterexamples, with eigenvalues computed in the stated law.
All graphs have loops added when defining the operator.

* At order $\lceil Q(k,t)B^ke^{-dk}\rceil$, fixed $d>0$, an avoiding
  graph has a residual law $\mu$ with **at least $c_d t\log r$**
  positive eigenvalues of $T=A/q$ above $c'_d/k$, where $q=P_0k/t$
  and $P_0=P_0(d)$ is sufficiently large. The constants may also
  depend on $\epsilon$. The earlier count was of order $t/\log r$.
  We can require a uniform lower spectral bound $-c'_d/k$ on
  mean-zero functions at this law, with a suitable choice of constants.
* Let $P\to\infty$, $P\le(1/2-\delta)\log r$ for fixed
  $0<\delta<1/2$. If $R(k,t)>\lceil Q(k,t)P^{-(k-1)}\rceil$,
  then at some $t^{1/3}<j\le k$ a graph avoiding $(j,t)$ at the
  corresponding order has a residual law with
  $$
   \#\{\lambda(A/q)>c_\delta/(Pj)\}
     \ \ge\ c_{\delta,\epsilon}\frac{t\log r}{P^3},
     \qquad q=Pj/t.                                      \tag{1}
  $$
  At $t\sim k^2$ this tests every fixed divisor coefficient below
  $1/2$, including coefficients above the present $1/4$. At
  $t\sim k^{1.4}$ one may take $P=\log\log k$ for example.

The laws are minimizers on common nonneighbors of independent
prefixes, possibly restricted to a smaller support. The two bullets
use different penalties. Neither claim excludes all such laws.

## A local extension lemma

Use a pivot and row law $\mu$ of full support on a finite set,
a zero-one mask $A$ with both degrees at most $2q$ and
$J^{-b}\le q\le J^{-\eta}$ for constants $b,\eta>0$ as $J\to\infty$.
Write $R=\log(1/q)$, $2\le C\le q^{-1+\eta'}$ with fixed
$0<\eta'<1$. Assume for every probability law $\xi\le e^{10J}\mu$
$$
 \mu\{i:\textstyle\int A_{xi}\,d\xi(x)> Cq\}\le e^{-J}.     \tag{2}
$$
Let $\nu$ be a probability law with $\mu/2\le\nu\le e^{2J}\mu$.
For a space $V$ of dimension $D$ suppose
$\|v\|_\infty\le J^{O(1)}\|v\|_{1,\mu}$ on $V$.
For any fixed $0<\zeta<1/10$ there is $c>0$ such that if
$$
 D\le c\,\frac{JR}{q\log^2(2C)},                            \tag{3}
$$
then for any fixed $M_0\ge4$ outside pivot mass at most
$2/M_0+e^{-\Omega(J)}$ there is a function
$h=-A_i+(1-A_i)z$ with
$$
 h\perp_\mu V,\qquad |z|\le\zeta,\qquad
 \int z^2\,d\nu\le\zeta^2 q.                               \tag{4}
$$
The constant $c$ may also depend on $M_0$.
The adjustment is chosen separately at each pivot. No assertion
of a pointwise mean over pivots is needed.

### Choosing the coordinates

The case $D=0$ is immediate. Write a basis as a column $b_x$.
Over probability laws $\rho\ge\nu/2$ minimize
$\log\det M$, $M=\sum_x\mu_x^2 b_x b_x^\top/\rho_x$.
This is continuous on a compact set with positive definite matrices.
Set $u_x=(\mu_x/\rho_x) M^{-1/2}b_x$. Then
$\int uu^\top\,d\rho=I$. The derivative in coordinate $\rho_x$
is $-\|u_x\|^2$. Moving mass from a free coordinate to any other
shows that every free coordinate attains the maximum squared norm.
Their total mass is at least $1/2$, so $\max\|u_x\|^2\le2D$.
Moreover $\rho\le e^{3J}\mu$. At a free coordinate choose a unit
vector in direction $u_x$. Its scalar product with $u$ has
$L^1(\rho)$ norm at most one, so multiplying by $\rho/\mu$ gives
a member of $V$ with polynomial height. Since the maximum norm
is at least $\sqrt D$, this bounds $\rho_x/\mu_x$ there.
At the other coordinates use the bound on $\nu$.

Write $w=(\mu/\rho)v=\langle u,y\rangle$. We show uniformly for
good pivots that
$$
 \int_{A_i=1}|w|\,d\rho+\int_{A_i=0}\min(w^2,|w|)\,d\rho=q
 \quad\Longrightarrow\quad
 \int_{A_i=1}|w|\,d\rho\le\zeta q/4 .                       \tag{5}
$$
This suffices by separation. Scale each nonzero dual test to
the displayed normalization. On allowed rows try
$z=(\zeta/2)\operatorname{sign}(w)\min(|w|,1)$ and set it to
zero elsewhere. It meets the two bounds in (4) since $\nu\le2\rho$.
Its pairing with $v$ on allowed rows is at least
$(\zeta/2)(1-\zeta/4)q$, greater than the absolute required pairing.
Thus the required vector of moments lies in the compact convex
image of the allowed adjustments.

### Reporting a dual test

At each pivot choose a worst normalized test in (5), which exists
by finite dimensionality and compactness. We have
$\int\min(w^2,|w|)\,d\rho\le q$, $\int |w|\,d\rho\le\sqrt q+q$,
and $|w|\le J^{O(1)}$ by the height bound and $\rho\ge\mu/4$.
Decompose $y=\int u w\,d\rho=y_0+y_1$ according to
$|w|\le1$ or $|w|>1$. By isotropy $\|y_0\|^2\le q$.

Send $y_0$ with independent Gaussian noise of covariance
$16q I/J$. Relative to the centered noise the likelihood second
moment is at most $e^{J/16}$. For $y_1$ send $s=\lfloor c_1 J/\log J\rfloor$
independent signed indices. Each represents $q\,\operatorname{sign}(w_x)u_x$
with probability $\rho_x |w_x|/q$ on $|w_x|>1$, with leftover
probability at zero. The average $\widehat y_1$ is unbiased with
$$
 \mathbb E\|\widehat y_1-y_1\|^2\le2Dq^2/s=O(q R^2).
$$
The reference assigns half its mass to zero and $\rho_x/4$ to
each signed index. The one-draw likelihood is polynomially bounded,
so choose $c_1$ small enough that the joint second moment including
the Gaussian is at most $e^{J/4}$.

Take $\sigma=\gamma\sqrt R/\log(2C)$ with small fixed $\gamma>0$.
By (3) the Gaussian noise in each decoded scalar has variance
at most $32qD/J\le\sigma^2$ for small enough $c$. Pad each
coordinate to variance $\sigma^2$ with a suitable multiple of
one additional independent standard normal. The resulting message
defines a function $\widehat w=w+E+\sigma G_x$ with centered
standard normal marginals for $G_x$ independent of the sampling
error $E$. We have $\mathbb E E(x)=0$ and
$\mathbb E\int E^2\,d\rho=O(qR^2)$ by isotropy.

### Testing the large values

For a positive threshold $a$ use $\psi(z)=(|z|-a)_+$.
Under the reference message, outside probability $e^{-J}$ over
an independent pivot, we have
$$
 \int A_i\psi(\widehat w)\,d\rho
 \le Cq\int\psi(\widehat w)\,d\rho+e^{-J}.                \tag{6}
$$
Indeed, whenever the integral on the right before multiplication
is at least $e^{-J}$, normalize this density and use (2).
For rigor restrict the reference Gaussian vector and added scalar
to norms at most $J^{b+10}$, increasing the exponent if necessary.
Then decoded heights are polynomial and $\rho\le e^{3J}\mu$.
The excluded probability is superexponentially small under both
message laws. Cauchy-Schwarz with the likelihood second moment
transfers failure to probability $e^{-\Omega(J)}$ for the actual
joint law. Except on exponentially small pivot mass, the conditional
failure probability is exponentially small too. The integrated
decoded absolute value has polynomial second moment uniformly
in the pivot. Thus (6) holds in conditional expectation up to
an exponentially small error.

Put $b_*=\zeta/(8M_0)$ and $g(z)=\mathbb E\psi(z+\sigma G)$ for
one standard normal $G$. On the left Jensen gives at least
$\int A_i g(w)\,d\rho$. We give the details of two threshold choices.

* If $C\le q^{-1/10}$ take $a=\sigma\sqrt{R/2}$, $l=\sqrt{R/2}$,
  and $p=\Pr(G>l)$. The right side of (6) in expectation is at most
  $Cq[g(0)+O(\sqrt q R)]$ plus the negligible error, by Lipschitz
  continuity. Here $p\asymp q^{1/4}/\sqrt R$ and
  $g(0)\le 2\sigma p/l$ by integrating the Gaussian tail.
  For $z\ge b_*$ convexity gives
  $g(z)\ge (z/2)\Pr(G>l-b_*/(2\sigma))$.
  The tail ratio to $p$ is at least
  $\exp(l\min(l,b_*/(2\sigma))/2)$ by shifting the integral.
  For small $\gamma$ this is at least $(2C)^2$, since
  $l^2/2=R/4$ and $lb_*/(4\sigma)=b_*\log(2C)/(4\sqrt2\gamma)$.
  Consequently the forbidden integral of $|w|$ on $|w|\ge b_*$
  is $O(q\gamma)+o(q)$, using $\sigma/l=O(\gamma)$.
* If $C>q^{-1/10}$ take $a=b_*/2$. Here
  $\sigma\le10\gamma/\sqrt R$, so the expected excess of
  $|\sigma G|$ over $a/2$ is $O(q^2)$ by choosing $\gamma$ small.
  The excess of $|w+E|$ over $a/2$ integrates in expectation
  to $O_\zeta(q R^2)$ by splitting the threshold equally,
  using the truncated moment of $w$ and the second moment of $E$.
  Thus the right side is $o(q)$ since $Cq\le q^{\eta'}$.
  On $|w|\ge b_*$ Jensen gives $g(w)\ge |w|/2$.

The mean over pivots of $\int A_i\,d\rho$ is at most $2q$.
Discard the mass at most $2/M_0$ where it exceeds $M_0q$.
The small values then cost at most $\zeta q/8$, and the remaining
part costs at most $\zeta q/8$ for small $\gamma$. This proves (5)
and hence the local lemma.

## Fixed exponential discount

Take $J=k$ and $P_0$ large enough for the initial uniform density
of $T$ to be at most $1.1$, as in the
[binomial starting estimate](spectral-blocks.md#paying-for-changes-of-law).
On the full remaining support minimize
$$
 F(\mu)=\langle 1,T1\rangle_\mu+
 \lambda\sum_x\mu_x\log(1+n\mu_x),\qquad
 \lambda=1/(100P_0 k),
$$
where $n$ is the original order. The first term means
$\sum\mu_x T_{xy}\mu_y$. On the positive support the derivative
is constant, at most $2F+\lambda$, since the entropy derivative
is $\log(1+n\mu_x)+n\mu_x/(1+n\mu_x)$. Thus while $F\le1.5$
degrees are at most $2q$ and $\mu_x\le e^{O_{P_0}(k)}/n$.
The [short clique estimate](short-clique-density.md#probability-laws-and-information)
with $M=(et/k)^k\exp(k^2/t+\sqrt k)$ now gives (2) with fixed $C$.
Indeed both a tilted law and the conditioning on an exceptional
pivot set of mass above $e^{-k}$ have squared mass at most
$e^{O_{P_0}(k)}/n$, hence bounded deficits. The link caps follow
from the binomial tangent in the [row argument](iterated-divisor.md#link-caps-and-the-row-induction)
and loops cost exponentially little. The Hessian on mean-zero
directions gives $\langle v,Tv\rangle\ge-\lambda\|v\|_2^2$,
since the penalty integrand has second derivative at most $1/\mu_x$.

Set $T_c=(I-\Pi)T(I-\Pi)$ with $\Pi$ projection onto constants.
Use $V$ spanned by its eigenfunctions above $\lambda$. The height
condition follows by writing $v=T_c u$ with
$\|u\|_2\le\|v\|_2/\lambda$ and using the entry bound $O(1/q)$
followed by $\|v\|_2^2\le\|v\|_\infty\|v\|_1$.
Take $\nu=\mu$, $M_0=10$. If (3) holds, use any good pivot,
replace $\mu$ by $\mu(1+h)/(1+m)$ with $m=\int h\,d\mu$,
and delete its closed neighborhood. We have
$\|h\|_2^2\le3q$, $|m|\le\sqrt{3q}$.
For $g=(h-m)/(1+m)$, stationarity cancels the linear terms.
The entropy remainder is at most $\lambda\int g^2\,d\mu$,
by comparison of second derivatives with $x\log x$ and
$(1+g)\log(1+g)-g\le g^2$, including $g=-1$.

By the min-max principle the count for $T_c$ above
$\lambda$ cannot exceed the count for $T$. Moreover
$\langle g,Tg\rangle=\langle h,T_c h\rangle/(1+m)^2
\le\lambda\|h\|_2^2/(1+m)^2$.
Hence the increase is at most $8\lambda q$ eventually. Minimize
again after each independent selection. The total increase over
$t$ pivots is at most $.08$, preserving the stated bounds.
Avoidance therefore forces (3) to fail at some stage, giving
the first claim since $k/q=t/P_0$. This argument uses the
centered eigenspace throughout.

## Growing divisor

Freeze $P$ at all rows above $\lfloor t^{1/3}\rfloor$ using
the [half-product seed](short-clique-divisor.md#seed-and-induction).
It applies since $P\le .5\log t$. At the first failure take the
induced avoiding graph of order $n=\lceil Q(j,t)P^{-(j-1)}\rceil$.
The preceding row caps every open degree by $qn$. Set $J=j$
and choose $0<\alpha<\delta/100$, $\zeta=\alpha/100$,
$M_0=100/\alpha$. Before pivot $v$ minimize on the remaining set
$$
 F_v(\mu)=\langle1,T1\rangle+\lambda_v\sum\mu_x^2,\qquad
 \lambda_v=n\exp[-j-(1+4\alpha)qv].
$$
Initially the uniform law gives at most $1+o(1)$. Maintain
$F_v\le1+\alpha$. At a minimizer on its positive support,
$T1+\lambda_v\mu=F_v$, so degrees are at most $(1+\alpha)q$.
Write $S=\sum\mu_x^2$ and $B_v=\lambda_v S$.

We verify (2) for the whole run. The [short clique estimate](short-clique-density.md#probability-laws-and-information)
with target $t$ and $M=(et/j)^j\exp(j^2/t+\sqrt j)$ applies
using the same binomial tangent. Since $\log(M/n)\le j\log P+o(j)$
and $S\le2/\lambda_v$, both laws in the exceptional-set argument
have deficits at most $(1+4\alpha)P+\log P+O(1)$.
Their loop contribution is exponentially small by Cauchy-Schwarz.
Thus we can take $\log C\le2(1+4\alpha)P+O(\log P)$, choosing
$C\ge2$. Since $\log(1/q)=\log(t/j)-\log P$ and
$P\le(1/2-\delta)\log r$, this obeys $Cq\le q^\delta$
eventually. Also $q$ lies between fixed negative powers of $j$.

Take $V$ the positive eigenspace of $T$ above
$\theta=\alpha/(20Pj)$ and
$$
 \nu_x=\frac12\mu_x+
 \frac12\frac{\lambda_v\mu_x^2+e^{-j}\mu_x}{B_v+e^{-j}} .
$$
This satisfies the law hypotheses since $\lambda_v\mu_x\le2$.
If (3) holds choose a good pivot with
$\sum_x\mu_x^2 A_{xi}\le(1+2\alpha)q S$.
Such pivots have mass at least $\alpha/(1+2\alpha)$ by averaging.
With $m=\int h\,d\mu$ as above, $\|h\|_2^2\le2q$ and
$\lambda_v\sum\mu_x^2 h_x^2\le
(1+2\alpha)q B_v+2\zeta^2q(B_v+e^{-j})$.
Put $\omega=1-\lambda_{v+1}/\lambda_v$. The exact increase at
the normalized new law, multiplied by $(1+m)^2$, is
$$
 \langle h,Th\rangle+\lambda_v\sum\mu_x^2 h_x^2
 -F_v m^2-\omega\lambda_v\sum\mu_x^2(1+h_x)^2 .
$$
The last sum including $\lambda_v$ is at least
$(1-\zeta)^2(1-(1+2\alpha)q)B_v$ and
$\omega=(1+4\alpha+o(1))q$. It therefore pays the $B_v$ terms.
The increase is at most $3\theta q+O(qe^{-j})$ eventually.
Minimizing again can only help. Since $qt=Pj$, the total remains
below $\alpha/2$ above the initial value. A failure of (3) is
necessary, and $j\log(1/q)/(q\log^2(2C))\gtrsim t\log r/P^3$
gives (1). At that same law the Hessian enforces
$\langle v,Tv\rangle+\lambda_v\sum\mu_x^2 v_x^2\ge0$
for every mean-zero $v$.

**Open step.** The trace ceiling still permits order $k^2/q$
eigenvalues above a constant times $1/k$ in the first result.
The minimizer also imposes a spectral floor and a degree equation.
No argument here forces the upper rank below the new lower bound.
For the full square coefficient (2) is no longer automatic. We
can specify the alternative to the rank conclusion in that case.

## What a failure at the square would require

Let $t\sim k^2$ and $P=(1-\delta)\log k$ for any fixed
$0<\delta<1/2$. A failure at this divisor forces a first failing
row $j$ as before and a quadratic minimizer there with either

1. at least $c_\delta t/\log^2 k$ positive eigenvalues of $T$
   above $c_\delta'/(Pj)$, or
2. disjoint sets of pivots $B_i$ of total $\mu$-mass at least
   $c_\delta$, each of mass between $e^{-j}$ and $O_\delta(q)$.
   For each $B_i$ there is a set $U_i$ of at least
   $\exp((\delta/2)j\log k)$ vertices such that the open density
   from $U_i$ to a subset of $B_i$ of that same order or larger
   is at least $c_\delta$.

The sets $U_i$ may differ. There must be $\Omega_\delta(1/q)$
blocks in the second case. It can arise only late in deletion,
at
$$
 (1+4\alpha)Pv/t\ge \tfrac12\log(t/j)-O(\log\log k).
$$

To verify this, take the same $\alpha,\zeta,M_0$ and the same
seed, which fits because $.5\log t>P$ eventually. In the local
lemma one can use $C=c_0/q$ with a sufficiently small **constant**
$c_0=c_0(\delta)>0$, at dimension $D\le cJ/(qR)$.
Indeed the sampling error bound improves to
$O(Dq^2\log J/J)=O(q)$ at this dimension. The large-$C$ proof
therefore gives $O_\zeta(q)$ in place of $O_\zeta(qR^2)$ inside
the right side of (6), with constants independent of $c_0$ for
large $k$. Choosing $c_0$ small proves (5). This argument needs
(2) only **on the retained pivots**. In the reference-message
calculation simply intersect the failure event with that set.
The normalization of pivot probabilities stays unchanged.

At each state try to arrange (2) on a retained set. Whenever a
law $\xi\le e^{10j}\mu$ has more than $e^{-j}$ mass of remaining
pivots with $\int A_i\,d\xi>c_0$, remove that set as one block
from the test, keeping its witness. Its mass is at most $2q/c_0$
by the degree cap. If the total removed stays below $\alpha/4$,
the proof of the quadratic pivot still finds an eligible pivot
unless the rank alternative holds. The blocks are only excluded
from pivot choice, without changing the minimizing law.

If instead the removed mass reaches $\alpha/4$, the minimizer
identity gives $\max\mu\le2/\lambda_v$. By the row order and
$(1+4\alpha)P\le(1-\delta/2)\log k$ with strict linear slack
in $\log k$, we have
$\lambda_v e^{-12j}\ge\exp((\delta/2)j\log k)$ eventually.
Both the witnessing law and $\mu$ conditioned on its block
have maximum atom at most $2e^{10j}/\lambda_v$. Express them
as mixtures of uniform laws on sets of size
$\lfloor\lambda_v e^{-11j}\rfloor$ by the coordinate cap.
Some rectangle has density at least $c_0$ including loops,
so at least $c_0/2$ after removing loops. Finally the
[short clique bound](short-clique-density.md) applied to that
rectangle bounds its log density above by
$-\log(t/j)+2(1+4\alpha)Pv/t+O(\log\log k)$, proving the
time restriction. This dichotomy leaves both alternatives open.

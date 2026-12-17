# Exact balancing up to a dimension of order t divided by log(t/k)

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Proof flow · [Spectral blocks](spectral-blocks.md) · Two-color regimes

**Mathematical draft.** Fix $d>0$, let $k\to\infty$, $t/k\to\infty$
and $t\le k^3$. Put $Q=\binom{t+k-2}{k-1}$ and $B=1-1/e$.
If a graph on $\lceil Q B^k e^{-dk}\rceil$ vertices avoids a
$k$-clique and an independent $t$-set, then at a trimmed probability
law $\mu$ as in the [starting argument](spectral-blocks.md#paying-for-changes-of-law)
its looped adjacency $A$ satisfies
$$
 \boxed{\displaystyle
 \#\{j:\lambda_j(A/q)>1/(100P_0 k)\}
 \ \ge\ c_d\frac{t}{\log(t/k)},\qquad q=P_0 k/t .} \tag{1}
$$
Here $P_0$ is a sufficiently large constant depending only on $d$,
$c_d>0$, and the operator uses $L^2(\mu)$. The same law admits
a nonnegative diagonal correction of mean at most $1/(1000P_0 k)$
making $T=A/q$ positive semidefinite. It also passes the cubic
tail test of [spectral blocks](spectral-blocks.md) in its stated
range, using the **same** starting constants. Thus a uniform upper bound
on the number of these eigenvalues below (1) would suffice for the
fixed exponential discount. We do not have such an upper bound for
all graphs.

The dimension in (1) is superlinear even at $t=k\log\log k$.
For fixed $1<\beta\le3$ and $t\sim k^\beta$ it has order
$k^\beta/\log k$. The previous single partition test
required only order $k/\log k$. The proof below uses both a
low-precision description and random samples of the remaining error.

## Uniform bound on the forbidden mass

Use the finite law and [diffuse condition](edge-information.md#statement)
with constant $C$, $k^{-3}\le q=o(1)$ and degrees at most $2q$.
Let $V$ be a $D$-dimensional real space of functions with
$1\le D\le k^4$ and $\|v\|_\infty\le k^{14}\|v\|_1$ for $v\in V$.
There is an absolute $K$ such that for every integer $1\le s\le D$
with $Ks\log(eD/s)\le k/2$, except on a set of pivots of mass
$e^{-\Omega(k)}$, **simultaneously** for all $v\in V$,
$$
 \int A_{xi}|v(x)|\,d\mu(x)
 \le Cq(4+\sqrt{2D/s})\|v\|_1. \tag{2}
$$
For one prescribed function the factor on the right could be $Cq$
by diffuseness. The issue is choosing the function after seeing $i$.

### Coordinates for the first moment

We use Lewis position, including a derivation here. There are
coordinates $z\in\mathbb R^D$ for $v_z\in V$ such that
$$
 H(z)=\|v_z\|_1=\sum_x p_x|\langle u_x,z\rangle|,\qquad
 \|u_x\|=1,\quad \sum_x p_x u_xu_x^\top=I,\quad \sum_xp_x=D.
$$
Indeed write $H$ initially as $\sum_x|\langle b_x,z\rangle|$,
absorbing $\mu(x)$ and dropping zero rows. Maximize $\log\det M$
over positive definite $M$ with $\sum_x\|M b_x\|\le D$. Spanning
bounds the operator norm and the determinant vanishes on the singular
boundary. The maximum also works among all invertible matrices for
$\log|\det M|$ by polar decomposition. Set $M b_x=p_x u_x$.
The constraint is tight. Perturb on the left by $I+\epsilon S$
and scale to restore the constraint. Differentiation at zero gives
$\operatorname{tr} S=\sum_x p_x u_x^\top S u_x$ for every symmetric
$S$, as claimed. In particular
$\|z\|_2\le H(z)\le\sqrt D\|z\|_2$, by the identity decomposition
and Cauchy-Schwarz.

### Describing the large coordinates

The ball $H(z)\le1$ has a Euclidean net at distance $1/\sqrt s$
with centers in the ball and log size at most
$K_1 s\log(eD/s)$ for an absolute $K_1$.
Here are details to track the logarithm. For a standard Gaussian
$G$ and $1\le h\le D$, the expected supremum of $\langle G,z\rangle$
on $H(z)\le2$, $\|z\|_2\le2/\sqrt h$ is at most
$$
 2L+\frac2{\sqrt h}
 \left(\sum_xp_x\mathbb E(|\langle G,u_x\rangle|-L)_+^2\right)^{1/2}
 =O(\sqrt{\log(eD/h)}),
 \qquad L=\sqrt{2\log(eD/h)} .
$$
Split the identity decomposition at level $L$ and use Cauchy-Schwarz
on the excess. For a standard normal the excess second moment is
$O(e^{-L^2/2})$ by integration of the tail.

For completeness, $M\ge2$ points separated by $\rho$ have expected
Gaussian maximum at least $c\rho\sqrt{\log M}$. Compare their
Gaussian linear forms $X$ with independent normals $Y$ of variance
$\rho^2/2$, independent of $X$. Interpolate
$\sqrt u X+\sqrt{1-u}Y$ in the expected function
$b^{-1}\log\sum_j\exp(b x_j)$. Gaussian integration by parts gives
derivative
$$
 \frac b4\mathbb E\sum_{i,j} w_i w_j
 \left(\mathbb E(X_i-X_j)^2-\mathbb E(Y_i-Y_j)^2\right)\ge0,
$$
where $w_i$ are the normalized exponential weights. Let $b\to\infty$.
The independent maximum bound follows by integrating the normal
density on $[a,a+1]$ with $a=\sqrt{\log M}/2$, and bounding the
expected negative part by the mean absolute value of one normal
in standard units. For bounded $M$ use the first two normals.

Start at radius one with center zero. Refine each Euclidean ball of
radius $1/\sqrt h$ by a maximal $1/\sqrt{2h}$-separated subset of
its intersection with $H\le1$. Translating by the old center puts
the points in the preceding supremum. Thus the logarithm of each
branching number is $O(h\log(eD/h))$. Double $h$ from one until
reaching or exceeding $s$. Summing the geometric series with its
logarithmic weight proves the net bound, including $s=1$.

### Sampling the remainder

For any $H(z)\le1$ write $z=z_0+w$ using this net, so $H(w)\le2$
and $\|w\|_2^2\le1/s$. Draw a vector $U$ equal to
$2\operatorname{sign}\langle u_x,w\rangle\,u_x$ with probability
$p_x|\langle u_x,w\rangle|/2$, using zero for leftover probability.
Then $\mathbb E U=w$ and $\mathbb E\|U\|_2^2\le4$. For $2s$
independent draws put $\widehat z=z_0+(2s)^{-1}\sum_j U_j$. We have
$$
 \mathbb E\widehat z=z,\qquad
 \mathbb E H(\widehat z)\le H(z)+\sqrt{D\mathbb E\|\widehat z-z\|_2^2}
 \le 1+\sqrt{2D/s}.
$$

Take a reference draw with mass $1/2$ at zero and $p_x/(4D)$
at each signed index. The second moment of the likelihood ratio
of one draw is at most
$$
 2+D\sum_xp_x\langle u_x,w\rangle^2\le2+D/s .
$$
Use the uniform net index and $2s$ independent reference draws
as the reference message law. For any input $z$ the likelihood
second moment of its message is at most
$\exp(K_1s\log(eD/s))(2+D/s)^{2s}\le e^{k/2}$ by choosing $K$.
The finite message specifies $\widehat z$ without knowledge of $z$.

For each pivot $i$ choose $z(i)$ maximizing the forbidden mass on
$H\le1$. Encode that choice as above. Under independent pivot and
reference message, the event
$$
 \int A_{xi}|v_{\widehat z}(x)|\,d\mu(x)> Cq H(\widehat z)
$$
has probability at most $e^{-k}$ by diffuseness and the height
hypothesis. Cauchy-Schwarz transfers this to at most $e^{-k/4}$
under the actual joint law. Outside pivot mass $e^{-k/8}$ the
conditional probability is at most $e^{-k/8}$. Even on a bad
message $H(\widehat z)\le1+2\sqrt D$. Apply Jensen to the decoded
vector at each remaining pivot. The resulting bound is
$Cq(1+\sqrt{2D/s})+(1+2\sqrt D)e^{-k/8}$, proving (2).

## From forbidden mass to a Ramsey obstruction

Take $D$ to be the count in (1) and use the span of those modes.
The height hypothesis follows from the eigenvalue equation exactly
as in the [linear block argument](spectral-blocks.md#a-block-of-linear-size),
now using $\sqrt D\le k^2$. The case $D=0$ needs no balancing.
Suppose $D\le c_d t/\log(t/k)$. Write $R=t/k$ and choose
$$
 s=\min(D,\lfloor\epsilon k/\log R\rfloor)
$$
for small absolute $\epsilon>0$. As $R\to\infty$,
$s\log(eD/s)\le 2\epsilon k$ eventually for $c_d\le1$.
Indeed this is immediate when $s=D$, and otherwise
$D/s\le 2c_d R/\epsilon$. Take $\epsilon<1/(4K)$.
Then (2) gives a uniform bound $a\|v\|_1$ on the forbidden mass
at every good pivot with
$$
 a=Cq(4+\sqrt{2D/s})\le \sqrt q/20
$$
by choosing $c_d$ sufficiently small after $P_0,C$, since
$q=P_0/R$. The same reasoning works with any polynomial upper
bound on $t$ after adjusting the height exponent.

Apply the [exact balancing construction](spectral-blocks.md#exact-balancing-for-smaller-ratios)
with this $a$ and pivot law $\mu$ conditioned on the good set.
For clarity, if $\delta=2q/\mu(G)$ and $b=a/(1-a)$, the first
factor differs from one on allowed entries by at most $b$ and
its row mean error is at most $\delta+b$. Each subsequent
correction contracts the row error by $\delta+b$ and changes
allowed entries by at most $1+b$ times the current error. Thus
the limiting factors have mean one, vanish on forbidden pairs,
are orthogonal to $V$ after subtracting one, and on allowed entries
satisfy
$$
 |f-1|\le b+(1+b)\frac{\delta+b}{1-\delta-b}
 \le \sqrt q/4 .
$$
The row variance is at most $\delta+q/16\le3q$ eventually. Hence
the signed energy $\mathbb E_i\langle f_i-1,T(f_i-1)\rangle$
is at most $3q/(100P_0 k)$. This is an admissible pivot in the
[potential argument](spectral-blocks.md#paying-for-changes-of-law).
Use it whenever the count is too small. In the range of the cubic
tail test one can also use the other two updates in that argument.
The same budget covers any sequence of these updates, proving (1)
and the assertion about simultaneous tests.

## A diagonal correction at the same law

We can enforce the vector test for every ratio considered here.
In the [Gaussian reweighting step](spectral-blocks.md#paying-for-changes-of-law)
use $\gamma=\min(q,1/\log^2 k)$ in place of $q$ **only** for the
variance of the multiplier and use $e^{-2\gamma}$ for the decay
per change of weights. The graph scale remains $q$. The clipping
error $O(e^{-1/(8\gamma)})$ is now smaller than any inverse power
of $k$ throughout. A failed vector test at $\theta=1/(1000P_0)$
gives a decrease of at least $\theta q\gamma/(2k)$, so there are
at most $3k/(\theta\gamma)$ changes of weights. The total decay
exponent is still at most $6k/\theta$. The starting constants and
pivot budget are unchanged.

Here is an equivalent matrix form of the test. On the support put
$M_{xy}=\mu(x)T_{xy}\mu(y)$. The vector condition says that
$\operatorname{tr}(MX)\ge-\theta/k$ for every positive semidefinite
$X$ with diagonal at most one, by Gram factorization. Consequently
there are $b_x\ge0$ with $\sum b_x\le\theta/k$ and
$M+\operatorname{diag}(b)\succeq0$. Indeed if the compact convex set
of these candidate matrices missed the closed positive semidefinite
cone, a strictly separating linear functional would have the form
$X\succeq0$ with
$\operatorname{tr}(MX)+(\theta/k)\max_x X_{xx}<0$.
To see positivity, test the functional on all nonnegative multiples
of rank-one matrices. Dividing by the positive maximum diagonal
contradicts the vector condition. The converse follows by taking
the trace against $X$.

Thus multiplication by $b_x/\mu(x)$ repairs the quadratic form on
$L^2(\mu)$ at mean cost at most $\theta/k$. In particular, for any
$0<\rho<1$, deleting a set of mass at most $\rho$ leaves a principal
restriction with spectrum bounded below by $-\theta/(\rho k)$
in the original unnormalized measure. This last restriction alone
need not preserve the positive eigenvalue count. The count and the
mean-cost certificate hold together **before** restriction.

## Checks and limitations

The finite diagnostic
passed in priority-one job `splewis1217a` on weighted looped cycles
of orders 48 and 64 with spaces of dimensions three and five.
It checked the identity decomposition, a signed sampling law on
unit vectors of the first-moment ball, and balancing by linear
programming. The maximum row errors after 12 and 11 iterations
were below $10^{-11}$. These checks cover finite identities.
The net estimate and the asymptotic threshold rely on the proof.

For general graphs, $\operatorname{tr}(T^2)\le 2/q$ alone allows
$O_d(kt)$ eigenvalues at this cutoff. Thus a gap of order
$k\log(t/k)$ remains between the rank forced by this argument and
that elementary ceiling. A way forward would be to exclude high
rank **together with** the surviving positive cubic mass and the
lower bound on all vector tests.

# Equality at one size forces the entire interior profile

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Research draft. All graphs are triangle-free. Write $n=|G|$,
$a=\alpha(G)\to\infty$, $L=\log a$ and $i_k$ for the number of
independent $k$-sets. All logarithms are natural. The local
conditioning argument uses the idea in [Davies, Jenssen, Perkins
and Roberts, proof of Theorem 3](https://arxiv.org/pdf/1606.01043#page=4).
The proof below is self-contained. It gives another route to
the leading exponent in the [coefficient bounds](independent-counts.md)
without using their convexity calculation. Independent review
and priority are open.

## Statements

Let $Z_G(z)=\sum i_k z^k$. For $0\le t\le1$ write

$$
\lambda_t=a^{t-1},\qquad F_a(t)=\frac{\log Z_G(\lambda_t)}{aL},
\qquad m_a(t)=F_a'(t)=\frac{\mathbb E_t |S|}{a}.
$$

Here $S$ has probability $\lambda_t^{|S|}/Z_G(\lambda_t)$.
For every fixed $0<t<s\le1$ we obtain

$$
m_a(t)\le t+o(1),\qquad
F_a(s)\ge F_a(t)+\frac{s^2-t^2}{2t}\,m_a(t)-o(1). \tag{1}
$$

In particular every subsequential uniform limit $F$ has
$F(0)=0$, $t^2/2-F(t)$ nondecreasing, and $F(\sqrt x)$ convex
in $x$ on $[0,1]$.

**Rigidity.** If for even one fixed $0<t_0<1$,

$$
\log i_{\lfloor t_0a\rfloor}=(t_0-t_0^2/2+o(1))aL, \tag{2}
$$

then the same holds for every fixed $0<t<1$ on that sequence.
The order $n$ need not be assumed near the upper Ramsey bound.
In fact $F_a(t)\to t^2/2$ uniformly, and $m_a(t)\to t$
at every interior point. Nothing here forces the corresponding
count of maximum sets.

**Graph consequence.** Under (2), for each fixed $0<t<1$ a
typical $S$ at activity $\lambda_t$ leaves, after discarding a
vanishing fraction of the available vertices, an induced graph
$H$ with

$$
|H|\sim t a^{2-t},\qquad
d(H)\sim\Delta(H)\sim t a^{1-t}L,\qquad
\alpha(H)\sim(1-t)a. \tag{3}
$$

Thus $\alpha(H)\sim |H|\log d(H)/d(H)$ simultaneously at
every fixed polynomial scale in (3), with a separate sample
for each scale.

## What is left after sampling

Fix $0<t<1$, put $\lambda=\lambda_t$, $K=|S|$,
$U=V\setminus N[S]$, $X=|U|$, and $Y=2e(G[U])$. Write
$D_v=d_{G[U]}(v)$ for $v\in U$, and $\mu=\mathbb E K$.
Adding one or two ordered vertices, or marking a vertex
already selected before adding one, gives

$$
\lambda\mathbb E X=\mu,\quad
\lambda^2\mathbb E(X^2-X-Y)=\mathbb E K(K-1),\quad
\lambda\mathbb E KX=\mathbb E K(K-1).
$$

Consequently

$$
\mathbb E(\lambda X-K)^2=(1+\lambda)\mu+\lambda^2\mathbb E Y.
\tag{4}
$$

The contact identity summed over all sizes gives

$$
\mathbb E\sum_{v\in U}(1+\lambda)^{D_v}=n-\mu. \tag{5}
$$

For each marked exterior vertex remove all its selected
neighbors. The inverse can add any subset of its remaining
neighbors since they are independent. This is where
triangle-freeness enters.

We have $n\le a(a+1)$ since $\Delta\le a$ and a maximal
independent set dominates. Jensen applied to all marked pairs
$(S,v)$ with $v\in U$ gives

$$
\lambda^2\mathbb E Y\le
\mu\frac{\lambda}{\log(1+\lambda)}
 \log\!\frac{\lambda(n-\mu)}{\mu}=O(aL).
$$

For the last bound use $\mu\le a$ and
$\mu\log(a/\mu)\le a/e$. Thus $\lambda X=K+o(a)$ in
probability. By (5) the expected number of vertices in $U$
with $D_v>(tL+\sqrt L)/\lambda$ is at most

$$
n(1+\lambda)^{-(tL+\sqrt L)/\lambda}=o(a/\lambda).
$$

Delete these vertices to obtain $H$. With probability tending
to one,

$$
|H|=(K+o(a))/\lambda,\qquad
\Delta(H)\le(tL+\sqrt L)/\lambda,\qquad
\alpha(H)\le a-K. \tag{6}
$$

## Bounding the size and counting extensions

For a triangle-free graph $J$ of order $N$ and maximum degree
at most $D$, let $\nu$ be its expected independent-set size
at activity $z>0$. Then for $N>0$,

$$
D\nu\ge \frac{z}{(1+z)\log(1+z)}
(N-\nu)\log\!\frac{z(N-\nu)}{\nu}. \tag{7}
$$

To prove this, weight each pair of an independent set and a
marked exterior vertex by the set's weight. Expose the marked
vertex and the selections outside its closed neighborhood. If
$B$ neighbors are available, the number of contacts has law
$\mathrm{Bin}(B,z/(1+z))$. Its mean is at most
$D\nu/(N-\nu)$ after averaging, by counting edges from the
selected set. The probability of zero contacts is
$\nu/[z(N-\nu)]$ by the one-vertex identity, and is at least
$(1+z)^{-\mathbb E B}$ by Jensen. Combining gives (7).

Suppose $K/a\ge h>0$ on the event in (6), with fixed $h$.
For any fixed $t<u<1$, apply (7) to $H$ at $z=\lambda_u$.
Since $\nu\le a$ and $N\ge (h-o(1))a/\lambda_t$, the
logarithm is at least $(u-t)L+\log(h-o(1))$. Thus

$$
\frac{\nu}{a}\ge \frac{h}{t}(u-t)-o(1). \tag{8}
$$

Using $\nu\le a-K$ and then taking $u$ arbitrarily close to
one rules out every fixed $h>t$. This gives the first part of
(1). Integrating (8) using the logarithmic derivative of $Z_H$
gives, for fixed $t<s\le1$,

$$
\frac{\log Z_H(\lambda_s)}{aL}\ge
\frac{h}{2t}(s-t)^2-o(1). \tag{9}
$$

One can first integrate on closed subintervals of $(t,s)$,
where the error is uniform, then exhaust the interval.

## Combining two colors

The exact change of weights is

$$
Z_G(2\lambda_s)=Z_G(\lambda_t)\,
\mathbb E_t\!\left[
(\lambda_s/\lambda_t)^K Z_{G[U]}(\lambda_s)\right]. \tag{10}
$$

Color each vertex of an independent set with one of two
colors. The first color is $S$, and the second is any
independent set in $G[U]$. Both colors receive weight
$\lambda_s$ per vertex. The factor in (10) pays for changing
the first color's activity.

Pass to a subsequence with $m_a(t)\to m$. For $0<h<m$, the
event $K/a\ge h$ has probability bounded away from zero since
$K/a\le1$. Intersect it with (6) and use (9) in (10).
Also $Z_G(2\lambda_s)\le2^a Z_G(\lambda_s)$. We obtain

$$
\liminf (F_a(s)-F_a(t))\ge
h(s-t)+\frac{h}{2t}(s-t)^2
=h\frac{s^2-t^2}{2t}.
$$

Let $h\uparrow m$. For $m=0$ use monotonicity. This proves (1)
without needing concentration of $K$ or passage of a derivative
through a limit.

## Rigidity and convexity

The functions $F_a$ are convex and 1-Lipschitz, since
$m_a'(t)=L\operatorname{Var}_t(K)/a\ge0$ and $0\le m_a\le1$.
Also $F_a(0)\le n/(a^2 L)=o(1)$. Take a uniformly convergent
subsequence with limit $F$. At each differentiability point
of $F$ the derivatives converge, by bounding them by secants
on both sides. Thus $F'\le t$ almost everywhere by (1). This
proves monotonicity of the deficit and $F(t)\le t^2/2$.

For $P(x)=F(\sqrt x)$, (1) says that at each interior
differentiability point,

$$
P(y)\ge P(x)+(y-x)P'(x)\qquad(x<y\le1).
$$

To see that forward tangents suffice, fix $y$. The slope
$(P(y)-P(x))/(y-x)$ has nonnegative derivative almost everywhere
in $x<y$, and is locally absolutely continuous in $(0,y)$.
Thus it increases weakly, giving the three-point convexity
inequality. Use continuity for $x=0$.

Under (2) the single term $i_{\lfloor t_0a\rfloor}
\lambda_{t_0}^{\lfloor t_0a\rfloor}$ forces $F(t_0)\ge t_0^2/2$.
The deficit is zero up to $t_0$ by monotonicity. Convexity of
$P$ and $P(0)=0$ give $P(y)\ge y/2$ for $y\ge t_0^2$, so
the deficit also vanishes thereafter. Every limit is the same.

For a fixed interior $t$, the one-term inequality gives
$\log i_{\lfloor ta\rfloor}/(aL)\le t-t^2/2+o(1)$.
To see the reverse, choose fixed $u>t$ below one. At activity
$\lambda_u$, $K/a\to u$ in probability, by the upper-tail
bound after (8) and $m_a(u)\to u$. Hence some $j/a\to u$
has probability $\exp(-o(aL))$, giving
$\log i_j/(aL)=u-u^2/2+o(1)$. For $k=\lfloor ta\rfloor$ use
$i_j\le i_k\binom{n}{j-k}$ by taking a $k$-subset first.
The loss in the normalized logarithm is at most
$2(u-t)+o(1)$ since $n\le a(a+1)$. Let $u\downarrow t$.

## Sharp residual graphs and a converse

Under (2), (6) with $K/a\to t$ gives the order and the upper
bounds on maximum degree and independence number in (3).
Equation (8) as $u\uparrow1$ gives the matching lower bound
on independence number. To check average degree use
$\alpha(J)\ge (1-o(1))N\log d/d$ at average degree $d\to\infty$.
Here is a short derivation. Run the random greedy independent
set process with rate-one clocks on surviving vertices and
delete the closed neighborhood of each selected vertex.
At time $x$ let $B$ be the expected order and $Y$ the expected
doubled edge count. Then $B'=-B-Y$ and
$Y'=-2\mathbb E\sum_v d_v^2\le-2Y^2/B$ since adjacent
vertices have no common neighbors. Hence $q=Y/B$ satisfies
$q'\le q-q^2$ and $q\le1+d/(1+dx)$ by comparison.
Thus $B\ge N e^{-2x}/(1+dx)$. Integrating the selection rate
$B$ up to $1/\log d$ proves the claim.

In $H$ the random ordering bound gives
$d(H)+1\ge |H|/\alpha(H)$, so $\log d(H)\sim(1-t)L$.
The average-degree estimate now gives
$d(H)\ge(1-o(1))t L/\lambda_t$. This proves (3).

In particular the following two existence statements are
equivalent, allowing passage to a subsequence.

1. Some triangle-free sequence attains (2) at a fixed interior
   point.
2. There are triangle-free graphs $J$ with $D=\Delta(J)\to\infty$,
   $N=|J|=D^{2+o(1)}$ and
   $\alpha(J)\sim N\log D/D$.

For the forward direction take (3) for fixed $t$ successively
approaching zero, choosing a sufficiently large graph each time.
The order exponent relative to $D$ tends to two since
$(2-t)/(1-t)\to2$. For the reverse, put $a=\alpha(J)$.
Then $\log D\sim\log a$ and $N/a\sim D/\log D$. In (7)
at $z=\lambda_t$ we have $\nu\le a=o(N)$ and
$\log(z(N-\nu)/\nu)\ge(t-o(1))L$. This gives
$m_a(t)\ge t-o(1)$. Integrate and recover coefficients as above.
The exponent $2+o(1)$ permits subpolynomial factors in the
order. This equivalence does not identify the Ramsey constant.

## The lower tail of contacts

The exact contact equations impose a further condition on
any sequence satisfying (2). At fixed $0<t<1$ weight pairs
$(S,v)$ with $v\notin S$ proportionally to $\lambda_t^{|S|}$.
Write $C_v=|N(v)\cap S|$. Then for every fixed $0\le x\le t$,

$$
\Pr(C_v=\lfloor xL\rfloor)
=a^{-\,[t-x+x\log(x/t)]+o(1)}, \tag{11}
$$

where $0\log0=0$. The exponent is the one for a Poisson
variable of mean $tL$. The assertion concerns this marked-pair
law. It does not claim a Poisson approximation in total
variation or a count for each individual $S$.

Indeed (3) at arbitrarily small fixed parameters implies
$n=a^{2+o(1)}$. Let $\mathbb E_0$ be expectation for pairs
marked in $U$ instead of the entire exterior. With
$D=D_v$ and $\lambda=\lambda_t$ the contact transform is

$$
\mathbb E z^{C_v}
=\frac{\mu}{\lambda(n-\mu)}
\mathbb E_0(1+\lambda z)^D. \tag{12}
$$

The prefactor is $a^{-t+o(1)}$. Under the new marked law
$\lambda D/L\to t$ in probability. To see this, (4) and
$K/a\to t$ imply $\lambda X/a\to t$ in mean square, so
weighting outcomes by $X$ preserves events of probability
tending to one. By (3) almost all vertices of the trimmed
graph have degree at least $(t-o(1))L/\lambda$, giving the
lower tail estimate for $D$. The upper tail follows from
(5) and Markov's inequality.

Taking coefficients in (12), for $r=\lfloor xL\rfloor$ we get
the prefactor times $\mathbb E_0\binom Dr\lambda^r$.
Restrict to $D\ge(t-o(1))L/\lambda$ and apply Stirling's
formula to obtain the lower bound in (11). For the upper
bound at $0<x\le t$, choose $z=x/t$. With
$\theta=\log(1+\lambda z)/\log(1+\lambda)=z+o(1)$, concavity
gives $\mathbb E_0(1+\lambda z)^D\le
(\mathbb E_0(1+\lambda)^D)^\theta=a^{tz+o(1)}$.
Use $\Pr(C_v=r)\le z^{-r}\mathbb E z^{C_v}$. At $x=0$
use (12) directly.

## A quantitative test at the midpoint

Suppose that some fixed $\epsilon>0$ improves the maximum-degree
independence bound to

$$
\alpha(J)\ge(1+\epsilon)N\log D/D
$$

for every triangle-free graph with maximum degree **at most**
$D\to\infty$ and $N=\Theta((D/\log D)^3)$, allowing the onset
to depend on the two constants in $\Theta$. Then

$$
\limsup_{a\to\infty}\frac{(R(3,a+1)-1)L}{a^2}
\le\frac{1}{1+\epsilon/2}.
$$

Indeed take any limiting positive order ratio $c$ on a sequence
with independence number $a$. Equation (7) at $t=1/2$ with
$D=a$ gives $\mathbb E K/a\ge c/2-o(1)$. By (6), along a
subsequence there are outcomes with $K/a\to h\ge c/2$,
$N\sim h a^{3/2}$ and degree ceiling
$D=(L/2+\sqrt L)\sqrt a$. Now $D/\log D\sim\sqrt a$.
The proposed improvement gives $1-h\ge(1+\epsilon)h$,
as required. Maximum-order graphs have independence number
exactly $a$, since otherwise an isolated vertex could be added.

The improvement assumed in this test is open here. The entropy
and contact arguments above are compatible with equality in all
leading exponents. They do not construct a realizing graph or
exclude one.

# Varying the starting bound with the density

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Integer checker](../../experiments/exchanges/ratio_hybrid/vary.cpp) · [Contraction and parameters](../../experiments/exchanges/ratio_hybrid/vary.hpp) · [Replay](../../experiments/README.md)

This is a computer-assisted proof draft. The arithmetic checks finite
inequalities. The underlying graph implication needs independent review
and has no Lean verification here. We make no priority claim.

## Results

Using natural logarithms, the calculation gives
$$
 \limsup_{k\to\infty}\frac{\log R(k,k)}{k}\le 1.22867987618482,
 \qquad \boxed{R(k,k)\le 3.41672^k\quad\text{eventually}.}
$$
For sufficiently large $k$, simultaneously for all integers $t\ge k$,
$$
 \boxed{R(k,t)\le\binom{t+k-2}{k-1}
       \exp\big(-.1576 k-.01\min(t-k,k)\big).}
$$
In particular the saving is at least $.1676k$ in the exponent when $t\ge2k$.
No explicit threshold for $k$ is obtained.

The earlier [uniform estimate](uniform-diagonal.md) gave the eventual
base $3.41955$ and log saving $.156785 k$. Each stage there used the
same initial bound for all densities in its chain. Here the relative
cost of the two clique orders changes from row to row. In the outer
calculation it can even favor opposite color orders at opposite ends.
A curved bound provides an entire family of linear upper bounds.
Select the one appropriate to each density, paying for every subsequent
increase in weight using a completed higher-density row.

## What can change in a row

Use the [pair implication and local certificate](dense-contraction.md#the-graph-implication)
of the symmetric argument, based on [Chen, Fan and Wang](https://arxiv.org/abs/2612.04894)
and [Gu's weight change and simultaneous contraction](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/cbbd4f87ad3630d1eeefce5c0a193b7f8664ca63/diagonal-ramsey/paper/diagonal_ramsey_bounds.tex).
A global plane $(a,b)$ bounds $\log(R(u,v)-1)$ by $au+bv+o(N)$
uniformly for $2\le u,v\le N$. A density plane bounds the log order of
avoiding graphs with red density at least a specified threshold.

**Row lemma.** In a finite chain, each row may start with any global
plane, including a convex combination of available global planes.
Suppose each has an additional common allowance $\Lambda N$ with
$\Lambda\ge0$. If the initial free weight of a row is $w_*>0$ and its
final weight is $w$, its density bound needs at most
$(1-w_* /(1+w))\Lambda N$ in addition to its stated plane and $o(N)$.

Indeed the row starts with the global bound on the second set. Fix its
second coefficient for that whole row. The unrestricted step costs no
allowance for the first set. A later step of size $\Delta$ uses a
completed density plane and by induction costs at most $\Delta\Lambda N$.
Summing and dividing by $1+w$ proves the claim. Any earlier row used in
an increment must already give the required bound for all relevant
orders. Taking coordinatewise minima of different planes could violate
that requirement. Convex combinations preserve it. A finite list of
rows has a common multiplier $\mu<1$.

## Closing the new estimates together

Normalize by $m=(k+t)/2$ and set $y=(t-k)/(t+k)$. Write
$$
 Q(y)=1.22905-.812y^2-.35y^4,\qquad O=(1.06,.31899).
$$
We prove the global plane $O$ in either order together with the tangent
planes of $mQ(y)$ for $|z|\le .31$. For $\alpha=.812,\ \beta=.35$ they are
$$
 (h+d,h-d),\quad
 h=.614525+\tfrac12\alpha z^2+\tfrac32\beta z^4,\quad
 d=\alpha z+2\beta z^3 .
$$
Indeed $2h-2dy=Q(z)+Q'(z)(y-z)$. Only finitely many tangents are used
as inputs, but the proof below gives them all with a common error term.

Let $\Lambda$ be the limsup, as $N$ increases, of the maximum positive
excess of the log order over these planes, divided by $N$, for orders
from 2 through $N$. The maximum also ranges over the indicated compact
set of planes. This quantity is finite by the binomial bound. All planes
therefore hold with allowance $\Lambda N+o(N)$.

**From the outer plane to the tangents.** Sort $k\le t$. On $0\le y\le.32$
the checker covers 414 consecutive intervals. With a single split
$\delta$ on each interval, red density at least $.5-\delta$ uses one
chain from $O$, and otherwise blue density above $.5+\delta$ uses a
second chain from $O$ with colors exchanged. Both use 200 rows. For
each interval the checker bounds both resulting linear functions of
$y$ by $Q(y)$ at both ends, rounding $Q$ down. Concavity proves the
comparison throughout. This gives $mQ(y)$ with reduced allowance,
hence every tangent bound on this range. At $.32$ the original outer
plane is below $mQ(y)$ in normalized units and its slope is more
negative than every tangent slope. For this tail use the **improved**
outer plane obtained in the next paragraph from the original allowance.
The two implications both start from the original allowance. Reversing
colors gives negative $y$.

**From the tangents to the outer plane.** For the last entry of the
parameter table in the checker set $a=1.06$ and choose $x$ just above
$e^{-a}$, testing $-\log x\le a$. At red density $1-x$ construct two
chains of 1,950 rows starting each row with a tangent plane.
Their final second coefficients straddle $a$. Interpolate at exactly
$a$ and round the first coefficient up. The result is
$(.31886021580467,1.06)$. If red density is lower, pass to a largest
blue neighborhood and reduce the blue target. As in the
[degree argument](dense-contraction.md), the second coefficient covers
every such step and one uses the density estimate only at the end.
Swapping colors gives $O$ with reduced allowance.

Taking the largest multiplier from the finitely many rows proves
$\Lambda\le\mu\Lambda$, so $\Lambda=0$. The same endpoint checks now give
the quartic bound itself for $|y|\le.32$. The other six entries of the
parameter table are additional consequences, proved by exactly the same
degree step after closure.

## The diagonal calculation

Here are the seven proved global planes in the orientation used to start
the final chain.

| First coefficient | Second coefficient |
|---:|---:|
| .93 | .38312244082609 |
| .96 | .36689822742218 |
| .99 | .35155806565880 |
| 1.015 | .33940468713517 |
| 1.035 | .33007003479251 |
| 1.05 | .32328459685722 |
| 1.06 | .31886021580467 |

For each row let $x$ be one minus its density and $X$ the last such
value. The checker uses two quadratics in $(X-x)/L$, one choosing a
starting plane and the other a starting tangent for the local inequality.
In the outer construction $L=.18$ and the first polynomial chooses $z$
clipped to $[-.31,.31]$. In the final construction $L=.1544$ and the
first polynomial chooses the first coefficient, interpolating between
adjacent entries in the table and clipping to the endpoints. The
second polynomial always chooses the parameter $s$ of the unrestricted
local certificate. The exact integer choices are in the checker.

| Final rows | Fixed starting plane at 1.05 | Varying starting plane |
|---:|---:|---:|
| 600 | 1.22878281364988 | 1.22869850316918 |
| 2,400 | 1.22876501417813 | 1.22867987618482 |

Both columns use the stronger outer bounds. They use separately tuned
starting tangents. The fixed column is a control, with no claim of
optimality. At density one half the last varying plane is
$(.76001016000226,.46866971618256)$. Some color has this density or
higher. The sum of the coefficients is below $1.22868$, and the checker
gives $\log(3.41672)\ge1.22868102655032$. The strict margin absorbs the
uniform error and the passage from $R-1$ to $R$.

## Uniform savings

Set $c=.1576$ and $b=.01$. First take $\rho=k/t\in[.01,.52]$.
Use the six planes from the [previous middle-range proof](uniform-diagonal.md#seven-intervals-away-from-equality)
through $H=(.319905,1.06)$, in that order. The new outer plane implies
$H$ by reversal and weakening. The same six planes now use endpoints
$$
 .01,\ .0184,\ .0314,\ .0721,\ .1924,\ .3933,\ .52.
$$
At both endpoints of each interval the checker verifies that the rate
per $t$ is strictly below
$(1+\rho)\log(1+\rho)-\rho\log\rho-(c+b)\rho$.
Concavity extends the comparison to the entire interval, giving at least
the required saving since $\min(t-k,k)\le k$.

For the overlapping range $0\le y\le.32$, use the entropy per $m$
$$
 E_*(y)=2\log2-(1-y)\log(1-y)-(1+y)\log(1+y)
 \ge 2\log2-\frac{y^2}{1-y^2}.
$$
The inequality follows by bounding the second derivative of the entropy
loss on $[0,y]$ and integrating twice. The desired upper target per $m$ is
$B(y)=E_*(y)-c(1-y)-2by$, since here $t-k\le k$.

On $[.003,.32]$, subtract $Q$ from $B$ and drop the positive quartic
term in the difference. A lower bound is
$$
 2\log2-1.22905-c(1-y)-2by
 -\left(\frac1{1-.32^2}-.812\right)y^2 .
$$
It is concave and the checker verifies strict positivity at both ends.
On $[0,.003]$ use eight consecutive intervals with complementary density
splits. Starting at $y_0$, take $\delta=.37y_0$ rounded down. Use the
diagonal calculation at zero. Otherwise use the final varying construction
with endpoints $.5\pm\delta$ and local seed constant shifted by
$\pm.177y_0$ with the indicated integer rounding. Use 900 rows below
$y_0=.0002$ and 450 thereafter. Both color bounds are strictly below
$B$ at both endpoints by the entropy inequality. Concavity of $B$
extends the comparison to each interval.

The two compact ranges overlap since $(1-.32)/(1+.32)<.52$.
Finitely many strict margins absorb the uniform $o(t)$ errors and the
$O(\log k)$ difference from the log binomial coefficient for $t\le100k$.
For $t>100k$ the [sparse tail](uniform-diagonal.md#the-sparse-tail)
already saves more than $.1676 k$ eventually. This last step avoids
using an $o(t)$ error when $t/k$ is unbounded.

## Arithmetic details

The checker uses the [directed log and divergence bounds](dense-contraction.md#integer-audit).
The scale is $10^{14}$. For each signed $z$, it rounds the common part
$h$ up, computes upper and lower bounds for $|d|$, and rounds both
coefficients of the tangent plane up. The tail comparison uses an
upper bound for $2|d|$ at $.31$. The code checks each accepted increment
against both local inequalities after rounding. Floating point proposes
parameters. Only integer comparisons accept them. The decimal base in
the output is informational. The logarithm comparison certifies the
stated base. The two replays used the same checker with different
compilers, so their agreement does not replace a review of its logic.

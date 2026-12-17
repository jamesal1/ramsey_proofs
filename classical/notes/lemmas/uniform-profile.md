# An increasing exponential saving for every target ratio

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Compact checker](../../experiments/exchanges/ratio_hybrid/uniform.cpp) · [Near equality](../../experiments/exchanges/ratio_hybrid/uniform_near.cpp) · [Replay](../../experiments/README.md)

This is a computer-assisted proof draft. Its dependencies include the
[combined density argument](joined-envelope.md), the [powered excess
recursion](powered-excess.md) and the [half product](../../../off-diagonal/Discard/HalfBound.lean).
The graph and asymptotic arguments need independent review. The full
claim is outside Lean. No priority claim is made.

## Statement

Use natural logarithms and put
$$
 C=\log\frac{e}{e-1},\quad y=\frac{t-k}{t+k},\qquad
 f(y)=.15769+.15y+.14y^3+(C-.44769)y^{100}.
$$
For all sufficiently large $k$, simultaneously for **all** integers
$t\ge k$, the draft gives
$$
 \boxed{R(k,t)\le\binom{t+k-2}{k-1}\exp(-k f(y)).} \tag{1}
$$
The function is strictly increasing from $.15769$ to $C=.458675145\ldots$.
The first three terms handle the compact range. The high power matches
the sparse limit while changing the moderate ratios very little.
There is no optimality assertion about this choice of polynomial.

This strengthens the [earlier comparison](joined-envelope.md) at every
$t>k$. For $0<y\le 1/3$, divide the extra saving by $y$ and observe that
$(1-y)(.15+.14y^2)$ decreases to a value greater than $.10462$.
Beyond $1/3$ the earlier coefficient was constant. The diagonal base
$3.41645$ from the earlier proof remains available separately.

There is a stronger sparse conclusion. Let $a$ be the unique solution
in $[1.2100,1.2101]$ to $2a+e^{-a}=e$ and let
$\tau=2-1/(a+1)<1.548$. For every fixed $\eta>0$ and all sufficiently
large $k$, uniformly for $t\ge k^{\tau+\eta}$,
$$
 R(k,t)\le \binom{t+k-2}{k-1}(1-1/e)^k
        \exp\left(-\tfrac12 W(k,t)\right),\qquad
 W(k,t)=\min\left\{k,\frac{t^a}{k^{2a-1}(\log k)^{10}}\right\}. \tag{2}
$$
In particular the exact factor $(1-1/e)^k$ holds for $t\ge k^{1.548}$.
The [sparse proof](uniform-sparse.md) below uses two compact comparisons
from this page to match the full profile. The [separate proof of (2)](uniform-sparse.md#the-exact-sparse-factor-also-follows-without-the-density-calculations) needs only the powered split and the half product.

The [subsequent sparse transfer](sparse-threshold.md) gives a larger
discount and reaches $K k^\tau(\log k)^{\tau-1}$ using the continued
product. The compact argument below is unchanged.

## The compact obligations

Let $r=t/k$ and define
$$
 E(r)=(1+r)\log(1+r)-r\log r,\quad
 F(r)=E(r)-f\left(\frac{r-1}{r+1}\right),\quad
 G(r)=\log(e-1)+\log(r+3).
$$
Write $E(0)=0$. We show that for some fixed $\epsilon>0$, eventually
$$
 \log R(k,t)\le
 \begin{cases}
 k(F(r)-\epsilon)& 1\le r\le250,\\
 k(G(r)-\epsilon)& 0<r\le250.
 \end{cases} \tag{3}
$$
Both inequalities apply in the overlap. The positive margin in the
second is needed because $G$ will serve as the base of an induction.
Stirling's formula on $1\le r\le250$ costs $O(\log k)$, proving (1)
there. The sparse argument handles the rest.

To check concavity write $m=(k+t)/2$ and
$$
 B(y)=2\log2-(1-y)\log(1-y)-(1+y)\log(1+y)-(1-y)f(y).
$$
Then $kF(r)=mB(y)$ and
$B''(y)=-2/(1-y^2)+2 f'(y)-(1-y)f''(y)<0$ on $[0,1)$.
Indeed $f''\ge0$ and $(1-y^2)f'(y)<1$ since
$(1-y^2)y^{99}\le2/100$ (sum the geometric series up to degree 99)
and $C-.44769<.011$. Thus $F$ is concave as well, since
$F''(r)=2B''(y)/(1+r)^3$. The function $G$ is concave directly.

## Near equality and the quartic

For $0\le y\le .04$ use the same half-density plane and the same list
of global planes as the [combined proof](joined-envelope.md).
On each interval one threshold is fixed in red and its complement
in blue. The program checks both affine costs at both ends against
$$
 2\log2-\frac{y^2}{1-y^2}-(1-y) f(y) \le B(y),
$$
rounding the left side down. These comparisons are strict. The
539 consecutive intervals therefore give a strict margin throughout by
concavity of $B$. The local seed and density shift proposals, row counts
and endpoint checks are in the near-equality checker. Zero uses the
previously proved plane $(.76021436516176,.46838588904461)$.

For $.04\le y\le.33$ the combined proof supplies
$Q(y)=1.22878-.85y^2-.42y^4$. Its entropy loss estimate
$y^2+y^4/(6(1-y^2))$ is at most $y^2+.19y^4$ here. Consequently
$$
 B(y)-Q(y)>
 -.000176+y(.00769-.14 y^2+.37 y^3)-.011y^{100}>0 .
$$
Indeed the expression in parentheses is at least
$.00769-4(.14)^3/(27(.37)^2)>.0047$. These comparisons cover through
$r=1.33/.67>1.95$. For $0\le r\le2$ the symmetric plane
$.61439(1+r)$ lies strictly below $G(r)$ at both ends.

## From ratio 1.95 through 250

Use only the original [18 global planes](dense-envelope.md) and their
reversals as initial inputs. Orient each plane $(u,v)$ to give a log
bound $ut+vk+o(t)$ here. For each $b=1.25,1.275,\ldots,5.35$ in
increasing order perform the following steps.

1. Choose $x$ just above $e^{-b}$ and check $-\log x\le b$.
2. Apply the [variable starting plane lemma](varying-start.md#what-can-change-in-a-row)
   to two 235-row calculations at red density $1-x$. Start each
   row with the interpolated global plane at its proposed red coefficient,
   using an endpoint outside the available range. The proposal is
   quadratic in the relative distance of its density from $1-x$.
   The local starting tangent is constant within each calculation.
3. Choose the two starting tangents so that the final blue coefficients
   straddle $b$. The checker brackets them between $.43x$ and $.59x$
   and performs six bisections, retaining the sign constraint after
   each. Interpolate the two resulting density planes at blue coefficient
   $b$. The [degree argument](dense-transfer.md#a-degree-step) then
   removes the density condition. Insert the resulting global plane
   in the hull before moving to the next $b$.

This generates 165 new bounds without circular assumptions. The
[integer implementation](../../experiments/exchanges/ratio_hybrid/uniform.hpp)
checks the same two local inequalities as the earlier contraction with
larger allowed blue costs. Each global plane pays the uniform error only
a fixed finite number of times.

The compact checker uses the resulting planes to cover $[1.95,250]$
in 39 intervals. For each interval, one plane lies strictly below both
$F$ and $G$ at both ends. Concavity gives the inequalities everywhere
between them. The integer checker uses $.010985146$ as an upper bound
on $C-.44769$ and $.541324854$ as a lower bound on $\log(e-1)$.
It rounds the argument of $f$ up before evaluating the polynomial.
Finitely many strict margins absorb all uniform errors, as required
for (3). No interval estimates are inferred from sampled ratios.

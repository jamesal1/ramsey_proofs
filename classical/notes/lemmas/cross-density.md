# Interpolating fixed ratios and transferring the sparse discount

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Integer calculation](../../experiments/exchanges/ratio_hybrid/cross_regimes.cpp) · [Rational margins](../../experiments/exchanges/ratio_hybrid/cross_checks.py)

Computer-assisted mathematical draft, outside Lean. Natural logarithms.
Write $Q=\binom{t+k-2}{k-1}$, $y=(t-k)/(t+k)$ and $r=t/k$.
All conclusions are eventual as $k\to\infty$. The dense part inherits
the graph implications of the [eighteen-plane argument](dense-envelope.md)
and the [quartic comparison](joined-envelope.md).

## Diagonal and bounded ratios

The new half-density plane has coefficients
$(a,b)=(.76021478853545,.46837784000304)$. Thus
$$
 \limsup_{k\to\infty}k^{-1}\log R(k,k)
 \le1.22859262853849<\log(3.4164181).
$$
Uniformly for all $t\ge k$, the previous
[profile](uniform-profile.md#statement) $f$ can be increased to
$\max\{f(y),.157696\}$ in the exponent of $Q\exp(-k f(y))$.
For $2\le r\le2.5$ one can also take the maximum with
$.216+.045(r-2)$. At $r=2.28$ the saving can be taken as $.23026$.

**Inputs.** Take the hull after the quartic tangents and the five
global estimates of the [joined calculation](joined-envelope.md#recomputing-the-outer-estimates).
Use the gaps between consecutive first coefficients
$.96,1,1.04,1.06,1.08$. First propose the midpoint of each gap,
then the quarter and three-quarter locations of each original gap
in order. Mix the two endpoint controls linearly for each proposal.
These are proposals only. For a target coefficient $a'$ use the
same integer density threshold $1-x$ with $-\log x\le a'$ as
in the outer step of the joined calculation. Use 1,100 rows with
seed offsets $\pm.0008$.

The two density bounds at that threshold straddle $a'$ in their
second coefficients. Interpolate those **bounds** at $a'$, apply
the [degree step](dense-transfer.md#a-degree-step), then reverse
colors. Retain each improvement and its reversal immediately.
This is a finite sequence of unconditional global planes. The
final four proposals did not improve the hull. Recompute the
$1.06$ plane using 5,000 rows with offsets $\pm .00038$, obtaining
$(1.06,.31874713263622)$. Insert that plane and its reversal.
The half-density calculation now uses the joined controls and
6,800 rows on this enlarged hull. All row tests use the old directed
integer implementation and its hypotheses. The result improves the
off-diagonal input at $1.06$ as well as the final discretization.

At least one color has density one half or more. For $0\le y\le
.00004$ its cost per $(k+t)/2$ in either orientation is at most
$a(1+y)+b(1-y)+o(1)$. The rational check compares this line at
both ends to
$$
 2\log2-y^2/(1-y^2)-.157696(1-y).
$$
This is a concave lower estimate for the target entropy expression.
Above this interval $.15769+.15y\ge.157696$ and the old profile
suffices. On $2\le r\le2.5$ the checker finds a single global
plane on each interval of length $.01$ lying below
$$
 (1+r)\log(1+r)-r\log r-.216-.045(r-2)
$$
at both ends, with margin greater than $.00060457$. Concavity
extends each check over its interval. The comparison at $2.28$
uses the best supplied plane there. The positive margins absorb
the uniform little-oh errors and rounding from Stirling. The
rational logarithms use the first 45 positive terms of the
series for $2\operatorname{arctanh}((x-1)/(x+1))$.

## Smaller loss on the sparse side

The [sparse transfer](sparse-threshold.md#transfer-proof) starts
with a shift of $20k$. Use the [compact bound for
$G$](uniform-profile.md#the-compact-obligations) instead at the
bottom of the recursion, so that the shift need only be $3k$.
This also allows the later quadratic discount in the earlier
shift-three comparison.

Set $B=1-1/e$, $s=1/(e-2)$ and let $\gamma$ solve
$1.5\gamma+e^{-\gamma}=e$. Put $b_0=1.5\gamma-1$.
Fix $A_0$ so the [square-root starting estimate](square-root-ramsey.md#uniformity-of-deletion)
holds for $t\ge S(k)=A_0 k^{3/2}\log k$ with additional exponent
$.003k$. For $250k<t<S(k)$ put
$u=.001(t/S(k))^\gamma$ and $F(u)=u+100u^2$. We get
$$
 \boxed{\displaystyle
 \log(R(k,t)/Q)\le k\log B+\frac{5k^2}{2t}-kF(u)+O(\log k).} \tag{1}
$$
This supplies a quantitative correction in the transition range.
It leaves the critical power $1.314061354\ldots$ unchanged.

Use the induction in the sparse transfer with precisely these
parameters, replacing $20$ by $3$ in the shift and capping the
argument of $F$ at $.002$ as usual. The starting comparison uses
$F(.002)=.0024<.003$. Bounded $k$ are handled by a constant
prefactor. Below $250k$ including equality, the compact bound has
a uniform positive margin and $u=o(1)$ since $\gamma>0$.
For the interior calculation write
$$
 T=t+3k,\quad h=k/T,\quad q=h/B,\quad
 m_0=b_0u+100(2b_0+1)u^2,\quad p=1-q e^{-2.99h-m_0}.
$$
Here $m_0\le 2u$ since $b_0<1.54$. The previous blue row pays
$m_0$ as before, with $3(k-1)\ge2.99k$ for large $k$. The density
gap $q/(2k)$ remains valid. Put $v=p^s-\exp(-seh)$.

At $m_0=0$ the [quadratic degree comparison](uniform-sparse.md#the-blue-degree-pays-for-part-of-the-discount)
gives $v/q\ge1+.018sh$. Indeed $h\le1/253$ and
$$
 2.99-2.99^2 h/2+(s-1)(1-5.98h)/(2B)-s e^2 B/2>.018 .
$$
Restoring $m_0$ adds at least
$s(1-5h)(1-e^{-m_0})$ to $v/q$ by convexity, using $s-1<1$
and $2.99+1/B<5$. Since $m_0\le.002$ this gives
$v/q\ge 1+s(.008h+m_0-m_0^2/2)$. Apply
$\log(1+z)\ge z-z^2/2$ and $(x+y)^2\le2x^2+2y^2$ to obtain
$$
 \log(v/q)\ge s(.007h+m_0-8u^2),\qquad q\le v<4h .
$$
Here $s<1.4$ so $(s+.5)m_0^2\le7.6u^2$.

The [second-set estimate](uniform-sparse.md#retaining-the-discount-on-the-second-set)
keeps the linear part of the discount, losing at most
$3\gamma hu+\gamma^2u^2/2$ per $k$. In the combined exponent
the linear $u$ terms cancel by $b_0+e^{-\gamma}=e-1$, the
$h$ term is nonpositive by $3\gamma u<.007$, and the quadratic
coefficient is $100(e^{-\gamma}-b_0-1)+\gamma^2/2+8<0$.
This is the same contradiction with the polynomial prefactor as
in the transfer. Finally the [Stirling comparison](uniform-sparse.md#removing-the-polynomial-prefactor)
gives (1), using $t\le S(k)$ to keep the error logarithmic.

## Checks

jobs `crossbounds1216a` and `crossbounds1216b` produced identical
planes under GCC and Clang with undefined-behavior checks. The
rational comparisons passed in `crosschecks1216a`. The checker reuses
the prior proof inputs. It checks scalar inequalities and contractions,
leaving the underlying graph and asymptotic arguments for review.

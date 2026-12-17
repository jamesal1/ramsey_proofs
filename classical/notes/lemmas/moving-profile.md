# Tracking the logarithmic cost above three sevenths

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Deficit entropy](../targets/degree-extend.md) · [Earlier stopping argument](degree-profile.md) · [Constant terminal cost](constant-profile.md) · [Frontier](../../README.md)

**Mathematical draft outside Lean.** Write $L=\log t$, $\ell=\log L$,
$m=k-2$, $v=\log(m+1)/L$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$.
Let $J_a(x)=0$ for $x\le a$ and
$J_a(x)=x-a+(1-x)\log((1-x)/(1-a))$ otherwise. Put
$$
 L'=L-\ell,\qquad a_t=\frac{3L-12\ell}{7L'},\qquad
 E_m=L^8m^{15/2}t^{-7/2}.
$$
Uniformly for $0\le m\le t^{.47}$ the previous drafts give
$$
 \log R(k,t)\le b_m+\tfrac74 L'J_{a_t}(\log(m+1)/L')
       +O(v+E_m).                         \tag{1}
$$
For $m=O(t^{7/15}/L^{16/15})$, this gives
$$
 R(k,t)\le e^{b_m+O(v)} t^{C(v)} L^{D(v)},\qquad
 C(v)=\tfrac74 J_{3/7}(v),\quad
 D(v)=\tfrac54 z-\tfrac74\log(1-z),\quad
 z=\frac{(v-3/7)_+}{1-3/7}.                                  \tag{2}
$$
Here $D(7/15)<.205$. The earlier $L^{O(1)}$ overhead has an
explicit exponent. The error $E_m$ still prevents polynomial
accuracy at $m=t^{7/15}$.

**Proof flow.** Give the last interval a relative rate increase
proportional to $1/\sqrt u$. On the branch with too few vertices,
reduce the rate as the order falls by successive factors of two.
Charge each change to the square of the current order. This permits
a larger stopping threshold. Keep the logarithm in the row divisor
when integrating the local price.

## The last interval

It suffices to consider $t^{.41}\le H\le t^{.475}$. Here
$A=B=t/H^2\ge t^{.05}$, $p=H/t$. Keep the preliminary policies,
depth and weights from the [profile proof](degree-profile.md#local-scales).
For sufficiently small fixed $c>0$ and large absolute $C_*$ set
$$
 U=\min(H,c Bp^{-1/2}L^{-5/2}),\qquad
 \sigma=\sqrt{U/H},\qquad f=-\log\sigma+C_*,\qquad q=(H-f)/t.
$$
Use vertex mass ceiling two throughout, as in the
[bounded experiment](weighted-clock.md#weight-alarm-and-order).
For moment order $1000(d+10)L$ the log moment cost
$O((d+10)^2L^2/A)=o(1)$ works even with this ceiling.
The unrooted moment alarm $t^{40(d+10)}$ pays for the order
floor and $d$ roots since the rates are at least $1/t$.

Begin on a clean unrooted graph, at $U-2p\le u_s\le U$,
with current base rate $q_0\le q$, $q_0/q=1-O(L/U)$, order
factor $8\tau\le y_s\le 8$, $\tau=t^{-.27}$, and
$$
 q_0\alpha\le u_s+\log y_s-C_*+1.                           \tag{3}
$$
The main branch has $q_0=q$ and $y_s\ge\sigma$, so (3) holds.
We exclude this state when future alarm probability is at most
$\rho_2$ in the [shared experiment](shared-clock.md#which-graphs-can-use-the-induction).

Use the [deficit entropy policy](../targets/degree-extend.md#the-longer-final-interval)
with $Q(u)=q_0(1+1/\sqrt{uU})$. Since $\sum(Q-q_0)\le 2+o(1)$
and $u(Q/q_0-1)\le1$, the terminal budget is
$Q\alpha\le u+\log y_s-C_*+5$ and throughout $Q\alpha\le u$.
Include all options below in the alarm experiment from the start.
Active ranks satisfy $s\ll\sqrt{u/L}$, so $s|\log(p/Q)|=o(1)$
using $\sqrt{HL}/U=o(1)$. Deterministic rate changes move no
list and reveal no randomness. The rates are between $p/2$
and $2p$ and the list sizes still use $N_0 e^{u-H}p^s$, as
in the [predictable-rate check](one-rate-switch.md#one-permitted-change).

Up to remaining clock $w\in[L^9/2,U]$, the two tilted estimates
in the deficit entropy proof bound the accumulated upper mean
and variance of the log increment majorants by
$$
 \begin{split}
 M&\ll p(L^2\sqrt{U/B}+L^{9/4}U^{1/4})+p^2U+t^{-3},\\
 V_w&\ll pL^4 B^{-2}(1+\log(U/w))+pL^5/w+p^3U+t^{-4}.
 \end{split}                                                \tag{4}
$$
The first variance term keeps the integral of $1/u$. We have
$MU=o(1)$ since $pU^{3/2}/\sqrt B=\sqrt{(pU^2/B^2)(pUB)}
\le cL^{-5/2}$ and $U\le\sqrt c\,p^{-3/4}L^{-5/4}$, using
$pHB=1$. Also $LwU V_w\ll c^2+o(1)$ by
$w(1+\log(U/w))\le U$ and $pU\le p^{1/4}$. In a bin $[w,2w]$
the log margin over the initial base rate is at least
$1/(2\sqrt{wU})$. Cumulative deterministic losses before
the trim stop are $O(t^{-1})$. A trim requires a centered sum
at least $1/(3\sqrt{wU})$ outside the negligible truncation
event. Use tilt $400L\sqrt{wU}$. Its product with the upward
increment bound $O(p)$ is $o(1)$ and its square times $V_w$
is at most $10L$ by choosing $c$ small. The one-sided moment
bound gives probability below $t^{-100}$ per bin. The likelihood
cancellation and order argument give a successful outcome
with $y\ge y_s/3$, above the original floor.
In [terminal sampling](constant-profile.md#a-constant-price-for-the-larger-initial-rows)
divide weights by two. The short edge-link bound gives ratio
$t^{-1/2+.27+o(1)}\le t^{-1/5}$, the same local upper test gives
the triangle cap, and sampled log degree is at least
$u+\log y_s-O(1)$ since $q_0 N_0\ge e^H/2$. The constant
terminal estimate contradicts the budget.

## Small orders with several rate changes

Suppose a main run at risk at most $\rho_1$ has
$8\tau\le y<\sigma$ before or at the last interval. For its
edge deficit $\delta=1-X_2$ at rate $q$ we claim
$$
 y^2\delta=O(\sigma^2/U+\tau^2).                             \tag{5}
$$
This applies before cleanup. Continue with the posterior
adjustment at every clean selection, trimming as in the
[previous continuation](degree-profile.md#a-separate-bound-at-a-small-order-exit).
Stop below $8\tau$, above eight, on risk above $\rho_2$, or
on nonpositive edge credit at a clean state. At a clean clock
in $[U-2p,U]$ invoke the last interval.

Count levels $j=1,2,\ldots$ in order. At the first time
$y<\sigma 2^{1-j}$ reduce the rate by a factor $1-4/U$,
processing all levels passed, including at the initial state.
After processing crossed levels, check cleanliness again
at the reduced rate. Repeat after each trim. For $u\le U$
enter the final interval when clean, before any further
selection. No levels are needed below the lower exit. Keep
$q_0=q(1-4/U)^j$ until another crossing, even if $y$ increases.
At most $O(L)$ changes occur. After $j$ changes
$q_0\alpha\le u-f-j$. Indeed at each change $u\ge U-2p$,
$f+j=O(L)$, so the upper budget drops by at least one.
Between changes a selection pays the clock decrement exactly.
At final entry $y_s\ge\sigma 2^{-j}$, ensuring (3).
Thus this last exit is impossible.

Use the [edge credit](../targets/cubic-selection.md#credit-and-ordinary-moves)
with time discount $1-32\sum q_h^2$ over this continuation.
The one-step inequality uses only the current rate and discount
increment. At the $j$-th change the credit can fall by at most
$O((\sigma^2 4^{1-j}+t^{-10})/U)$. Indeed only the normalized
edge-plus-vertex term changes, by a relative $O(1/U)$, and
the [absolute count](shared-clock.md#absolute-counts-and-transfer)
at rank two bounds this term by $O(y^2+t^{-10})$ even before
cleanup. Hence all changes cost $O(\sigma^2/U)$. Trims cannot
decrease credit.

At each selection the conditional expected cost is at most
$O(q_0^2 y^2[I(H/u)^{3/4}+q_0])$ with $I=L^{3/2}/\sqrt{BH}$.
Sum by dyadic clock blocks. At block entry the expected squared
order factor on active paths is $O(\sigma^2)$ by stopping
$y^2/(1+C p^2)^i$ at entry or prior exit, with $i\le3H/p$
the selection count. The same estimate holds before any given
selection index counted from block entry. There are $O(h/p)$
steps in a block with upper clock $h$. Thus total expected
cost is $O(\sigma^2(pHI+p^2H))=O(\sigma^2/U)$ because
$UpHI\le c/L$ and $Up^2H=pU/B$. Risk and upper-order exits
have probability $O(t^{-10})$ by the same stopped estimates.
Credit on the lower exit is $O(\tau^2)$. This proves (5).

Apply (5) at the first small-order exit of the principal policy.
For $y<8\tau$ use the direct edge bound. The signed debt is
nonnegative above $\tau$ by the earlier deterministic transfers,
and the rare risk exit is unchanged. The exit cost times $H$
is bounded since $H\sigma^2/U=1$. All other terms are those of
the [previous stopping proof](degree-profile.md#stopping-and-summation).
Thus for input divisor $D_0$,
$$
 H-D_0\le\tfrac12\log(H/U)+O(1+X+F^{2/3}X^{1/3}),             \tag{6}
$$
with $X=H/T_*$ and $F=(d+30)L$ as there. If $U=H$, apply
the last interval directly at entry when $D_0\le H-f$, with
the initial closed-degree rounding slack obtained by taking
$D_0\le H-f-1$.

## Charging only the roots already taken

We can replace $F$ in (6) by $L$ up to an absolute factor.
This is needed to obtain (1) with no mixed logarithmic term. We spell out how
the rate changes interact with the rank induction since the
full descent can still use $d$ roots.

Use $M(u)=\min(T_*,u/L)$ in the
[one-switch weights](one-rate-switch.md#the-weights-and-the-conversion-at-a-call),
keeping $W_i=a_iM$, $a_i=2^{-b_i^*}$. Instead of the original
downward switch permit a deterministic move to any strictly
larger level $j\le d$ at clock $u$, decreasing the current
rate by a factor $1-4(j+30)L/u$. Only on this move may one
take additional links, with total root count at most $j$.
Allow any intervening restrictions and also a jump with
zero new roots, used for the same graph in (12).
This option is separate
from the unrooted small-order and final-interval options.
There are at most $d$ such moves on any path. Keep the same
list references. At positive level $j$ the new budget is
$q_j\alpha\le u-(j+30)L$ by the rate decrease and subsequent
selections. This suffices for the switched terminal contradiction
with at most $j$ roots. The accumulated log rate change on any
path down to clock $u$ is $O(d^2L/u)$, so the active-rank
comparison still costs $O(d^2\sqrt{L/u})=o(1)$ in addition to
the initial rate discrepancy. The alarm and risk proofs apply
to this enlarged tree by the same block sums.

Prove (9) of the [shared induction](shared-clock.md#which-graphs-can-use-the-induction)
in decreasing level order. A run proving (9) stays at its
current rate and level $i$. To do the deterministic transfers
at any running graph, compare each desired descendant at level
$j>i$ **directly** to the result of a single permitted jump
from $i$ to $j$ at this graph. In the original rate coordinates
use the domain $y\le Y_j/2$. On the first ordinary links
$2(4Y_i)=Y_{i+1}/2$, and each subsequent ordinary link at most
doubles the factor. The actual descendant factor is within
$Y_j$ by (3) of the one-switch proof. Intermediate order factors
at the reduced rate are at least their original values, so a
chain above the old floor is permitted. Below the old floor
the trivial bounds apply as before. A deterministic jump cannot
increase alarm risk and $\rho_{i+1}\le\rho_j$.

For the conversion at $j$ the new value of $hM(u)$ is at most
$4(j+30)$. Thus the additive error in the converted (9)
is $O((j+30)2^{O(j+1)}a_j)$, still arbitrarily small relative
to $\delta_j$ uniformly in $j$ by choosing the initial geometric
weight exponent large. All multiplicative factors on the finitely
many ranks are $1+o(1)$ uniformly since $d^3 L/u=o(1)$.
We obtain (9) with $3\delta_j$ in the caller's coordinates.
The deterministic (11) on these descendants is now obtained
by backward induction at that same rate, using the direct
comparisons just proved for **every** deeper level. No factor
three is compounded. This gives (12), (14), (15) and the trim
payment in the running graph as in the original conversion.

The remaining drift estimates only use the common weight
ratios, $M\le T_*$, $M(H)/M(u)\le H/u$ and the relative
one-step bound $M(u-q_i)/M(u)\ge1-q_i/u$. The
[three-quarters interpolation](fourth-power-transfer.md#combining-with-a-variance-test)
therefore still applies. The entry positive sum is bounded
since $M(H)f/H=O(1)$, and the terminal weight is no larger
than $a_d T_*$. The initial edge payment is now
$O(\max(X,L^{2/3}X^{1/3}))$, proving the claimed replacement.

## Row comparison

Use as heights the right side of (1) with sufficiently large
positive constants on the error terms. The correction increments
are nonnegative and $o(1)$. For $H=H_j$ and
$x=\log(j+1)/L'$ we have $b_j\ge(j+1)L'(1-x)$ and
$$
 \tfrac12\log(H/U)
 =\left(\tfrac74\log(j+1)-\tfrac34 L+3\ell\right)_++O(1)
 =\tfrac74 L'(x-a_t)_++O(1).
$$
Convexity and $J_a+(1-x)J_a'=(x-a)_+$ pay this term up to
$O(1)$ in $H_j-t\exp(H_j-H_{j+1})$. The derivative term
uses $L'\Delta x\ge1/(j+2)$ and the quadratic exponential
error for this increment costs $O(L/j)$. The $v$ correction
pays an arbitrary constant. In the induction include a further
positive multiple of $E_j^{1/3}$ alongside $E_j$. For each power
$j^r$ here $r\ge 5/2$, so its increment multiplied by $b_j$
is at least $rL/2$ times its value. The corrections have total
increment $o(1)$, so the exponential retains at least half this
payment. This pays $X+L^{2/3}X^{1/3}$ since $X=O(LE_j+t^{-.005})$.
Below $H=t^{.41}$ use the earlier constant-price rows.
All initial link caps persist by monotonicity. Absorb $E_m^{1/3}$
into $O(v+E_m)$ using $v\ge .4$ or polynomial decay for smaller
positive $v$. This proves (1) through $m\le t^{.47}$. Above
that point $E_m$ dominates $L$, so the deficit entropy bound
implies the same statement through $m\le c_0\sqrt{t/L^3}$ for
a sufficiently small absolute $c_0$.

Taylor expansion in $\ell/L$ gives the stated $D(v)$ in (2),
with remainder $O(\ell^2/L)$ by bounded second derivatives on
either side and continuous first derivatives at the moving join.
The remainder is needed only for $v>.4$. The indicated endpoint
gives $E_m=O(1)$, and $E_m=o(v)$ below $v=.4$ for $m\ge1$.
At $m=0$ the bound is exact. For example at
$m\sim t^{7/15}/L^{16/15}$ one may instead write the multiplier
as $O(t^{C(7/15)}L^{.0753})$. Indeed the exponent on $L$ is
$D(7/15)-(16/15)C'(7/15)=1/12+(7/60)\log(14/15)<.0753$.

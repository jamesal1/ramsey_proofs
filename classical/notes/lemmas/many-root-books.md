# Page counts from many common neighbors

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Two roots](book-pairs.md) · [The general hit plan](../../../off-diagonal/Discard/HitScale.lean)

**Mathematical draft.** Write $B_{m,s}=K_m\vee\overline K_s$,
with extra edges allowed between pages. Let $L=\log t$ and
$H=\log(st)$. For $s\ge t$, $H=o(t^{1/3})$, put
$r=1+\lfloor\log s/L\rfloor$. Then, uniformly as $t\to\infty$,
$$
 \boxed{R(B_{2,s},K_t)\le (1+o(1))\,s(t/H)^2 H^{1/r}.}        \tag{1}
$$
The same conclusion holds using any integer $r\ge2$ with
$s\ge t^{r-1}$. For a fixed $r$ it suffices that
$s\gg t^{r-1}H^{2-r-1/r}$ in the sense of a ratio tending to
infinity, still with $s\ge t$.

* At $s=t$ this recovers the leading $1/\sqrt8$ coefficient.
  The [signed estimate](book-signed.md) has more precise errors there.
* At $s=t^2$ the bound becomes $(1+o(1))t^4/(3L)^{5/3}$.
  At $s=t^d$ for fixed integer $d\ge1$ the power of $(d+1)L$
  in the denominator is $2-1/(d+1)$.
* If $\log s\sim c L\log L$ with $c>0$, the multiplier on
  $s(t/H)^2$ is at most $e^{1/c}+o(1)$. If instead
  $L\log L=o(\log s)$, we obtain
  $$
    (1/4-o(1))\,s(t/H)^2\le R(B_{2,s},K_t)
                     \le (1+o(1))\,s(t/H)^2.                \tag{2}
  $$
  In fact the lower bound holds throughout $s\ge t$, $H=o(t^{1/3})$.
  This gives matching order as soon as $\log s=\Omega(L\log L)$.

The extra roots cost a power of the original density for each
additional intersection. Larger page counts pay for that cost.
Keeping the number of edges in the upper count is important even
if the desired bound concerns the maximum number of pages.

## A finite moment inequality

Let $G$ have $n$ vertices, $\alpha(G)\le t$ and ordered open edge
density $p>0$, counting all $n^2$ pairs in the denominator.
Write $s_e$ for the codegree of an oriented edge and
$S_r=(\operatorname{avg}_e s_e^r)^{1/r}$. For every integer $r\ge1$,
$$
 \boxed{1\le\frac{t}{np^r}+tp\left(\frac{S_r}{np^2}\right)^r,
 \qquad n\le t p^{-r}+S_r p^{-2}(tp)^{1/r}.}               \tag{3}
$$
Take $r$ independent uniform roots with replacement. Let $J$ be
their common neighborhood, $h=|J|$ and $M$ its ordered edge count.
Then
$$
 \mu=\mathbb E h=\sum_x(d_x/n)^r\ge np^r,\qquad
 \mathbb E M=\sum_{e}(s_e/n)^r=n^2p(S_r/n)^r.
$$
By random-order independence and Cauchy, $h^2\le t(h+M)$,
hence $\mu^2\le t(\mu+\mathbb EM)$. We may substitute $np^r$
on the left of $\mu^2-t\mu\le t\mathbb EM$ by monotonicity
above $t$ and nonpositivity below $t$. This proves the first
inequality. If $z=t/(np^r)<1$, use $1-z\le(1-z)^{1/r}$ for
the second. For $z\ge1$ it is immediate.
The [integer test](rounded-pages.md#the-two-root-count) also
gives $2bnp^r\le n^2p(S_r/n)^r+b(b+1)t$ for all integers $b\ge1$.
Only (3) uses a moment in place of the maximum in the proof
of (1). The density step below needs a maximum cap.

## A flexible choice of hit parameters

Here is the precise consequence of the existing finite Lean lemmas
used in this draft. Assume $\alpha(G)\le t$, mean degree at most
$D=e^Y$, $Y\ge1.5L$, and maximum edge codegree at most
$$
 K D Y^{1+\lambda}/t,\qquad \lambda\in\{0,1\}
$$
for fixed $K\ge1$. If $Y=o(t^{1/(3+\lambda)})$, then
$$
 \alpha(G)\ge(1-o(1))\,nY/D.                                \tag{4}
$$
When $Y\le L^4$ the relative error can be taken $O_K(\log Y/Y)$.
The parameter choice and the asymptotics here are outside Lean.

To check this, use [Frame.of_cap](../../../off-diagonal/Discard/HitState.lean)
and [run](../../../off-diagonal/Discard/HitIndependence.lean).
In the notation of [Plan](../../../off-diagonal/Discard/HitScale.lean)
put $h_0=\log Y$, choose a fixed $c>10+\log K$, and set
$$
 g=\min(h_0,L-(3+\lambda)h_0-c),\quad
 H'=Y+2e^{-g},\quad h=\log H',\quad
 A=L,\qquad D_{\rm plan}=L_{\rm plan}=L-\lambda h-c .
$$
Use $H'$ as the plan height. Here $g\to\infty$, $g\le h$ and
$D_{\rm plan}-3h-g/2\to\infty$. The padded degree condition
holds since $e^{-2e^{-g}}\le1-e^{-g-2}$ eventually. The edge
cap fits $e^{H'+h-D_{\rm plan}}$. The order bound follows from
$n\le t(D+1)\le e^{2H'}$ by random ordering. Take the power
$\lceil e^{h+6}\rceil$.

* If $Y\le L^4$, take two hits and $u=5h+2c+50$. Then
  $h=O(\log L)$ and $g=h_0$. The first floor and first edge
  alternatives follow by substitution.
* Otherwise take $b=\lceil L\rceil$ hits and $u=3L^2$.
  Now $b(h+\log b+18)+L\le D_{\rm plan}+u+80$ since
  $h\le L/3$ eventually. Also
  $b(D_{\rm plan}-3h-g/2-140)\ge L+20$ eventually, giving
  the second edge alternative and the first floor alternative.

In both cases $10u\le H'$, $L_{\rm plan}+u+2h\le H'$ and
$3h+g/2+100\le L_{\rm plan}$ eventually. The remaining size
conditions follow from $h\to\infty$. Thus the conclusion of
the finite argument is $\alpha\ge (H'-u-3h-1000)n/e^{H'}$,
which gives (4).

## The upper and lower bounds

Write $B=s(t/H)^2 H^{1/r}$. Fix $\delta>0$ and restrict an
avoiding graph to $n=\lceil(1+\delta)B\rceil$. We must have
$p\ge (1-o(1))H/t$. Indeed for any fixed $0<\xi<1/4$ apply
(4) with $D=(1-\xi)nH/t$ if the mean degree is at most $D$.
Then $Y=H-(1-1/r)\log H+O_\delta(1)$ and the page cap
$s\le 4DY/t$ holds. The conclusion gives more than $t$
independent vertices. This proves the density claim by taking
$\xi$ arbitrarily small.

Both terms on the right of (3) decrease in $p$. The second is
at most $(1+o(1))B$, using $S_r\le s$. The first, even with
$p\ge H/(2t)$, divided by $B$ is at most
$$
 \frac{t^{r-1}}s\,2^r H^{2-r-1/r}=o(1).
$$
For $s\ge t^{r-1}$ this is uniform since the bound with prefactor
one decreases for $r\ge2$ at large $H$. The same calculation
gives the stated fixed-$r$ extension. This contradicts the choice
of $n$ and proves (1).

More generally for fixed $m\ge2$ the independent edge construction
gives
$$
 R(B_{m,s},K_t)\ge (2^{-m}-o(1))s(t/H_m)^m
 \quad(s\ge t,\ H=o(t)).
                                                               \tag{5}
$$
Here $H_m=H+(m-2)L$. Use $p=(2+\xi)H_m/t$ and $n=\lfloor(1-\xi)s p^{-m}\rfloor$
for fixed $0<\xi<1/4$. For each $m$-set its common neighborhood
off the set has binomial mean at most $(1-\xi)s$, so the chance
of any excessive page count is at most
$n^m e^{-\Omega_\xi(s)}=o(1)$. The log expected number of
independent $t$-sets is at most
$t\log(en/t)-p\binom t2$. We have $\log(en/t)\le H_m+O(1)$, so the expectation vanishes. Let $\xi$ decrease to zero.

## Growing spines and arbitrary joins

Put $H_i=H+(i-2)L$ for $i\ge2$. Suppose $s\ge t$,
$H=o(t^{1/4})$ and $mL=o(t^{1/3})$. The following explicit
recursion avoids needing $H_i$ as an exact height. Take a real
upper bound $N_2=(1+o(1))B$ from (1), rounding up if necessary.
For $i\ge3$ use $Y=\log N_{i-1}$, $\lambda=1$ at $i=3$ and
$\lambda=0$ thereafter. Use the parameters in (4) with $K=10$.
Define
$$
 D_i=(H'-u-3h-1000)\exp(Y-H'),\qquad N_i=tN_{i-1}/D_i .
                                                               \tag{6}
$$
Then $R(B_{m,s},K_t)\le\lceil N_m\rceil$. Indeed $N_{i-1}$
bounds every vertex degree. At $i=3$ an edge link has maximum
degree below $s$, hence order at most $st$ by random ordering.
This fits $10N_2Y^2/t$ since $Y=H+L+O(\log H)$.
After that the edge link has order at most $N_{i-2}$, which
fits $N_{i-1}Y/t$ by $D_{i-1}\le\log N_{i-2}\le Y$.
Avoiding orders are strictly below the previous unrounded bound.
Thus the finite estimate in (4) proves each step. By induction
the heights increase and are at most $H+(i-2)L+O(1)$ at
step $i$ since $\log N_2\le H+L+O(1)$ and $D_i>1$.
At the third step the height is $o(t^{1/4})$ and subsequently
$o(t^{1/3})$, as required.

For fixed $m$ this reads
$$
 \boxed{R(B_{m,s},K_t)\le(1+o(1))
 \frac{s\,t^m H^{1/r}}{H^2\prod_{i=3}^m (H+(i-2)L)}.}        \tag{7}
$$
Indeed $\log N_{i-1}=H+(i-2)L+O_m(\log(H+L))$ and
$D_i\sim\log N_{i-1}$. In particular for $L\log L=o(\log s)$
and $\log s=o(t^{1/4})$, the order lies between
$(2^{-m}-o(1))s(t/H)^m$ and $(1+o(1))s(t/H)^m$.
Here $H_m\sim H$ in the lower bound (5).
For $s=t^d$ at a fixed integer $d\ge1$ the denominator in (7)
is $(d+1)^2 L^m\prod_{i=3}^m(d+i-1)$ before the factor
$H^{1/r}$ in the numerator.

Every upper bound here applies to $K_m\vee J$ with
$s=R(J,K_t)$ in the stated range. An $m$-clique with at least
$s$ common neighbors already forces the join or an independent
$t$-set. The lower construction is stated for books only.

## Beyond the height range

For arbitrary larger $s$, one can freeze any admissible page
count $s_0\le s$ and multiply a bound $N_0$ at $s_0$ by
$(1+o(1))s/s_0$ when $m\log(2N_0)=o(s_0)$. Indeed take a
uniform sample of $\lceil N_0\rceil$ vertices out of
$\lceil(1+\delta)N_0 s/s_0\rceil$. Conditional on the roots,
each retained spine has hypergeometric page count of mean at
most $(1-\delta/2)s_0$ for fixed small $\delta>0$ and large
$N_0$. The expected number of violations is at most
$\lceil N_0\rceil^m e^{-\Omega(\delta^2s_0)}=o(1)$.

One can freeze at a fixed small multiple of the limiting power,
with a constant loss. In (4), assume $Y\le e^{-100}t^{1/(3+\lambda)}$,
$K=10$, use $c=14$ and $g=4$ in the large-height case. Then
$D_{\rm plan}-3h-g/2-140\ge 100$ eventually, and the conclusion
is at least $.9nY/D$. For the base row at
$H\le e^{-110} t^{1/3}$ take $n=\lceil 10B\rceil$ and
$D=.8nH/t$. The same argument forces $p\ge .8H/t$, contradicting
(3) since its right side in the order bound is at most
$(.8^{-2}+o(1))B$. At $m\ge3$ fixed and
$H\le e^{-110} t^{1/4}$, take the divisor $.8Y$ in each
successive row. The same cap verification works. Freezing these
bounds gives, for fixed $m$ and $\log s=\Omega(L\log L)$,
$$
 R(B_{m,s},K_t)=O_m\left(s\left(\frac{t}
 {\min\{H,t^{\gamma_m}\}}\right)^m\right),\quad
 \gamma_2=1/3,\qquad \gamma_m=1/4\ (m\ge3),
$$
with dependence also on the constant in the growth condition.
In particular $R(B_{2,s},K_t)=O(s t^{4/3})$ for
$\log s\ge t^{1/3}$. The proof gives no matching lower bound
when $\log s/t^{\gamma_m}\to\infty$.

## A two-sided estimate when the spine also grows

Write $W=\log s+m\log(t/m)$. Fix $\epsilon>0$ and positive
constants $c,C$. Uniformly for
$$
 2\le m\le t^{2/3-\epsilon},\qquad
 s\ge t,\qquad
 m\log s\ge cL\log L,\qquad
 \log s\le C(t^{1/4}+mL),
$$
the linked drafts give
$$
 \boxed{\log R(B_{m,s},K_t)=\log s+m\log(t/W)+O_{\epsilon,c,C}(m).}
                                                               \tag{8}
$$
Thus the factor inside the $m$th power is determined within
constant multiples. For example this applies at $s=t$ as soon
as $m\ge c\log\log t$. A fixed spine instead requires many
more pages.

For the lower bound we can use
$s((1/2-o(1))t/W)^m$. In (5) use $p=(2+\xi)W/t$ and
$n=\lfloor s((1-\xi)/p)^m\rfloor$. Now $W=o(t)$,
$W\ge m$ and $\log(en/t)\le W+1$, so independent sets are
excluded in expectation as before. A given spine has expected
page count at most $(1-\xi)^m s$. The exponential moment
bound for reaching $s$ is at most
$\exp[-s(a-1+e^{-a})]$ with $a=-m\log(1-\xi)$.
Since $(a-1+e^{-a})/a$ is increasing and $m\ge2$, the
exponent is at most $-\Omega_\xi(ms)$. This pays for all
$n^m$ choices as $\log n=O(W)=o(s)$. Let $\xi$ decrease
to zero. The extra factor of $m$ in this tail permits spines
larger than $\sqrt t$.

For the upper estimate $W\asymp H+mL$ in the stated range.

* For $m\le t^{.30}$ first suppose $H\le e^{-110}t^{1/4}$.
  The constant version of (6) with $.8Y$ still applies since all
  later heights are $O(H+mL)=o(t^{1/3})$. At the small heights
  use the small-height plan in (4). At the first step, increasing
  $Y$ by $O(L)$ is harmless when the large-height plan is used.
  Each step adds at least $L/2$ to the height since the divisor
  is at most $t^{1/3}$. Hence the denominator including the first
  $H^2$ is at least $(c_1(H+mL))^m$ for an absolute $c_1>0$.
  Indeed $H+(i-2)L\ge(i/m)(H+mL)/2$ for $2\le i\le m$,
  and $m!\ge(m/e)^m$. Finally $\log H/r=O_c(m)$ since
  $r\ge\log s/L$, $H\le 2\log s$ and
  $m\log s\ge cL\log L$ (split at $\log s=L^2$).
  For larger $H$ freeze at $\log(s_0t)\sim e^{-111}t^{1/4}$
  as above. The sampling condition holds since $m\log N_0$
  is polynomial in $t$ while $s_0$ exceeds every polynomial.
  The two quantities $H+mL$ before and after freezing are
  comparable with constants depending on $C$.
* For $t^{.30}<m<t^{1/3}$, $W\asymp_C mL$.
  Use the join product with a fixed page
  parameter, giving $O(s\sqrt L/t)V_m$. Each factor
  $w_i\ge c_2 iL$ uniformly for $i\le m$ (separate $i<30$
  and use $\log(iL)\le L/3+\ell$ thereafter).
  The factorial and the extra $\sqrt L$ are covered by the
  stated error.
* For $t^{1/3}\le m\le t^{2/3-\epsilon}$ still $W\asymp_C mL$.
  Use the join bound with no auxiliary colors
  at $k=m+1$. Its logarithmic parameter is at least
  $(1.5\epsilon-o(1))L$. The order is therefore at most
  $s\binom{t+m-1}m(O_\epsilon(1)/L)^m$ up to rounding.
  This proves (8).

The upper estimate transfers to joins as above. No lower bound
for an arbitrary joined graph is implied.

## A continuous transition in the base

For $m\to\infty$, $m\le a\sqrt{t/L^3}$ with sufficiently small
fixed $a$, $s\ge t$, $H=o(t^{1/4})$ and
$m\log s/(L\log L)\to\infty$, write
$$
 z=\frac{m\log(t/m)}{W},\qquad
 g(z)=\exp\left(1+\frac{1-z}{z}\log(1-z)\right).
$$
Use continuous endpoint values $g(0)=1$, $g(1)=e$. Then
$$
 \boxed{\frac12-o(1)\ \le\
 \frac Wt\left(\frac{R(B_{m,s},K_t)}s\right)^{1/m}
 \ \le\ g(z)+o(1).}                                       \tag{9}
$$
In particular the upper factor tends to one if $\log s\gg mL$
with ratio tending to infinity, to $e/2$ if
$\log s\sim m\log(t/m)$, and to $e$ if $\log s=o(mL)$.
The lower factor comes from the same random construction as (8).

First take $m\le t^{.30}$. In (6), $D_i=(1-o(1))\log N_{i-1}$
uniformly, since the heights satisfy the little-oh conditions of
(4). Thus $D_i\asymp H+iL$ for $3\le i\le m$, by the same
increment bounds as above. Put $D_1=D_2=H$ as bookkeeping.
Then
$$
 \log N_m=\log s+mL-\sum_{i=1}^m\log D_i+o(m)
$$
since $\log H/r=o(m)$ by the stronger growth condition. For
the intermediate orders, summing
$|\log(D_i/m)|\le O(1+\log(W/m)+\log(m/i))$ costs
$O(m(1+\log(W/m)))=o(W)$, uniformly also for partial sums.
Consequently
$$
 D_i/W=1-z+zi/m+o(1)
$$
uniformly. The shift of one index costs $O(L/W)=o(1)$.
Both sides before the error are bounded below by a constant
times $i/m$. Hence the first $\delta m$ terms of either
logarithmic average cost $O(\delta\log(e/\delta))$, and on
the rest we can take Riemann sums uniformly in $z$. This gives
$$
 \frac1m\sum_{i=1}^m\log(D_i/W)
 =\int_0^1\log(1-z+zx)\,dx+o(1)=-\log g(z)+o(1),
$$
proving the upper bound in (9).

For $t^{.30}<m\le a\sqrt{t/L^3}$ we have $z=1-o(1)$.
Use the join product with any fixed sampling
parameter, at a cutoff covering this interval. There
$R(B_{m,s},K_t)\le O(s\sqrt L/t)V_m$ up to rounding.
For $i\in[\delta m,m]$,
$w_i/i=(1+o(1))\log(t/m)$ uniformly and the remaining
$w_i/i$ are between fixed multiples of $L$. Take the average of
logarithms, then let $\delta$ decrease to zero. By Stirling and
$s_m=O(m/L)$ in the definition of $V_m$, the resulting bound on
$(R/s)^{1/m}$ is $(e+o(1))t/(m\log(t/m))$, as needed.

Exact diagnostic ·
[Continuation to larger spines](spine-profile.md).
The finite checks concern the incidence count and sample plan
parameters. The asymptotic deductions and the continuation have
not been formalized.

# Deficit entropy for a neighborhood report

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Degree variance](degree-variance.md) · [Constant profile](../lemmas/constant-profile.md) · [Weighted clock](../lemmas/weighted-clock.md)

**Mathematical draft outside Lean.** Put $m=k-2$, $L=\log t$,
$\ell=\log L$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$,
$v_j=\log(j+1)/L$. Set $a=3/7$ and let $J_a(v)=0$ for $v\le a$,
$J_a(v)=v-a+(1-v)\log((1-v)/(1-a))$ for $v>a$.
With the earlier weighted clock and terminal lemmas as inputs,
for a sufficiently small absolute $c_0>0$ and all sufficiently
large $t$, uniformly for $0\le m\le c_0\sqrt{t/L^3}$,
$$
 \boxed{\log R(k,t)\le b_m+\tfrac74 L J_a(v_m)
  +O\left(v_m+(v_m-a)_+\ell+\frac{L^8m^{15/2}}{t^{7/2}}\right).} \tag{1}
$$
In particular the upper multiplier on the ideal recurrence is
bounded through $m\le t^{3/7}\exp(O(\sqrt L))$. At $m=t^{7/15}$
the information term from the earlier interval is still present.

## Proof flow

Keep the [degree argument](degree-variance.md) with three changes.
Measure the entropy of each posterior profile's deficit below
the pointwise upper threshold. When a random neighbor is reported,
both the old and refined deficits have mean $O(e)$ at a typical
pair of columns, even though individual deficits may be large.
Weighted Cauchy-Schwarz thus saves another factor $e$ in the
neighborhood variance up to a log. Next, test any population of
bad centers with its own channel to bound the mean shift under
the survival law. Finally take the longer interval allowed by
these two estimates. The constant terminal argument applies on
rows where this interval starts at the initial graph.

At a clean state follow the weighted notation of
[the neighborhood report](degree-variance.md#a-report-giving-pointwise-control-outside-a-small-set).
The vertex mass law is $\mu$, $T$ is open adjacency divided by
the current selection rate $Q$, $w=T^2$, $d_x=\int T_x\le1$.
The test error is $e=1000L/\bar s$. We use $T,w\le t$,
$u\ge L^9$, $e\gg L^{3/2}/\sqrt u$, and
$e\ll L/B+L^{3/2}/\sqrt u$. All but $O(t^{-5})$ of the mass
has $1-d_x\le C e$. Call these vertices ordinary, with the
constant increased if necessary to include the convention using
closed degrees. We may make $e$ smaller than a fixed constant
throughout by increasing the parameter $C_0$ of the clock.

## A channel priced by deficit entropy

Put $\epsilon=t^{-20}$, $b=1+e+\epsilon$ and define
$$
 P(s)=\min(s,1+e),\qquad D(s)=b-P(s).
$$
For $0\le s\le1+e$ let $\phi(s)=(b-s)\log(b-s)$, and
continue by its tangent above $1+e$. For $s,s'\ge0$,
$$
 \phi(s')-\phi(s)-\phi'(s)(s'-s)
 \ge \frac{|P(s')-P(s)|^2}{2(D(s')+D(s))}.                \tag{2}
$$
Indeed the second derivative up to clipping equals $1/(b-s)$.
Truncating either endpoint beyond the threshold can only decrease
the left side, by linearity on the upper interval and convexity.

Use row law $\mu$ or any law $\nu$ obtained by conditioning $\mu$
on a subset of ordinary vertices of total mass at least $t^{-5}$.
In both cases use column law $\mu$. For a channel of likelihood
cost at most $h=u/100$, let $A_z(i)=\mathbb E[T_x(i)\mid z]$.
Outside labels of total mass $\exp(-h)$ the posterior atom is
at most $t^5 K_{\max}\exp(2h)/N\le\exp(-.6u)$, as in the
[energy calculation](triangle-endpoint.md#reporting-a-partner-label).
Hence $A_z>1+e$ on at most $t^{-40}$ column mass there.
In particular
$$
 \mathbb E_z\int (A_z-P(A_z))^2\ll t^{-38},\qquad
 \mathbb E_z\int D(A_z)\ll e.
$$
The second estimate follows from the first and the mean degree
bound for the row law. On $[\epsilon,b]$,
$|D\log D|\le 21 L D$ and the tangent continuation costs
at most $20L$ times the integrated excess. Thus
$|\mathbb E_z\int\phi(A_z)|\le C_1 e L$ for every allowed channel.

Choose a finite channel within $eL/h$ of the supremum of this
last **signed** score minus $32(C_1+1)eL$ times cost divided
by $h$. Comparison to the trivial channel gives cost at most
$h/8$. For any refinement retaining the label and of additional
cost $l$ within budget, write $A'$ for its posterior. The
linear term in (2) integrates to zero by conditional expectation.
It follows that
$$
 \mathbb E\int\frac{|P(A')-P(A_z)|^2}{D(A')+D(A_z)}
       \ll e L(1+l)/u.                                    \tag{3}
$$
The unweighted squared change in raw posteriors has the same
bound up to $O(t^{-38})$, since the denominator is bounded.

## Squared neighborhood error

Use the channel for row law $\mu$ and let $P_j^0(i)$ be the mean
of $P(A_z(i))$ for a label drawn at row $j$. Make the usual
fallback to the constant one if the row mean is below $1-Ce$,
giving $P_j$. By Jensen as in the earlier proof the fallback
row mass is $O(t^{-5}/e)=O(t^{-4})$. Set
$r_j=\mathcal P(T_j-P_j)$, where $\mathcal P$ centers in the column.
For all but $O(t^{-5})$ mass of ordinary centers we have
$$
 \|M_x\|_2^2\ll e^2 L^2/u,\qquad M_x=\int T(x,j)r_j\,d\mu(j).
                                                               \tag{4}
$$

Take any test law $\nu$ as above, and restrict to eligible
rows $j$ with $\int T(x,j)\,d\nu(x)\le2$, losing mass
$O(t^{-40})$ by the weighted upper test. Refine the channel
at eligible $j$ with success and report $x$ of subprobability
$\tfrac12 T(x,j)d\nu(x)$, independently of the old label
given $j$. Report failure otherwise. As in the earlier proof the
extra cost is at most $\log(2t)$. Write $d\alpha(j,z)$ for the
joint row and old label law, and
$$
 d\lambda_x(j,z)=\mathbf1_{\{j\ {\rm eligible}\}}T(x,j)d\alpha(j,z),
 \qquad m_x=\|\lambda_x\|\le d_x\le1.
$$
On success let $A'_{zx}$ be the posterior given the label and
report. Put
$$
 H_x(i)=\int[P(A'_{zx}(i))-P(A_z(i))]\,d\lambda_x,\qquad
 W_x(i)=\int[D(A'_{zx}(i))+D(A_z(i))]\,d\lambda_x .
$$
The key is that $W_x(i)\ll e$ outside $\nu\otimes\mu$ mass
$O(t^{-5})$.

* For the old deficit put $h_i(j)=b-P_j^0(i)$. Its mean over
  $j$ is $b-d_i$ plus the clipping loss of squared integral
  $O(t^{-38})$. Thus it is $O(e)$ off column mass $O(t^{-5})$.
  The weighted upper test on the law proportional to $h_i+e$
  gives $\int T(x,j)h_i(j)\,d\mu(j)\ll e$ there apart from
  $O(t^{-40})$ of the original $x$ mass, hence $O(t^{-35})$
  under $\nu$.
* For the refined deficit the raw part is
  $b m_x-\int_{\rm eligible}T(x,j)T(j,i)\,d\mu(j)$.
  It is at most $b-w(x,i)+O(t^{-38})$. For **each** ordinary
  $x$ the lower cross test into its open neighborhood gives
  $w(x,i)\ge 1-O(e)$ off column mass $O(t^{-5})$.
  The refined clipping loss after integration against
  $\lambda_x$ has squared integral $O(t^{-38})$ in
  $\nu\otimes\mu$, by Jensen and the refined channel's clipping
  estimate, since success contributes half of $\lambda_x\,d\nu(x)$.

Apply Cauchy-Schwarz in $\lambda_x$ with the denominator of
(3). At good pairs the factor $W_x(i)$ costs only $O(e)$.
At other pairs $|H_x(i)|\le2$. Integrating and using (3) gives
$$
 \int\|H_x\|_2^2\,d\nu(x)\ll e^2 L^2/u+t^{-5}.
$$
Centering is contractive. Restoring the raw refined posterior
before averaging costs $O(t^{-19})$ in norm over the pair,
the ineligible rows cost $O(t^{-38})$, and fallback costs
$O(t^{-3})$ using $T\le t$. This yields the claimed bound
in $\nu$ average. Testing a violating population proves (4).

## Survival bias

Write $K(x,j)=\langle r_x,r_j\rangle$ and
$\eta=L^{3/2}\sqrt{e/u}$. We claim for all but $O(t^{-5})$
of the ordinary centers
$$
 \int T(x,j)K(x,j)\,d\mu(j)\le C\eta .                       \tag{5}
$$
Test an arbitrary set of mass at least $t^{-5}$ of ordinary
centers satisfying (4), with its conditional law $\nu$. Choose
a fresh predictor on $\nu$ by the same entropy optimization,
with mean clipped prediction $P'_x$. Replacing $r_x$ in (5)
by $\mathcal P(T_x-P'_x)$ changes the value at most
$4\|M_x\|_2\ll\eta$. The fresh channel is an analytic test only.
Likewise omit fallback on the $j$ side at a cost $O(t^{-3})$
by its small mass and the bounded first absolute moments of
the centered residuals. Ineligible $j$ as in the previous section
cost $O(t^{-38})$ by $|K|\ll 1+w\le1+t$.

Use the labeled pair measure from independent rows $x,j$ of laws
$\nu,\mu$ and their private labels, with density
$\tfrac12\mathbf1_{\{j\ {\rm eligible}\}}T(x,j)$.
Both marginals are dominated by their original laws.
Apply the [two-table information proof](../lemmas/square-root-information.md#the-pairing-argument)
to the centered residuals with the clipped private predictions.
For clarity keep positive inner products with $w\le4$.
The omitted positive part is negligible by the upper test
on the open neighborhood of each fixed ordinary $x$.
The retained product is at most 40 as in the earlier calculation.
For retained mass $s>0$, take
$n=\lceil\sqrt{u/(eL)}\rceil$ observations, with factors one
plus the centered residual divided by eight. The extra report
cost at either endpoint is $O((n+1)L)=o(h)$ since
$e\gg L^{3/2}/\sqrt u$. Equation (3) controls each integrated
squared posterior gain multiplied by $s$ by
$O(eL^2(n+1)/u+t^{-38})$. Thus the telescoping estimate bounds
the integrated positive part by
$$
 O\left(\frac{sL+s\log(1/s)}{n}
          +\frac{eL^2(n+1)}{u}+t^{-38}\right)\ll\eta .
$$
For zero retained mass there is no contribution. Averaging over
private labels proves the upper bound on the mean of (5) under
every such $\nu$, which proves (5).

## The longer final interval

Take $A=t/H^2$, $B=\min(A,\sqrt H/L^2)$, $p=H/t$ as before,
and put
$$
 U=\min(H,B p^{-1/2} L^{-20}),\qquad
 \sigma=L^{-5}\sqrt{U/H},\qquad
 f=\tfrac12\log(H/U)+400\ell,\qquad q=(H-f)/t .
$$
Start with the adjusted degree experiment at clock $u_s\in[U-q,U]$,
with $Q=q(1+L^{-2}/u)$ until clock $L^9$. Keep the original
static and alarm estimates. The new predictor is still in
$[0,1+e]$ with row mean at least $1-Ce$ and thus satisfies
the weighted clock requirements. Force out the low-degree
vertices and additionally discard the survivors violating
(4) or (5), of total relative mass $O(t^{-5})$.

In the [weighted survival calculation](degree-variance.md#the-weighted-survival-law)
use the same proposal, lower rounding, upper clipping and tilted
law of density $G_x/(1-Q)$. In (5) of that proof replace the
variance by
$$
 O(Q^2e^2L^2/u+Q^4+t^{-5})
$$
using (4) in place of the old neighborhood norm. The residual
averaged over the full support still has norm $O(t^{-4})$ by
clipping and fallback. For the mean in (6) of that proof use
$$
 \mathbb E_x[R_{\rm all}-R_x]
       \le O(Q^2\eta+Q^3+t^{-4}).
$$
Indeed on the closed neighborhood the covariance expansion has
leading part $Q^2$ times (5) divided by $d_x\ge1/2$, up to
the negligible self-atom and omitted low-degree rows.
The expansion error averages to $O(Q^3+K_{\max}/N)$ since
$\int T(x,j)w(x,j)\,d\mu(j)\le 2+O(t^{-38})$ by the upper
test on each ordinary neighborhood. The full average and the
missing low-degree terms are covered exactly as in that proof.

Expand both logarithms about $Q$ as in the
[tilted tracking argument](degree-variance.md#finishing-the-clock).
For its upper increment $X$ these estimates give
$$
 \mathbb E_x X\le O(Q^2\eta+Q^3+t^{-4}),\qquad
 \mathbb E_x X^2\ll Q^2e^2L^2/u+Q^4+t^{-5}.
$$
Here $e^2 L^2/u\ll\eta$ and the centered upward increment
is still $O(Q)$. Use
$$
 pU^2/B^2\le L^{-40},\quad
 pU^{3/2}/\sqrt B\le L^{-20},\quad
 U\le p^{-3/4}L^{-10}.
$$
The middle inequality follows from
$(pU^{3/2}/\sqrt B)^2=(pU^2/B^2)(pUB)$ and $pHB\le1$.
The last follows by multiplying the two bounds
$U\le1/(pB)$ and $U\le Bp^{-1/2}L^{-20}$.

Consequently up to clock $v\in[L^9/2,U]$ the sum of the conditional
mean bounds and the sum of conditional variance bounds are at most
$$
 \begin{aligned}
 &O\big(p(L^2\sqrt{U/B}+L^{9/4} U^{1/4})+p^2 U+t^{-3}\big)
     =o(1/(U L^2)),\\
 &O\big(p(L^5/B^2+L^5/v)+p^3U+t^{-4}\big)
     =o(1/(v^2L^6)).
 \end{aligned}
$$
For the smaller terms use $pU^{5/4}\le p^{1/16}$ and
$pU\le p^{1/4}$. The tilt $400vL^3$ on trim clocks $[v,2v]$,
the dyadic union, likelihood cancellation, order and trim exits
are as in the earlier degree proof. The rate increment still
spends $O(1/L)$ over the interval. Terminal sampling excludes
the clean final state with $y\ge\sigma/3$ as before.

For the earlier small-order continuation with
$I=L^{3/2}/\sqrt{BH}$, the changed payment is
$$
 U q H I\le L^{-37/2}\sqrt{pHB}\le L^{-37/2}.
$$
The principal and auxiliary policies before the last interval
use the previous predictor, so the original information error
is unchanged there. This proves the same local estimate with
new leading reserve $\tfrac12\log(H/U)$. In particular when
$H=H_j\asymp(j+1)L$ the reserve equals
$$
 L\max\{0,(7v_j-3)/4,(2v_j-1)/4\}+O(\ell)
       =\tfrac74 L(v_j-3/7)_++O(\ell).
$$
The two nonconstant pieces result from substituting $A$ and
$\sqrt H/L^2$ for $B$.

## Constant price and handoff

For $L^{100}\le H\le t^{3/7}/L^8$ we have $U=H$, since
$$
 pH^2/B^2=\max\{H^7/t^3,\ H^2L^4/t\}\le L^{-40}
$$
eventually. Use the [constant-price initialization](../lemmas/constant-profile.md#a-constant-price-for-the-larger-initial-rows)
with constant ceiling two, $q=(H-C_*+1)/t$ and starting order
factor one. No preliminary signed process is needed. In this
range $L^2/A=o(1)$, so the constant weight alarm remains valid.
The bounds just proved apply unchanged, using the same
$Q(u)=q(1+L^{-2}/u)$. Their only budget input is $Q\alpha\le u$,
which holds since $Q\alpha\le u-C_*+1+o(1)$. The uniform
triangle, degree and edge-link tests at the end use the
unchanged weighted static tests. Returning to the unweighted
graph with order factor at least $1/3$ therefore gives the
constant terminal contradiction of that proof. Below $L^{100}$
use its original small rows.

In the [uniform induction](../lemmas/constant-profile.md#uniform-induction-through-the-join)
replace the main profile by $C(v)=\tfrac74 J_{3/7}(v)$ and use
$a_L=3/7-12\ell/L$. If $H_j>t^{3/7}/L^8$ then $v_j>a_L$
eventually, so the full additional slope $C_2\ell$ is available.
The main profile is convex, increasing, with bounded derivative,
and $C(v)+(1-v)C'(v)=\tfrac74(v-3/7)_+$. The same row differences
and mixed-term absorption as in that proof give (1). This uses
only that $.45>3/7$ by a fixed amount in absorbing the mixed term.

Both the neighborhood variance and survival bias now meet the
power $3/7$. At the upper end of (1) the information error of
the earlier interval is still the dominant term.

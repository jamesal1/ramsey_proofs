# Cubic triangle error and the $5/11$ endpoint

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four priorities · [Previous prediction draft](../lemmas/predicted-triangles.md) · [Shared clock](../lemmas/shared-clock.md) · [One switch](../lemmas/one-rate-switch.md)

**Mathematical draft, outside Lean.** Put $L=\log t$, $\ell=\log L$,
$m=k-2$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$, $v_j=\log(j+1)/L$
and $c(v)=(v+(1-v)\log(1-v))/2$. Subject to the shared-clock and
rate-switch arguments, for some absolute $a>0$ and all sufficiently
large $t$, uniformly for $0\le m\le a\sqrt{t/L^3}$,
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)
    +O\left(v_m\ell+\frac{L^{15}m^{13}}{t^6}\right).}       \tag{1}
$$
The polynomial comparison now holds at $m\sim t^{5/11}$,
at every fixed power below $6/13$, and through
$m=O(t^{6/13}L^{-14/13})$. The sharper multiplier
$t^{c(v_m)}L^{O(1)}$ holds through
$m=O(t^{6/13}\ell^{1/13}L^{-15/13})$.
At $m\sim t^{6/13}$ the additive log error in (1) is $O(L^{15})$.

## Proof flow and audit

Apply the same tests at every clean running graph, before or after
the optional change of rate. The previous prediction argument uses
two residuals to bound the mean triangle excess. Its posterior atom
cutoff, marginal domination, and transcript budget apply also with
a clipping threshold $1+e$ in place of two. For a mixed product,
report just the partner label and a success bit to the endpoint
with the residual. This controls the positive part of the mixed
product before averaging. For two predictions apply the weighted
test to the nonnegative deficits below the clipping threshold.
The constant term of that test cancels a quadratic term. For
the remaining variance retain the triangle deficit with its sign
and use the negative-part transfer already available at rank three.
This order avoids any need for a two-sided information estimate.

We check below the weight scale, terminal reserve and row difference
where the new exponents enter. The argument takes the alarm bound,
clique-count transfers and fractional-pair calculation of the
earlier drafts as inputs.

## Static estimate

Use uniform measure on the vertices. In the notation of the
[static prediction argument](../lemmas/predicted-triangles.md#a-static-triangle-estimate)
put $T=A_{\rm open}/q$, $d_x=\int T(x,i)\,di\le1$,
$p=X_2=\int d_x\,dx$, $\delta_x=1-d_x$, $\delta=1-p$,
$w(x,y)=\langle T_x,T_y\rangle$ and $V=\int T(w-1)^2$.
At clock $u\ge L^9$ let $e=1000L/\bar s$ from (7) of the shared
clock. We claim
$$
 \begin{aligned}
 X_3-1 &\le C(e^3+L\sqrt{e/u}),\\
 V &\le C(e^3+L\sqrt{e/u})+Ce(1-X_3)_+ .                   \tag{2}
 \end{aligned}
$$
The two-sided codegree estimate of the previous draft gives
$|w-1|\le Ce$ except on pair mass $O(t^{-5})$ and
$\delta_x\le Ce$ except on vertex mass $O(t^{-5})$.
Thus $\delta\ll e$ and
$$
 \int\delta_x^2\,dx\ll e\delta+t^{-5}.                       \tag{3}
$$
We keep the dependence on $\delta$ in this last estimate.

### Reporting a partner label

Use a budget $H'=u/100$ for the likelihood cost of a finite
channel as in the prediction argument. Write $\alpha$ for the joint law of $(x,z)$
under a uniform vertex and its label. Put
$$
 A_z(i)=\mathbb E[T_x(i)\mid z],\qquad
 B_z=\min(A_z,1+e),\qquad R_{xz}=T_x-B_z .
$$
Here and below inner products integrate over the column $i$.
All but $e^{-H'}$ of label mass has posterior atom at most
$e^{2H'}/N\le e^{-.6u}$. On each such posterior the weighted test
has at most $t^{-40}$ exceptional column mass. Thus
$\mathbb E\|A_z-B_z\|_2^2\ll t^{-38}$, since $T\le t$.
This estimate holds for every channel of cost at most $H'$.
We can reduce the energy penalty. Indeed
$\mathbb E\|A_z\|_2^2\le (1+e)p+O(t^{-38})$ by the same exception
estimate, whereas the constant channel has energy $\int d_i^2\ge p^2$.
The available gain is at most $C_0'e$ by $\delta\ll e$. Choose a
channel within $e/H'$ of the supremum of energy minus
$16(C_0'+1)e$ times cost divided by $H'$ over costs at most $H'$.
Comparison with the constant channel gives cost at most $H'/8$.
Every refinement of additional cost $b$ within budget has squared
posterior gain $O(e(1+b)/H')$ by the energy difference identity.

Use the subprobability law
$$
 d\pi=T(x,y)\,d\alpha(x,z)\,d\alpha(y,z').
$$
Both marginals are dominated by $\alpha$. For **any** event $E$
in the four variables, refine $(x,z)$ by reporting success and
$z'$ with the conditional subprobabilities obtained from
$\mathbf1_E\,d\pi$ divided by $d\alpha(x,z)$ and summed over $y$.
Report failure on the remainder. The success subprobability of
each partner label is at most $t$ times its original probability.
A fair bit and the original partner label as reference therefore
give added cost at most $\log(2t)$. On success the conditional
law is exactly the restriction of $\pi$ to $E$, normalized.
By Cauchy-Schwarz and the refinement gain,
$$
 \left|\int_E\langle R_{xz},B_{z'}\rangle\,d\pi\right|
 \ll \sqrt{eL/u}+t^{-19}.
$$
Indeed condition on the full report and $z$, subtract $A_z$
from the refined posterior, and charge $A_z-B_z$ by its squared
error on the original marginal. Taking $E$ where the integrand
is positive bounds its integrated positive part. Interchanging
the two vertices gives the same bound.

For the residual pair we use
$$
 \int \langle R_{xz},R_{yz'}\rangle_+\,d\pi
       \ll L\sqrt{e/u}+e\delta+t^{-2}.                     \tag{4}
$$
Here the positive part is taken after the column integral.
First center each residual by subtracting its row mean. Keep pairs
with positive centered inner product and $w\le4$. The excluded
positive contribution is $O(t^{-2})$ by $T\le t$, $|R|\le t+2$
and the upper test on neighborhoods. Indeed if $|N(x)|\ge Nt^{-2}$
then $w\le1+e$ except on $t^{-40}$ of the partners. Otherwise
$w\le t^2|N(x)|/N\le1$. Each centered residual differs from the
raw row by at most four, so the retained inner product is at most 40.
Apply the [one-observation argument](../lemmas/square-root-information.md#the-pairing-argument)
with factors one plus each centered residual divided by eight,
$n=\lceil\sqrt{u/e}\rceil$ and retained mass $h$. The factors
are at least $1/2$ and their product normalizer is at least one.
Initial conditional information is at most $L+\log(1/h)$.
Adding the observations to the success report costs $O((1+n)L)$,
within budget since $e\gg L^{3/2}/\sqrt u$ and $u\ge L^9$
give $nL/u\ll (L/u)^{1/4}=o(1)$.
For $h>0$ the telescoping estimate bounds the
integrated positive part on the retained pairs by
$$
 O\left(\frac{hL+h\log(1/h)}n+
          \frac{e(1+n)L}{H'}+t^{-38}\right).
$$
The clipping cost is charged on the original marginal after
multiplying back by $h$. For $h=0$ the retained integral vanishes.
Finally the mean of $R_{xz}$ is
$-\delta_x+\mathbb E[\delta_x\mid z]+\int(A_z-B_z)$.
Its mean square is $O(e\delta+t^{-5})$ by (3) and Jensen.
Marginal domination pays for restoring the product of row means
even inside a positive part. This proves (4).

### The predictable product

Let $D_z=1+e-B_z\ge0$ and $s_z=1-\int B_z\ge0$. The exact identity
$$
 \langle B_z,B_{z'}\rangle
 =1-e^2-(1+e)(s_z+s_{z'})+\langle D_z,D_{z'}\rangle          \tag{5}
$$
keeps a negative quadratic term. Write
$f_i(x)=\mathbb E[D_z(i)\mid x]$. Its integral over $x$ is
$a_i=e+\delta_i+\kappa_i$, where here $\delta_i=1-d_i$ for
column $i$, and $\kappa_i=\mathbb E_z(A_z(i)-B_z(i))$ has
$\int\kappa_i^2\,di=O(t^{-38})$. Indeed
$\mathbb E_z A_z(i)=d_i$ by symmetry. Since $a_i\ge e$ and $f_i\le2$,
the law proportional to $f_i$ has atom at most $2/(Ne)$ and
qualifies for the weighted test. Count the exceptional centers
using $f_i\le2$ and $T\le t$. Independent private labels then give
$$
 \begin{aligned}
 \int\langle D_z,D_{z'}\rangle\,d\pi
 &=\iiint T(x,y)f_i(x)f_i(y)\,dx\,dy\,di\\
 &\le (1+e)\int a_i^2\,di+O(t^{-39})\\
 &\le e^2+e^3+O(e\delta+t^{-5}).
 \end{aligned}
$$
The last line uses (3). Combining the two mixed products,
(4) and (5) yields
$$
 X_3\le p(1-e^2)+e^2+O(e^3+e\delta+L\sqrt{e/u})
      \le 1+O(e^3+L\sqrt{e/u}).
$$
For the second inequality absorb $O(e\delta)$ into $1-p$
when $e$ is small enough. When $e$ is bounded below by that
absolute threshold the same term is $O(e^3)$.

For the positive part alone we may drop both negative terms in
(5) after subtracting one. The same estimates give
$\int T(w-1)_+\ll e^2+L\sqrt{e/u}$. On ordinary pairs use
$(w-1)^2\le Ce|w-1|$ and on exceptional pairs use $T,w\le t$.
Since
$$
 \int T|w-1|=2\int T(w-1)_++p-X_3,
$$
this proves the variance assertion of (2).

## Drift and stopping checks

Keep the experiment and scales of the
[prediction draft](../lemmas/predicted-triangles.md#applying-the-sharper-estimates-to-selection)
with the following replacements, where $A=t/H^2$ now denotes
the clock parameter,
$$
 E_0=L^3/A^3+L^{3/2}/\sqrt{AH},\quad
 T_*=\min(t^{.48},A^3/E_0),\qquad X=H/T_* .
$$
Use the first depth with $b_d^*\ge8\log_2 A$, so
$W_d\le A^{-2}$ since $T_*\le A^6/L^3$.
The estimate (7) of the shared clock gives
$$
 e^3+L\sqrt{e/u}\ll L^3/A^3+L^{9/2}/u^{3/2}
       +L^{3/2}/\sqrt{Au}+L^{7/4}/u^{3/4}
       \ll E_0(H/u)^{3/4}=:E_u ,
$$
using $u\ge L^9$ and $A^2L=o(H)$. Thus the edge interpolation in (16) works
verbatim with $E_u$. For rank-three variance write
$V_0=\min(V,CE_u)$ with $C$ large enough in (2). Then
$$
 w_3 y^3(V-V_0)\ll e\,w_3D_3^-\ll 1+P_i
$$
by (12) of the [shared clock](../lemmas/shared-clock.md#absolute-counts-and-transfer).
This is paid in the first term of the signed rank drift in (16).
Use $V_0\le V$ in (15) and $V_0\le CE_u$ in the remaining
interpolation
$w_3 y^3 V_0=w_3(y^4V_0)^{2/3}(yV_0)^{1/3}$.
Higher ranks still use the original (15) on $V$ itself.

With $F=(d+30)L$ and $M(u)=\min(T_*,u/F)$ the weights satisfy
$W_i=2^{-b_i^*}M(u)$, $qT_*\le t^{-.02}$ and
$W_i E_0^{1/3}/(A W_{i+1}^{2/3})\le2^{-b_i^*/6}$.
At the rate switch $(3F/u)M(u)\le3$. In the
[signed drift](../lemmas/one-rate-switch.md#drift-and-stopping)
the edge cost divided by the clock release is bounded by
$O(K_1^{-1})(u/H)^{1-1/4-1/12}(M(H)/M(u))^{2/3}
\le O(K_1^{-1})$ since $M(H)/M(u)\le H/u$.
The variance fraction is at most
$2^{O(i+1)}2^{-b_{i+1}^*/6}(u/H)^{3/4}$ up to a fixed factor
when rank four is present. Otherwise $w_3=W_d$ suffices.
The new negative-part payment costs $O(1/A)$ of the release.
All depth bounds still use $d=O(\log\log A)$.

At the top keep $f=\tfrac12\log H+300\ell$ and
$\tau_0=H^{-1/2}L^{-4}$ as in the prediction draft.
Since $M(H)\le H/F$, $dM(H)\tau_0^3=o(1)$ at the floor and
$M(H)f/H=O(1)$ initially. For $D\le H-f$ the terminal log size
$\log(q_0N)$ is at least $u-\tfrac12\log H-4\ell$.
The budget reserve exceeds $\tfrac12\log H+4\ell+24\log(u+2L)+1$
at $u\in[L^9,L^9+1]$, as required by
split_finish.
The short-rank codegree cap and the unaltered weighted test supply
its other graph hypotheses. The alarm experiment and switched runs
still use the original smaller floor. This gives the same local price
$$
 H-D\le\tfrac12\log H+O(\ell+X+F^{2/3}X^{1/3}).             \tag{6}
$$

## Summing the new error

Put $U_i=L^{15}i^{13}/t^6$ and use the heights
$$
 H_i=b_i+Lc(v_i)+C_1 v_i\ell+
      C_2(U_i+\ell^{5/6}U_i^{1/6}).
$$
Use the [small-row proof](../lemmas/small-row-profile.md)
through $\lfloor t^{.441}\rfloor$. Thereafter $H=H_i\asymp iL$
and $A\ge C_0L$ for $i\le a\sqrt{t/L^3}$ by choosing $a$ small.
Here $U_i/i\le a^{12}L^{-3}$, so all added increments are $o(1)$.
We have
$$
 X=\max\{Ht^{-.48}, H^{13}L^3/t^6+H^{15/2}L^{3/2}/t^{7/2}\}
       \ll t^{-.01}+L(U_i+\sqrt{U_i}).
$$
Indeed $Ht^{-.48}\le t^{-.01}$ through $H=t^{.47}$ and the
first summand in the second argument dominates it thereafter.
For the other summand use $L^{1/2}H/\sqrt t\le1$ so it is at
most $H^{13/2}L/t^3\ll\sqrt{U_i}$.
Since $F\ll L\ell$, splitting at $U_i=\ell$ gives
$$
 X+F^{2/3}X^{1/3}\ll 1+L(U_i+\ell^{5/6}U_i^{1/6}).
$$
For example, below $\ell$ both $\ell^{2/3}U_i^{1/3}$
and $\ell^{2/3}U_i^{1/6}$ are bounded by
$\ell^{5/6}U_i^{1/6}$. Above $\ell$ they are at most $U_i$.
Use $i\Delta U_i\ge13U_i$ and
$i\Delta U_i^{1/6}\ge(13/6)U_i^{1/6}$ in the
[row difference](../lemmas/small-row-profile.md#the-local-price).
Taking $C_1,C_2$ sufficiently large strictly pays (6).
The heights satisfy the initial clique-link caps because the added
terms are increasing, so every preceding divisor is at most its
ideal value. Finally $\ell^{5/6}U_i^{1/6}\le\ell+U_i$ and $v_i$
is bounded below on the large rows. This gives (1).

At $m\sim t^{6/13}$ the information contribution to $X$ is
$t^{-1/26+o(1)}$ by the sharper expression above. Its own power
threshold is $7/15$. The cubic term alone reaches the $6/13$
threshold and prevents polynomial accuracy there in this estimate.
A [two-block graph](../lemmas/cubic-state.md) realizes this order
of edge cost under the static tests alone.

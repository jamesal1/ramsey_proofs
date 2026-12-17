# Paying for the signed prediction and testing the codegree variance

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four targets · [Selection estimates](cubic-selection.md) · [Deficit overlap](../lemmas/deficit-overlap.md) · [Weighted clock](../lemmas/weighted-clock.md)

**Mathematical draft, outside Lean.** This uses the weighted shared
clock, the signed rank estimates, and the posterior information
bound as inputs. Put $L=\log t$, $\ell=\log L$, $m=k-2$,
$b_0=L$, $b_{j+1}=b_j+L-\log b_j$, $v_j=\log(j+1)/L$,
$c(v)=(v+(1-v)\log(1-v))/2$. For sufficiently small absolute
$a>0$, uniformly for $0\le m\le a\sqrt{t/L^3}$, we obtain
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)+O(v_m\ell+U_m),}
 \qquad
 U_m=\min\left\{
   \frac{L^8m^{15/2}}{t^{7/2}}+\frac{L^{21}m^{17}}{t^8},
   \ \frac{L^7m^{13/2}}{t^3}
 \right\}.                                               \tag{1}
$$

* At $m\sim t^{7/15}$ the allowance in the logarithm falls from
  $O(L^{18})$ to $O(L^8)$. This is still above polynomial accuracy.
  A polynomial factor now holds through $m=O(t^{7/15}/L^{14/15})$
  and the multiplier $t^{c(v_m)}L^{O(1)}$ through
  $m=O(t^{7/15}\ell^{2/15}/L^{16/15})$.
* For $m\sim t^\alpha$, $7/15<\alpha<1/2$, the new powers in
  the log allowance are $(15\alpha-7)/2$ through $9/19$,
  $17\alpha-8$ from $9/19$ through $10/21$, and
  $(13\alpha-6)/2$ beyond $10/21$. At each transition use the
  smaller of the actual expressions with their log factors.
* At $m\asymp\sqrt{t/L^3}$ in the range of (1) the price is
  $O(t^{1/4}/L^{11/4})$. This uses only the second branch of
  (1) and gives a power improvement over $O(m/L^3)$.

## Proof flow

The later [fourth-power transfer](../lemmas/fourth-power-transfer.md)
can also be used in the second policy. The calculations below keep
the original two-thirds interpolation to isolate the effect of the
selection rule.

There are two independent choices of policy for the large rows.
Each uses the same rule at every depth, before and after switching.
For the first, use the posterior predictor if the triangle count
is high **or** the signed mean residual is sufficiently negative.
In the latter case the signed rank-three contribution pays all
higher ranks. The remaining states have small absolute residual,
allowing an extra factor $e$ in the variance calculation by testing
the signs of centered profile products. Here $e$ is the current
density test error. A codegree adjustment pays for the part of
the variance measured in product measure.

For the second, the posterior adjustment also applies whenever
the edge codegree variance is large. Such states have a large
rank-four charge. Its presence bounds the order factor tightly
enough to pay for the whole posterior adjustment. The remaining
states have small variance by construction. This argument bypasses
the static overlap estimate and signed-mean test.

## Common inputs

Use the [full-range weighted experiment](../lemmas/weighted-clock.md#extending-to-the-full-shared-clock)
with $t^{.44}\le H$, $A=t/H^2\ge C_0 L$, and $C_0$ sufficiently
large. Use $d$ for the depth, $i<d$ for the current running level,
$y=N/n_r\le4Y_i$, $Y_i=16^i$, $F=(d+30)L$. The clock is $u\ge L^9$.
Write $w_j=W_{i+j-2}(u)$, $D_j=y^j(X_j-1)$ and
$S=1+\sum_{j\ge3}w_jD_j^+$ as in the [shared clock](../lemmas/shared-clock.md).
Use $T$ for open adjacency divided by $q$, $w=T^2$ for normalized
codegree, $\langle f\rangle=\iint T(x,z)f(x,z)$ and $d_x=\int T_x$.
All integrals use the current vertex mass law. Put
$$
 V=\langle(w-1)^2\rangle,\quad J=\iint(w-1)^2,\quad
 \delta=1-X_2,\quad
 \eta=L\sqrt{e/u},\quad \eta_*=L^{3/2}/\sqrt{AH}.
$$
Then $|w-1|\le C e$ off pair mass $O(t^{-5})$ and $w\le2$
off pair mass $O(t^{-40})$. We may take $e$ less than any
sufficiently small fixed constant by taking $C_0$ large.
The constants in the two-sided degree bounds can be taken
absolute, by (8) of the shared clock and the mixed-set test.

Use the posterior predictor $P_x$, including the fallback at
mean below $1-Ce$, of [the selection proof](cubic-selection.md#weighted-conventions-and-inherited-tests).
Put $U_x=P_x-\int P_x$, $r_x=T_x-d_x-U_x$,
$K(x,z)=\int r_xr_z$ and $G(x,z)=\int U_xU_z$. The needed inputs are
$$
 \langle K_+\rangle\le C_1\eta,\qquad
 \langle |w-d_xd_z-K-G|\rangle\ll\eta+\delta,\qquad
 \iint G^2\ll J+\delta+t^{-4}.                              \tag{2}
$$
These follow from [the centered report](cubic-selection.md#comparing-the-two-codegree-variances)
and the product-measure contraction there. In particular the
first estimate precedes restoring any row means. The second uses
the absolute mixed bound by reporting the partner label and one
success bit. For the last use Jensen on the two independently
resampled rows, then the clipping and fallback bounds.

On a posterior step use the signed version of (3) and (4) of
[the survivor calculation](cubic-selection.md#compensating-on-the-survivors)
with $K$ in place of $K_+$, as in the
[signed pair correction](cubic-selection.md#using-the-signed-pair-correction).
Those expansions use only boundedness of the centered predictor
and the constant conditional expectation of each survival factor.
The upper cutoff, rounding, virtual exceptions and atom errors
are covered by the weighted clock. In particular the edge cost
is at most $Cq^2 y^2(\eta+q)$, and when $\langle K\rangle\le0$
the $\eta$ term may be deleted. In the signed higher-rank cost
divided by $q^2$ the only terms still requiring payment beyond
$\exp(O(d^2))S$ are
$$
 \sum_{j\ge3}\binom j2 e^{jq}w_j y^j
                       \langle Z_j K\rangle,\qquad
 Z_3=w,\quad Z_j=w^{j-2}X_{j-2}(W_{xz})\ (j\ge4).          \tag{3}
$$
Here $W_{xz}$ is the common neighborhood. For $w\le2$ the absolute
count bound (10) of the shared clock gives
$y^j Z_j\le2^{O(j^2)}y^j+y^2 t^{-10}$. For $w>2$ the contribution
is negligible by $y^jZ_j=t^{o(1)}$, $|K|\ll1+w$, $T,w\le t$
and exceptional pair mass $O(t^{-40})$.

Use $b_j^*=B_0(5/4)^j$ as usual and $W_j=2^{-b_j^*}M(u)$
at common scale $M$ specified below. Then the part of (3)
with $j\ge4$ is bounded above by
$$
 \epsilon(B_0) w_3 y^3\eta+o(1),\qquad
 \epsilon(B_0)\to0 .                                       \tag{4}
$$
Indeed use $K_+$ and sum
$2^{O(j^2)} (4Y_i)^{j-3}w_j/w_3$. The first ratio is
$2^{-b_{i+1}^*/4}$ and the successive ratios decay even faster,
uniformly dominating the exponential in $j^2+ij$. The absolute
upper bound including $j=3$ is $O(w_3 y^3\eta)+o(1)$ for the
positive costs.

## First policy, using the signed mean

Take a posterior step whenever $X_3-1>\eta$. In this case
$w_3 y^3\eta\le S$ and the edge bill is paid using
$y^2\eta\le(D_3^+)^{2/3}\eta^{1/3}$.

In the remaining states still take a posterior step if
$\langle K\rangle<-\eta$. To see why this works put
$h=-\langle K\rangle$. Then
$\langle |K|\rangle\le h+2C_1\eta$ and
$$
 \langle wK\rangle\le -h+Ce(h+2C_1\eta)+O(t^{-2})
                      \le -h/2 .
$$
Here the exceptional product contributes $O(t^{-2})$ by
$T,w\le t$ and $|K|\ll1+w$. Choose $C_0$ sufficiently large
after fixing the absolute prediction constant. Thus the rank-three
term pays (4) for large $B_0$. The edge cost is $O(q^3 y^2)$.

### Remaining states

Now $X_3-1\le\eta$ and $\langle |K|\rangle\le(1+2C_1)\eta$.
We claim the stronger comparison
$$
 V\ll J+\delta+e^5+\eta.                                    \tag{5}
$$
The point is to retain signs in testing the centered Gram matrix.
For each fixed pair of columns $k,l$ put $f(x)=U_x(k)U_x(l)$.
The two-sided fractional density tests give
$$
 \iint T(x,z) f(x)f(z)
 \le \left(\int f\right)^2+
      O\left(e\left(\int |f|\right)^2+t^{-4}\right).       \tag{6}
$$
Indeed split $f$ into positive and negative parts, both bounded
by four. For masses at least $8t^{-6}$ use the upper test on
each part and lower test on their cross density. For the latter
scale down the larger to equalize masses, divide both by four,
and subtract the two upper internal estimates from the lower on
their sum. These are [fractional restrictions](../lemmas/deficit-overlap.md#static-estimate-at-every-clean-state)
on disjoint supports. If a mass is smaller, the diagonal and
cross terms involving it cost $O(t^{-5})$ using $T\le t$.

Integrate (6) in the two columns. The main term gives $\iint G^2$.
For the absolute part put $D_x=1+e-P_x\ge0$ and $a_x=\int D_x\ll e$.
Then $|U_x|\le a_x+D_x$ and
$$
 \int |U_x(k)U_z(k)|\,dk\le G(x,z)+4a_xa_z .
$$
Thus $\iint_{k,l}(\int_x |f|)^2\ll\iint G^2+e^4$ by Fubini.
Together with (2) this yields
$\langle G^2\rangle\ll J+\delta+e^5+t^{-4}$.
On ordinary pairs multiply
$w-1=G+K+(d_xd_z-1)+(w-d_xd_z-K-G)$ by $w-1$.
Use $(w-1)G\le((w-1)^2+G^2)/2$, and $|w-1|\le Ce$ for
the other terms, with (2) and the present absolute bound on $K$.
Exceptional pairs contribute $O(t^{-2})$ to $V$. This proves (5).

Use the [codegree adjustment](cubic-selection.md#the-low-triangle-adjustment)
in these remaining states. Its edge gain is at least $c q^2 y^2 J$
against the standard cost
$O(q^2[(D_3^+)^{2/3}\eta^{1/3}+qy^2])$.
Its signed rank cost divided by $q^2$ is at most
$\exp(O(d^2))S+C w_3 y^3(V+J)$ by (15) of that proof.
Set $V_0=\min(V,C'(e^5+\eta))$ with $C'$ large.
By (5) and (12) of the shared clock,
$$
 w_3 y^3 (V-V_0+J)\ll w_3 y^3 J+2^{O(i+1)}S.
$$
After multiplying by the debt coefficient $g_i$, the first term
is paid by the edge gain since $g_i w_3 Y_i$ is as small as
desired. We retain $V_0\le V$ for the rank-four transfer.

## Second policy, testing the variance directly

Use
$$
 \Gamma_*=\sqrt A\,\eta_*=L^{3/2}/\sqrt H,\qquad
 \Gamma(u)=\Gamma_*(H/u)^{3/4}.
$$
As before take a posterior step if $X_3-1>\eta$.
Otherwise, if the rank list reaches four and $V>\Gamma(u)$,
also use the posterior step. The shared-clock transfer (15) gives
$$
 y^2\le 2^{O(i+1)}
     \sqrt{\frac{S}{W_{i+2}(u)\Gamma(u)}} .                 \tag{7}
$$
Thus the edge bill is at most $Cq^2 y^2(\eta+q)$, with (7)
available for the first part. The additional rank cost is at
most $Cq^2 w_3 y^3\eta$ by (3)–(4), up to the usual
$q^2\exp(O(d^2))S$ term. After multiplication by $g_i$ it fits
the same bill by $g_i w_3 Y_i\ll1$.

On the remaining steps use ordinary flags. The edge interpolation
is available since $X_3-1\le\eta$. We have $V\le\Gamma(u)$
when rank four is present. Otherwise $w_3=W_d$ is small and
the trivial $V=O(1)$ suffices.

This policy uses neither (5) nor the codegree adjustment.
The large-variance step spends the rank-four bound once on
the edge cost, replacing the variance interpolation on that step.

## Scales and stopping

Choose the first policy with $E_*=(L/A)^5+\eta_*$, or the second
with $E_*=\Gamma_*$. Put
$$
 E_u=E_*(H/u)^{3/4},\quad T_*=\min(t^{.48},A^3/E_*),
 \quad M(u)=\min(T_*,u/F),\qquad
 g_i(u)=K_1 T_*^{-1/3}W_{i+1}(H)^{-2/3}(u/H)^{1/12}.
$$
In the first policy $e^5+\eta\ll E_u$. Indeed
$e\ll L/A+L^{3/2}/\sqrt u$, and
$L^{15/2}/u^{5/2}\le L^{7/4}/u^{3/4}$ for $u\ge L^9$.
The latter is $O(\eta_*(H/u)^{3/4})$ by $A^2 L=o(H)$,
which also yields $\eta\ll\eta_*(H/u)^{3/4}$ in both policies.

For the first policy $T_*\le A^8/L^5$. For the second we need
to take care when $A$ is as small as order $L$ because
$A^3/\Gamma_*$ may exceed every fixed power of $A$.
Stop at the first depth with
$$
 b_d^*\ge \log_2(T_* A^2)+\ell^3+1 .
$$
Thus $W_d\le A^{-2}2^{-\ell^3}$ and $d=O(\ell)$, large enough
that the last-level estimate still has slack even with
$\delta_d=2^{-60(d+10)^2}$ and $Y_d=16^d$.

### Keeping constants uniform at the larger depth

In the second policy $T_*$ can exceed every fixed power of $A$.
When $A$ is of order $L$, $\exp(O(d^2))/A=o(1)$ is no longer
available. We give the needed accounting. All errors with any
fixed power saving in $t$ can still absorb $\exp(O(d^2))$.
This includes the floor, rare exits, atom and exceptional-set
errors, and the terms with extra $q t^{.48}$. The weighted history
estimates use $d=O(\ell)$, as do the switch and the terminal
sampling. The ratios for (9)–(13) of the shared clock, the
tolerances $\delta_i$, $\eta_i$ in that proof and $Y_i$ are
unchanged. In particular $W_dY_d^2=o(\delta_d)$ and
$t^{-.06}=o(\delta_d)$. We check the signed rank costs with no
power saving other than $1/A$.

First (14) of the shared clock actually has a bound $O(S)$
uniform in $i$. Here are the details. At a running state integrate
the sum of weighted absolute deviations on its vertex links with
measure $y\,d\mu$. By (13) the integrated sum of the signed
deviations is at most $P_i+T_i W_{i+1} D_2^-$, with
$T_i=2^{10(i+2)}$ as in that proof. Add twice the integrated
negative sum, bounded there by $2B_-\le O(\eta_i S)$, and
use (12) to get $O(S)$. For the next integration, at an ordinary
first link with factor at most $Y_{i+1}$ use the same calculation
for an **input** at level $h=i+1$, starting from (9) and (11).
Writing $P_h^*=P_h+W_h D_2^+$ as usual gives a bound
$$
 P_h^*+3T_h\delta_h(1+P_h^*)+
     O\big(\eta_{h+1}(Y_h+1+P_h^*)\big)+t^{-20}
 \le O(P_h^*+\eta_h)+t^{-20}.
$$
Indeed the integrated negative sum obeys the same inequality
for $B_-$ with $G=W_h$ used in (11), and
$T_h\delta_h+\eta_{h+1}(1+Y_h)\ll\eta_h$. This also permits
the factor three in the unswitched conversion. Integrating
$P_h^*$ now costs $O(S)$ by the first integration. The additive
constant costs only $O(Y_i\eta_{i+1})$, uniformly bounded.
The small-link and exceptional omissions of (14) still have a
power saving. This proves the uniform version. Consequently
$w_4y^4 V\ll S$ by (15) there, since $X_2\le1$ and
$w_4 y^4(1-X_3)_+\le(w_4/w_3)y w_3D_3^-\ll S$.

For the **second policy** it now suffices to replace
$\exp(O(d^2))S$ in the drift by $O((1+d)^5 S)$.

* On posterior steps (3)–(4) cover the pair terms separately.
  The product expansion errors have an extra $q t^{.48}$
  or smaller factor. Across all ranks the baseline error
  $O(j^2)|D_j|$ after dividing by $q^2$ sums with weights to
  $O((1+d)^2 S)$ by (12).
* In ordinary steps the degree-deficit corrections with normalized
  completion at most $2^{O(j^2)}y^{j-1}+t^{-10}$ sum to $O(S)$.
  Indeed
  $\sum_{j\ge3} j^2 2^{O(j^2)} w_j y^j\ll w_3 y^3$
  by the ratios as in (4), and
  $w_3 y^3\delta\ll Y_i\delta_{i+1} S$ by (12).
  The mean term $X_3-X_2$ in the rank expansion is controlled
  the same way using $w_3D_3^+\le S$.
* For $j\ge4$ the difference $Z_j-w^{j-2}$ times $w-1$
  costs $O(S)$ per rank before the binomial factor by the
  uniform (14) on $w\le2$. Exceptional pairs stay negligible.
  The middle variance terms cost
  $O(\sum_{j\ge4}j^2 2^j w_j y^j V)\ll w_4 y^4 V\ll S$,
  again by the ratios. The rank-three variance term is treated
  separately below.

This bounds the costs that had previously been summed crudely.
Their fraction of release is $O((1+d)^5/A)=o(1)$.
For the **first policy**, $T_*\le A^8$ and
$\ell^3\le O((\log A)^3)$, so $d=O(\log\log A)$ and
the earlier $\exp(O(d^2))/A=o(1)$ estimate already suffices.

### Depth checks outside the drift

The depth bound used in the preceding transfer check is sufficient
for the rest of the experiment. Here are explicit checks for
$d=O(\ell)$ in the second policy.

* In the weighted-clock history bound use mass ceiling
  $K_{\max}=\exp(d+10)$ and moment order $b=1000(d+10)L$.
  Then $bq=o(1)$ and the log cost $O(b^2/A)$ is at most
  $(d+10)^2 L$ for sufficiently large absolute $C_0$. The alarm
  exponent $40(d+10)^2L$ covers this and the normalization loss
  $O(d L)$ when comparing a current order above the floor with
  the unrooted reference. Upper clipping still costs $O(t^{-100})$.
* In the list proof, the short-rank parameter $10(d+4)$ costs
  $O((d+4)(1+\sqrt L))=o(L^{4/5})$ doublings. The long ranks
  start at a large fixed multiple of $L$, so removing up to
  $d+4$ roots preserves the constant slack in the weighted test.
  Factors $K_{\max}$ for exceptional cardinalities or tuple atoms
  consume only $O(\ell)$ in logarithms. The log inverse target
  probability $20(d+1)L$ is negligible beside the entropy budget
  in every active list, since $u\ge L^9$. The omitted-page cost
  $O(tq e^{-10s'L})$ is below the target for both list parameters
  $s'$. The order test is applied to $y/Y_i$, so its log cost
  $O(L^2/A)$ has no factor $Y_i$.
* The loss at the switch is $h=3F/u_s$ for switch time $u_s$,
  giving $d^2 h=O(\ell^3/L^8)=o(1)$ and
  $s h=O(\ell\sqrt{L/u_s})=o(1)$ for every rank active after it.
  The terminal clock satisfies $u-rL\ge L^9-O(\ell L)$.
  The additional sampling reserve $2\log K_{\max}=O(\ell)$
  fits the top reserve, while the switched reserve pays for
  the $r\le d$ roots and has at least $30L$ left.
* Absolute counts from (6) of the shared clock use
  $\exp(O(dL^{4/5}))=t^{o(1)}$. In the floor and exit bounds
  $Y_d$, $\delta_d^{-1}$, $\exp(O(d^2))$, and the atom ceiling
  are all $t^{o(1)}$. In particular $W_i\tau^2\le t^{-.06}$
  at the switched floor, and $qT_*\le t^{-.02}$. Their use
  therefore does not require any of these factors to be
  $A^{o(1)}$.

### Paying the edge and variance bills

Keep the previous signed coefficient and stopping calculation.
In particular $g_i W_i\le K_1 2^{-b_i^*/6}$,
$qT_*\le t^{-.02}$, and the switched factor times $M(u)$
is at most three. The clock releases at least $q g_i S/(24u)$.
The edge interpolation costs a fraction
$$
 \ll K_1^{-1}(u/H)^{1-1/4-1/12}(M(H)/M(u))^{2/3}
 \le O(K_1^{-1}),
$$
since $T_*\eta_*\le A^3$ and $M(H)/M(u)\le H/u$.
For the remaining rank-three variance use
$V_0=\min(V,C'(e^5+\eta))$ on the first policy's low branch,
or $V_0=V\le\Gamma(u)$ on the ordinary branch of the second
when rank four is present. In either case interpolate
$(y^4 V_0)^{2/3}(yV_0)^{1/3}$ using (15) of the shared clock
and $V_0\ll E_u$. This costs a fraction at most
$2^{O(i+1)}2^{-b_{i+1}^*/6}(u/H)^{3/4}$ up to a fixed constant.
At the last rank the trivial variance bound with $W_d$ suffices.

It remains to verify the new payment in (7). The ratio of
$q^2 y^2\eta$ to release is at most
$$
 \begin{aligned}
 &\frac{2^{O(i+1)}}{K_1}
 \frac{\eta_*}{A\sqrt{\Gamma_*}}\,
 T_*^{1/3}\frac{W_{i+1}(H)^{2/3}}{W_{i+2}(u)^{1/2}}
       (u/H)^{1-3/8-1/12}\\
 &\qquad\le
 \frac{2^{O(i+1)}2^{-b_{i+1}^*/24}}{K_1}
 \frac{\eta_*\sqrt{T_*}}{A\sqrt{\Gamma_*}}\,(u/H)^{1/24}.
 \end{aligned}
$$
Use $M(H)\le T_*$ and $M(H)/M(u)\le H/u$.
The parameter factor is at most one because
$T_*\le A^3/\Gamma_*$ and $\Gamma_*=\sqrt A\,\eta_*$.
Choose $K_1$ and then $B_0$ sufficiently large.

The weighted clock and the previous stopping proof now give,
with $D$ the input divisor at order $\lceil te^H/D\rceil$,
$$
 H-D\le\tfrac12\log H+O\big(\ell+X+F^{2/3}X^{1/3}\big),
 \qquad X=H/T_* .                                         \tag{8}
$$
Here $M(H)\le H/F$ gives bounded entry cost and the top reserve
includes the $O(\ell)$ extra for sampling the weighted support.
The original floor remains in effect for the alarm experiment.

## Rows

Use (8) with the better choice of policy in each row.
Take $U_j$ as in (1) and heights
$$
 H_j=b_j+Lc(v_j)+C_2 v_j\ell+
 C_3\left(U_j+\ell^{2/3} U_j^{1/3}\right).
$$
Start with the [small-row proof](../lemmas/small-row-profile.md)
through $\lfloor t^{.441}\rfloor$. Then $H=H_j\asymp jL$
and $A\ge C_0 L$ through $a\sqrt{t/L^3}$ with small fixed $a$.
Indeed $U_j/j\le L^7j^{11/2}/t^3=o(1)$ uniformly.
For $j\ge1$ we have
$$
 (1+1/j)^{13/2}\le U_{j+1}/U_j\le(1+1/j)^{17}.
$$
Every summand and therefore their sum and minimum obey the
comparison. Thus the added increments are $o(1)$ and
$j\Delta U_j\ge(13/2)U_j$, $j\Delta U_j^{1/3}\ge(13/6)U_j^{1/3}$.

The respective uncapped contributions to $X$ are
$$
 \frac{H^{15/2}L^{3/2}}{t^{7/2}}+\frac{H^{17}L^5}{t^8}
 \qquad\text{and}\qquad
 \frac{H^{13/2}L^{3/2}}{t^3}.
$$
Their minimum is $O(L U_j)$. The cap term $Ht^{-.48}$
is at most $t^{-.01}$ through $H=t^{.47}$, and dominated by
both expressions thereafter since $6.5\cdot.47>3.5-.48$
and $5.5\cdot.47>3-.48$. Thus
$X+F^{2/3}X^{1/3}\ll1+L(U_j+\ell^{2/3}U_j^{1/3})$.
The [row difference](../lemmas/small-row-profile.md#the-local-price)
strictly pays (8) for large constants, and the increasing
correction preserves the initial clique caps in each row.
Absorb $\ell^{2/3}U_m^{1/3}=O(v_m\ell+U_m)$ on the large rows.
This proves (1) subject to the listed drafts.

## Combining the second policy with stronger interpolation

The [three-quarters variance estimate](../lemmas/fourth-power-transfer.md#combining-with-a-variance-test)
permits $\Gamma_*=A\eta_*$ instead of $\sqrt A\,\eta_*$ and
$T_*=\min(t^{.48},A^3/\eta_*)$. The resulting error term
$L^8m^{15/2}/t^{7/2}$ works throughout the range of (1).

## Remaining threshold

At $m\sim t^{7/15}$ only the information contribution in the
first policy still costs too much. In particular, a replacement
for (2) reducing the first two errors $\eta$ by a power of
$t$ at this scale, with a clock loss at most $(H/u)^{3/4}$
and the same product-measure contraction, would yield polynomial
accuracy there. The fifth-power variance term alone reaches
every fixed exponent below $8/17$. No such stronger information
estimate is assumed in (1).

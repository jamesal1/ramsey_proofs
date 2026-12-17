# Overlap of the predicted deficits

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four targets · [Cubic estimate](../targets/triangle-endpoint.md) · [Adjusted selection](../targets/cubic-selection.md) · [Weighted clock](weighted-clock.md)

**Mathematical draft, outside Lean.** Write $L=\log t$,
$\ell=\log L$, $m=k-2$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$,
$v_j=\log(j+1)/L$, $c(v)=(v+(1-v)\log(1-v))/2$. Subject to
the shared-clock, information and weighted selection drafts,
for some absolute $a>0$ and $0\le m\le a\sqrt{t/L^3}$ we obtain
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)+
 O\left(v_m\ell+L^{18}m^{15}/t^7\right).}                    \tag{1}
$$
This gives a polynomial factor at $m\sim t^{6/13}$ and every
fixed power below $7/15$. More precisely a polynomial factor holds
through $m=O(t^{7/15}L^{-17/15})$, and the multiplier
$t^{c(v_m)}L^{O(1)}$ through $m=O(t^{7/15}\ell^{1/15}L^{-6/5})$.

**Proof flow.** Use the adjusted selection at every depth whenever
the triangle excess exceeds the information error. On the other
steps keep the ordinary deletion rule. The obstacle to raising all
rank weights was the ordinary variance bill. We test a column of
the predicted deficit against a second column by first resampling
the vertex through its label. The lower density test bounds this
overlap, giving a fourth-power variance estimate after accounting
for the signed triangle deficit. The mean triangle excess can
still be cubic, as in the [two-block example](cubic-state.md).

## Static estimate at every clean state

Use the [weighted tests](weighted-clock.md#static-tests) and the
[notation of the cubic argument](../targets/triangle-endpoint.md#static-estimate).
All integrals are under the current mass law $\mu$ unless specified.
Let $T$ be open adjacency divided by $q$, $w=T^2$ the operator
square, $d_x=\int T(x,y)\,d\mu(y)\le1$,
$p=X_2$, $\delta=1-p$, $e=1000L/\bar s$,
$\eta=L\sqrt{e/u}$, and $\langle g\rangle=\iint T(x,y)g(x,y)$.
We claim
$$
 V=\langle(w-1)^2\rangle
 \ll e^4+\eta+e(1-X_3)_+ .                                \tag{2}
$$

For any fixed $0\le h\le2$ of mass $a\ge e$, we have
$$
 \int h(x)T(x,j)\,d\mu(x)\ge (1-O(e))a
 \quad\text{except on column mass }O(t^{-5}).              \tag{3}
$$
Indeed internal lower and upper tests $1-O(e),1+O(e)$ apply
to any fractional restriction of mass at least $2t^{-6}$,
by independent thinning with its retention probabilities.
For each such restriction, the realized mass and normalized
edge count relative to the ambient order concentrate to absolute
error $t^{-20}$ by the vertex and overlapping-pair variances,
since $N=\exp(u+O((d_{\rm depth}+3)L))$ and $u\ge L^9$.
Take a set of low columns of mass $t^{-5}+O(\max_x\mu_x)$ and, off
that set, a constant times $h$ of equal mass. The constant is
at most $1/2$ since $e\gg t^{-.12}$. Subtract both upper bounds
from the lower bound on their union and use nonnegativity on
the omitted part of $h$. The discarded relative mass $O(t^{-5}/e)$
is negligible. This proves (3).

### Squaring the overlap

Use the posterior channel of the cubic argument, before the
fallback in the adjustment. Let $K$ resample a vertex from its
label. This is a self-adjoint Markov operator on $L^2(\mu)$.
For clipped posterior $B_z$ define
$$
 P_x(i)=\mathbb E[B_z(i)\mid x],\qquad f_i(x)=1+e-P_x(i),
 \qquad b(x,y)=\int f_i(x)f_i(y)\,d\mu(i).
$$
Thus $0\le f_i\le2$, $a_i=\int f_i=e+1-d_i+\kappa_i\ge e$,
where $\kappa_i=\int((KT)(x,i)-P_x(i))\,d\mu(x)\ge0$ has
$\int\kappa_i^2\ll t^{-38}$ by clipping. In particular
$\int a_i^2\ll e^2$. Self-adjointness and (3) applied to
$h=Kf_i$ imply, for each fixed $i$ outside $O(t^{-5})$ mass
of $j$,
$$
 0\le b'_{ij}:=\int f_i f_j
 \le (1+e)a_i-\int(K f_i)(x)T(x,j)\,d\mu(x)+2\kappa_j
 \ll e a_i+\kappa_j .
$$
Consequently $\iint (b'_{ij})^2\ll e^4$ using $b'_{ij}\le4$
on exceptions. Apply the weighted upper test to $f_i f_j$
normalized by $b'_{ij}$ if $b'_{ij}\ge t^{-5}$, counting
exceptional centers by $T\le t$ and $f_i f_j\le4$. Below that
threshold use $t(b'_{ij})^2\le t^{-9}$. Fubini gives
$$
 \langle b^2\rangle
 =\iint\langle (f_i f_j)(x)(f_i f_j)(y)\rangle\,d\mu(i)d\mu(j)
 \le 2\iint (b'_{ij})^2+O(t^{-9})\ll e^4 .                 \tag{4}
$$

### Using the sign of the triangle deficit

Write $G(x,y)=\int P_x P_y$ over the column, $R=w-G$ and
$s_x=1-\int P_x\ge0$. The cubic argument gives
$$
 G=1-e^2-(1+e)(s_x+s_y)+b,\quad
 \langle G\rangle\le p+O(e^3+e\delta+t^{-5}),\qquad
 \langle R_+\rangle\ll \eta+e\delta+t^{-2}.
$$
The last estimate uses the two mixed terms and the uncentered
residual pair in (4) of that proof, followed by Jensen over the
private labels given the vertices. Also $\int s_x^2\ll e\delta+t^{-5}$
by contraction under $K$ on $1-d$ and the clipping estimate.
Since $\langle w\rangle=X_3$, for all sufficiently small $e$,
$$
 \delta\ll (1-X_3)_++e^3+\eta,\qquad
 \langle |R|\rangle=2\langle R_+\rangle+\langle G\rangle-X_3
 \ll (1-X_3)_++e^3+\eta .
$$
On ordinary pairs $|w-1|\ll e$, so
$(w-1)^2\le (G-1)^2/2+(w-1)^2/2+O(e)|R|$.
Exceptional pairs contribute $O(t^{-2})$ to the variance by
the two-sided test. By (4), $\langle(G-1)^2\rangle\ll e^4+e\delta+t^{-5}$.
This proves (2). If $e$ is bounded below by the fixed absorption
threshold, the ordinary codegree bound already proves (2).

## Selection at all levels

Keep the [weighted clock](weighted-clock.md) including both
the ordinary and adjusted moves, using its
[full-range version](weighted-clock.md#extending-to-the-full-shared-clock)
for $t^{.44}\le H$, $A=t/H^2\ge C_0L$.
At **each** level $i<d$, before or after the switch, use the
[posterior adjustment](../targets/cubic-selection.md#compensating-on-the-survivors)
if $X_3-1>\eta$. Otherwise use ordinary flags. In particular
this route does not need an additional codegree correction.
Use $A=t/H^2$, $F=(d+30)L$ and
$$
 E_0=L^4/A^4+L^{3/2}/\sqrt{AH},\qquad
 T_*=\min(t^{.48},A^3/E_0),\qquad M(u)=\min(T_*,u/F).
$$
With $b_i^*=B_0(5/4)^i$ stop at the first $b_d^*\ge9\log_2 A$.
Set $W_i(u)=2^{-b_i^*} M(u)$. Then $W_d\le A^{-2}$ since
$T_*\le A^7/L^4$. By (7) of the shared clock,
$$
 e^4+\eta\ll L^4/A^4+L^6/u^2+
 L^{3/2}/\sqrt{Au}+L^{7/4}/u^{3/4}
 \ll E_0(H/u)^{3/4}=:E_u,
$$
using $u\ge L^9$ and $A^2 L=o(H)$.

Write $w_j=W_{i+j-2}$ for rank weights,
$D_j=y^j(X_j-1)$, $P_i=\sum_{j\ge3}w_jD_j^+$ and $S=1+P_i$.
The transfers (9)–(15) of the shared clock only use weight ratios,
the cap, the final level and $M(u)\le u/F$ at the switch, as in
[the cubic proof](../targets/triangle-endpoint.md#drift-and-stopping-checks).
For the ordinary rank-three variance put $V_0=\min(V,C E_u)$.
By (2), $w_3 y^3(V-V_0)\ll e w_3D_3^-\ll S$ by (12).
When rank four is present (15) then gives
$$
 w_3y^3 V_0\ll 2^{O(i+1)} W_{i+1} W_{i+2}^{-2/3} E_u^{1/3} S
$$
by the same two-thirds interpolation. At the last step $w_3=W_d$
suffices directly. All higher ranks keep the original bound on $V$
itself. On the adjusted branch (5) of the selection proof applies
at level $i$ with $P_i$ in place of $P_0$. In detail, the factor
$y^j$ in the completion bound is now at most
$y^3(4Y_i)^{j-3}$ for $j\ge3$. This replaces the constant by
$\exp(O(d^2))$ since $Y_i=16^i$. The positive pair cost is
therefore at most $q^2\exp(O(d^2)) w_3 y^3\eta+o(q^2)$,
absorbed by $q^2\exp(O(d^2))S$ by the branch condition.
The error terms there remain negligible since $qW_i\le t^{-.02}$
and $\exp(O(d^2))=t^{o(1)}$.

On either branch the edge bill divided by $q^2$ is at most
$$
 O\left((D_3^+)^{2/3} E_u^{1/3}+q(4Y_i)^2\right)
$$
by (6) of the selection proof. Thus at **all** levels use
$g_i=K_1 T_*^{-1/3}W_{i+1}(H)^{-2/3}(u/H)^{1/12}$.
The bound $g_i W_i\le K_1 2^{-b_i^*/6}$ gives the same trim
and exit payments. Relative to the signed clock release
$qg_i S/(24u)$ the first edge term costs at most
$$
 \frac{C}{K_1}(u/H)^{1-1/4-1/12}(M(H)/M(u))^{2/3}
 \le C/K_1,
$$
using $T_* E_0\le A^3$. The extra edge term costs $o(1)$ by
$qT_*\le t^{-.02}$. Signed rank costs carry the common multiplier
$g_i(u-q)$, so their fractions are at most
$O(\exp(O(d^2))/A)$ and, for the interpolated variance,
$2^{O(i+1)}2^{-b_{i+1}^*/6}(u/H)^{3/4}$ times an absolute constant.
Choose $K_1$ then $B_0$ large enough. The top floor, reserve and
[stopping proof](../targets/cubic-selection.md#scale-and-stopping-argument)
now give
$$
 H-D\le\tfrac12\log H+O(\ell+X+F^{2/3}X^{1/3}),\qquad X=H/T_* .
$$

## Rows

Use $U_j=L^{18}j^{15}/t^7$ and heights
$$
 H_j=b_j+Lc(v_j)+C_1 v_j\ell+
       C_2(U_j+\ell^{5/6}U_j^{1/6}).
$$
Use the small-row estimate through $\lfloor t^{.441}\rfloor$.
Thereafter through $a\sqrt{t/L^3}$ we have
$U_j/j\le a^{14}/L^3$, so the added increments are $o(1)$.
We have $H=H_j\asymp jL$ and $A\ge C_0 L$ for $a$ sufficiently
small. All constants in the local price are fixed first.
With $B=H^{15/2}L^{3/2}/t^{7/2}$,
$$
 X=\max(Ht^{-.48},LB^2+B)
 \ll t^{-.01}+L U_j+\sqrt{U_j}.
$$
Indeed $Ht^{-.48}\le t^{-.01}$ through $H=t^{.47}$ and
$LB^2=H^{15}L^4/t^7$ dominates it above that point since
$14\cdot .47>7-.48$. Consequently $X+F^{2/3}X^{1/3}\ll 1+
L(U_j+\ell^{5/6}U_j^{1/6})$ by splitting at $U_j=\ell$.
Since $j\Delta U_j\ge15U_j$ and
$j\Delta U_j^{1/6}\ge(15/6)U_j^{1/6}$, the
[row difference](small-row-profile.md#the-local-price) strictly pays
the local estimate for sufficiently large $C_1,C_2$.
The corrections are increasing, preserving the initial link caps.
Absorb $\ell^{5/6}U_m^{1/6}$ into $O(v_m\ell+U_m)$ on the large
rows where $v_m$ stays bounded below. This proves (1) subject to
the cited drafts.

At $m\sim t^{7/15}$ the log allowance from $U_m$ is $O(L^{18})$.
Both the static fourth-power term and the information term reach
this power threshold. Improving only one leaves a loss at equality.

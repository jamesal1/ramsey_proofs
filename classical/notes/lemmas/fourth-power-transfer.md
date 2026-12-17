# Using the full order power in the variance transfer

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four targets · [Overlap estimate](deficit-overlap.md) · [Weighted clock](weighted-clock.md) · [History and transfer](shared-clock.md#absolute-counts-and-transfer)

**Mathematical draft outside Lean.** The strongest bound is
[(3) with the variance test](#combining-with-a-variance-test).
We start with a shorter proof. With the same inputs as the
overlap estimate, let $L=\log t$, $\ell=\log L$, $m=k-2$,
$b_0=L$, $b_{j+1}=b_j+L-\log b_j$, $v_j=\log(j+1)/L$,
$c(v)=(v+(1-v)\log(1-v))/2$. For some absolute $a>0$ and all
sufficiently large $t$, uniformly for $0\le m\le a\sqrt{t/L^3}$,
$$
 \log R(m+2,t)\le b_m+Lc(v_m)+O(v_m\ell+U_m),\qquad
 U_m=\frac{L^8m^{15/2}}{t^{7/2}}+\frac{L^{20}m^{17}}{t^8}.       \tag{1}
$$
In particular the multiplier on $e^{b_m}$ is polynomial through
$m=O(t^{7/15}/L^{14/15})$ and at most $t^{c(v_m)}L^{O(1)}$
through $m=O(t^{7/15}\ell^{2/15}/L^{16/15})$. At $m\sim t^{7/15}$
the log allowance is $O(L^8)$. At the upper boundary
$m\asymp\sqrt{t/L^3}$ of this range it is $O(m/L^4)$.

## Proof flow

Keep the two branches of [adjusted selection](deficit-overlap.md#selection-at-all-levels).
The edge cost has a factor $y^2$ against a triangle transfer with
$y^3$, calling for a two-thirds power. The rank-three variance
cost has $y^3$ against a four-clique transfer with $y^4$.
Here use a three-quarters power. The shared geometric sequence
of weights has enough slack for both exponents. In particular
there is no need to improve the information inequality for this
step.

## Local calculation

Use the same static estimate (2), posterior predictor on high
triangle states, and ordinary deletion otherwise. Set
$$
 I_0=L^{3/2}/\sqrt{AH},\quad E_0=L^4/A^4+I_0,\quad
 T_*=\min(t^{.48}, A^3/I_0,A^4/E_0).
$$
Here $A=t/H^2\ge C_0L$, $H\ge t^{.44}$. At clock $u$ the
two bounds needed are
$$
 \eta(u)\ll I_0(H/u)^{3/4},\qquad
 e^4+\eta(u)\ll E_0(H/u)^{3/4}
$$
as established in the overlap proof. Take the first depth with
$b_d^*\ge10\log_2 A$, where $b_i^*=B_0(5/4)^i$.
Then $d=O(\log\log A)$, $F=(d+30)L$ and
$W_i(u)=2^{-b_i^*}M(u)$ with $M(u)=\min(T_*,u/F)$.
The final weight is at most $A^{-2}$ since $T_*\le A^8/L^4$.
The cap, successive ratios, switch payment and depth estimates
required in the [weighted experiment](weighted-clock.md#extending-to-the-full-shared-clock)
and the deterministic transfers are unchanged.

At level $i$, write $w_j=W_{i+j-2}$ and $S=1+P_i$. On an ordinary
step take $V_0=\min(V,C E_0(H/u)^{3/4})$ with $C$ sufficiently
large. As before $w_3 y^3(V-V_0)\ll S$ by the rank-three
negative-part transfer. When rank four is present, (15) of
the shared clock gives $w_4 y^4 V_0\le 2^{O(i+1)} S$. Thus
$$
 w_3 y^3 V_0=w_3(y^4V_0)^{3/4}V_0^{1/4}
 \ll 2^{O(i+1)}W_{i+1}W_{i+2}^{-3/4}E_0^{1/4}(H/u)^{3/16} S .
$$
Use $g_i(u)=K_1 T_*^{-1/3}W_{i+1}(H)^{-2/3}(u/H)^{1/12}$.
The signed cost carries $q^2g_i(u-q)$ and a weight ratio at most
one. Dividing by the release $qg_i(u)S/(24u)$ costs at most
$$
 2^{O(i+1)} 2^{-b_{i+1}^*/16}
 (T_*E_0/A^4)^{1/4}(u/H)^{13/16}
$$
up to an absolute constant, since $qu\le(u/H)/A$ and
$1-(3/4)(5/4)=1/16$. This is uniformly small for large $B_0$.
Without rank four use $w_3=W_d$ directly. All other signed
costs are unchanged since $qT_*\le t^{-.02}$ and
$\exp(O(d^2))/A=o(1)$.

On either branch (6) of the [adjusted selection proof](../targets/cubic-selection.md#credit-and-ordinary-moves)
bounds the first edge bill by $O(q^2)(D_3^+)^{2/3}\eta(u)^{1/3}$.
It is essential here to use $I_0$ rather than $E_0$.
The ratio to the release is bounded by
$$
 \frac{C}{K_1}(T_*I_0/A^3)^{1/3}(u/H)^{2/3}
                    (M(H)/M(u))^{2/3}\le C/K_1 .
$$
The $q^3$ term remains negligible. Also
$g_iW_i\le K_1 2^{-b_i^*/6}$ as before. Choose $K_1$ and then
$B_0$ sufficiently large. The same trim, rate change, entry,
exit and terminal estimates therefore give, with input divisor
$D$ and $X=H/T_*$,
$$
 H-D\le \tfrac12\log H+O(\ell+X+F^{2/3}X^{1/3}).             \tag{2}
$$

## Row sum

Take heights $H_j=b_j+Lc(v_j)+C_1v_j\ell+
 C_2(U_j+\ell^{2/3}U_j^{1/3})$.
Through $\lfloor t^{.441}\rfloor$ use the [small-row estimate](small-row-profile.md).
Thereafter $U_j/j\ll t^{-1/4}+a^{16}/L^4$ on the stated range
by substitution at the largest row. All added increments are $o(1)$,
$H=H_j\asymp jL$ and $A\ge C_0L$ for $a$ sufficiently small.
We have
$$
 X=\max\{Ht^{-.48}, H^{15/2}L^{3/2}/t^{7/2},
                   H^{17}L^4/t^8+H^{15/2}L^{3/2}/(At^{7/2})\}
   \ll t^{-.01}+L U_j .
$$
Indeed $Ht^{-.48}\le t^{-.01}$ through $H=t^{.47}$ and
the second argument dominates it thereafter since
$.47\cdot 13/2>7/2-.48$. Thus the error in (2) is at most
$O(\ell+L(U_j+\ell^{2/3}U_j^{1/3}))$. Both summands in $U_j$
have power at least $15/2$, so $j\Delta U_j\ge(15/2)U_j$ and
$j\Delta U_j^{1/3}\ge(5/2)U_j^{1/3}$. The
[row difference](small-row-profile.md#the-local-price) strictly pays
(2) for large $C_1,C_2$. The corrections are increasing as required
for the initial link caps, and the mixed term is absorbed into
$O(v_m\ell+U_m)$ on these rows. This gives (1).

For $t\sim k^2(\log k)^\gamma$, $\gamma>3$ fixed, the second term
of $U_m$ dominates and the log allowance is
$O(L+k(\log k)^{20-8\gamma})$. Near the polynomial comparison,
the first term dominates instead. The two terms agree at
$m=t^{9/19}L^{-24/19}$.

## Combining with a variance test

There is a stronger version of (1) throughout the range. With the
[second selection policy](../targets/weighted-endpoint.md#second-policy-testing-the-variance-directly)
and its [uniform drift estimates](../targets/weighted-endpoint.md#keeping-constants-uniform-at-the-larger-depth),
the second term of $U_m$ can be dropped altogether. This gives
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)+
 O\left(v_m\ell+\frac{L^8m^{15/2}}{t^{7/2}}\right).}      \tag{3}
$$
This proof does not need the static deficit overlap or the signed
mean test. The key is to choose the cutoff for adjusting the
survivor law **after** optimizing the variance interpolation.
At a cutoff $\Gamma_*$ the three sufficient inequalities are
$$
 T_* I_0\le A^3,\qquad T_*\Gamma_*\le A^4,\qquad
 T_* I_0^2\le A^2\Gamma_* .
$$
The first pays for edges on the usual moves, the second pays
for variance on ordinary moves, and the third pays for edges
on a large-variance move. They balance at
$$
 \Gamma_*=A I_0,\qquad T_*=\min(t^{.48},A^3/I_0).
$$

More explicitly take $\Gamma(u)=\Gamma_*(H/u)^{3/4}$.
Keep $W_i,g_i,F$ as above with this new $T_*$, but stop at the
first $b_d^*\ge\log_2(T_* A^2)+\ell^3+1$. Use the posterior
adjustment when $X_3-1>\eta$ or when rank four is present and
$V>\Gamma(u)$. On all other steps use ordinary flags.
The cited uniform estimates are needed because $d=O(\ell)$
can now be larger than $O(\log\log A)$. They require the same
ratios, $T_*\le t^{.48}$, $W_d\le A^{-2}2^{-\ell^3}$ and
$(1+d)^5/A=o(1)$, all preserved. In particular, just bounding
all the higher rank terms by $\exp(O(d^2))S$ would be insufficient.

On ordinary moves with rank four use the three-quarters calculation
above for $V_0=V$, with $\Gamma_*$ in place of $E_0$. It costs
at most a constant times
$$
 2^{O(i+1)-b_{i+1}^*/16}
 (T_*\Gamma_*/A^4)^{1/4}(u/H)^{13/16}
$$
of release. Without rank four use $W_d$ directly. Edges on ordinary
and high-triangle steps use the first inequality exactly as above.
For the additional posterior moves the cost including signed pair
terms is $O(q^2 y^2\eta)$ apart from the previously paid errors,
since $g_i W_{i+1}Y_i\ll1$. The rank-four transfer gives
$y^2\ll 2^{O(i+1)}(S/(W_{i+2}(u)\Gamma(u)))^{1/2}$.
Thus the fraction of release is at most
$$
 \frac{2^{O(i+1)-b_{i+1}^*/24}}{K_1}
 \left(\frac{T_* I_0^2}{A^2\Gamma_*}\right)^{1/2}
 (u/H)^{1/24}
$$
up to an absolute constant, using $M(H)/M(u)\le H/u$.
These bounds close simultaneously by taking $K_1$ and then $B_0$
large. The stopping proof gives (2) with
$$
 X=\max(Ht^{-.48},H^{15/2}L^{3/2}/t^{7/2}).
$$
The same row argument with just $U_j=L^8j^{15/2}/t^{7/2}$ gives (3).
In particular for $t\sim k^2(\log k)^\gamma$ with $\gamma>3$ fixed,
the allowance above $b_m$ is $O(L+\sqrt k(\log k)^{8-7\gamma/2})$.
At $t\ge K k^2(\log k)^3$ with $K$ sufficiently large, the uniform
bound is $O(L+\sqrt k/L^{5/2})$ since $t\gg k^2L^3$ there.
See the [continuation](continued-fourth-power.md) for later rows.

For the polynomial comparison one can rewrite the main error exactly as
$$
 U_m=L\left(\frac{m^{15/7}L^2}{t}\right)^{7/2}.
$$
Hence $t\ge c_0 k^{15/7}(\log k)^2$ suffices for each fixed
$c_0>0$, since $L^2/t$ decreases eventually. At $t\sim k^{15/7}$
the remaining excess is $O(L^8)$. In this proof the information
estimate is the only term setting that power of $L$.

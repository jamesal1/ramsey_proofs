# A smaller polynomial exponent from the last interval

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Degree finish](degree-finish.md) · [Variance test and interpolation](fourth-power-transfer.md#combining-with-a-variance-test) · [Previous profile](small-row-profile.md)

**Mathematical draft outside Lean.** Write $m=k-2$, $L=\log t$,
$\ell=\log L$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$,
$v_j=\log(j+1)/L$. For $0\le v\le1/2$ put
$$
 \begin{aligned}
 J_a(v)&=\begin{cases}0&v\le a,\\
 v-a+(1-v)\log((1-v)/(1-a))&v>a,\end{cases}\\
 C(v)&=\tfrac34 J_{1/3}(v)+\tfrac7{12}J_{3/7}(v),\qquad
 E_m=L^8m^{15/2}/t^{7/2}.
 \end{aligned}
$$
For a sufficiently small absolute $a_0>0$ and all sufficiently
large $t$, uniformly for $0\le m\le a_0\sqrt{t/L^3}$,
$$
 \boxed{\log R(k,t)\le b_m+LC(v_m)+O(v_m\ell+E_m).}           \tag{1}
$$
In particular the multiplier on $e^{b_m}$ is polylogarithmic
through $m\le t^{1/3}\exp(O(\sqrt{L\ell}))$, since
$J_a(a+x)=x^2/(2(1-a))+O_a(x^3)$ for small positive $x$.
If $\log(m+1)=o(L/\ell)$, the upper bound is $(1+o(1))e^{b_m}$.
For every fixed exponent below $7/15$ the
multiplier is at most $t^{.0116}$ eventually, since
$C(7/15)<.0116$. For instance the latter follows by substituting
$4/5$ and $14/15$ in the logs and truncating
$\log(1-x)\le-\sum_{i=1}^5 x^i/i$. The log loss at the exact
$7/15$ endpoint remains $O(L^8)$.

**Proof flow.** Allow either the original downward rate change or
the [upward change](degree-finish.md) in the final interval.
Use the old signed potential until the start of that interval.
An early exit on small order can now be more expensive. Bound
its edge deficit by a separate continuation using the downward
change and only the posterior adjustment. On the surviving
branch the upward change excludes a clean state by the degree
finish. Neither continuation needs the other.

## Local scales

Use the notation $H,p,A,B,q,U,\sigma,f$ of the degree finish.
The depth, weights and selection rule are those of
[(3) of the interpolation proof](fourth-power-transfer.md#combining-with-a-variance-test)
with $B$ replacing $A$. Explicitly
$$
 I=L^{3/2}/\sqrt{BH},\quad
 T_*=\min(t^{.48},B^3/I),\quad F=(d+30)L,\quad X=H/T_* .
$$
Use the first $d$ with $b_d^*\ge\log_2(T_*B^2)+\ell^3+1$
for $b_i^*=B_0(5/4)^i$ with a large fixed $B_0$.
Thus $d\le 10\ell$ eventually. We claim
$$
 H-D\le \tfrac12\log(H/U)+
          O(\ell+X+F^{2/3}X^{1/3}).                         \tag{2}
$$
It suffices to consider $D\le H-f$.

Here are the range checks in extending the combined proof to
$H\ge L^{100}$ and changing $f$.

* $B\ge C_0L$, $Hq\le1/B$, $B^2L\le H/L^3$ and
  $p\le t^{-1/2}/\sqrt{C_0L}$. These are the uses of $A$ in
  the [list and restart checks](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm)
  and [depth estimates](../targets/weighted-endpoint.md#depth-checks-outside-the-drift).
  Use long ranks through $c_0 B$, so all initial clique caps
  needed satisfy $2sL\le H$. The active rank at $u$ is of order
  $\min(B,\sqrt{u/L})$. The bound $s|\log(p/q)|=o(1)$ follows
  from $s\ll\sqrt{H/L}$ and $f=O(L)$. The downward switch
  still pays for the roots, because
  $(1-3F/u)(u-f)\le u-F$.
* The posterior proof uses $T(x,z)\le t$, $u\ge L^9$ and
  $e\ll L/B+L^{3/2}/\sqrt u$. The lower bound
  $e\gg L/B\gg t^{-1/4}$ suffices in all exceptional estimates
  of the [second policy](../targets/weighted-endpoint.md#second-policy-testing-the-variance-directly).
  In particular $L\sqrt{e/u}\ll I(H/u)^{3/4}$.
  The drift fractions still use $qT_*\le t^{-.02}$ and
  $(1+d)^5/B=o(1)$. The signed comparisons only need
  $qu\le(u/H)/B$, and $T_*I\le B^3$ pays the cost at cutoff $BI$.
* Keep the original alarm floor $\tau=t^{-.27}$, including on
  switched runs. The short lists and terminal comparison still
  have $u\ge L^9$, $q\ge t^{-1}$ up to the downward switch
  and after it, and the vertex and tuple atom bounds still have
  exponential slack. No positive power lower bound on $H$ is
  required. The new option is taken only on level zero and
  does not change the proof of (9) on switched states. At entry
  the initial positive sum is $O(M(H)f/H)=O(1)$ with
  $M(u)=\min(T_*,u/F)$.

## A separate bound at a small-order exit

At any unswitched state of risk at most $\rho_1$ with
$u\ge U-q$ and $\tau\le y<\sigma$, write $\delta=1-X_2$
at the unswitched rate. We claim
$$
 y^2\delta \ll y^2(F/u+q H I+q^2H)+t^{-.54}.                \tag{3}
$$
This holds before cleaning. Change immediately to
$q_1=q(1-3F/u)$ without taking a link. At this instant the
deficit changes by the identity
$\delta=3F/u+(1-3F/u)\delta_1$.

Run at $q_1$ using standard high-degree trims and the posterior
adjustment at **every** clean selection. Stop on nonpositive
edge credit at a clean state, order factor below $\tau$ or above
four, or an alarm. This is an allowed continuation. A clean
terminal state without these exits is impossible by the switched
terminal estimate. The probability of an alarm is at most
$\rho_1\le t^{-10}$ and the order exit above four has probability
at most $t^{-10}$. The order factor on either exit is at most
eight. The edge credit on the lower exit is at most $2\tau^2$.

Use only the [edge credit calculation](../targets/cubic-selection.md#credit-and-ordinary-moves)
with the full-range linear correction $-2KN$ as in the
[weighted clock](weighted-clock.md#extending-to-the-full-shared-clock).
The adjusted edge bound, before interpolating with triangle
excess, holds without any condition on $X_3$. Hence trims
cannot cost credit and at clock $v$ expected loss at a selection
is at most
$$
 C q_1^2 y_v^2[I(H/v)^{3/4}+q_1]
$$
including the negligible atom errors. Here $y_v$ uses the
original order reference. Before any specified selection the
expectation of $y_v^2$ on paths still running is at most
$y^2(1+Cq_1^2)^{\#\text{ previous selections}}\ll y^2$.
Indeed a selection has nonincreasing conditional mean for the
order factor and second moment of its increment $O(q_1^2 y_v^2)$,
and intervening trims only reduce order. Summing by selection
index, $q_1\sum_v (H/v)^{3/4}\ll H$. The initial vertex
correction is negligible, proving (3).

Now $UqHI\le L^{3/2}/\sqrt{AB}$ since $U\le p^{-1/2}=\sqrt{AH}$.
Also $U q^2H\le qU/A$. Thus (3) and
$\sigma^2=U/(HL^{10})$ give $H y^2\delta\ll 1$.

## Stopping and summation

Keep the principal policy only through the first clock at most $U$.
At that clock trim if necessary, without further selections.
Stop on order below $\sigma$ at any time. The usual upper-order,
risk and nonpositive-credit exits are unchanged. On reaching
$[U-q,U]$ clean and above the new floor with risk at most $\rho_1$,
the [degree finish](degree-finish.md) gives a contradiction.

At a new floor exit of risk at most $\rho_1$ and order factor
at least $\tau$, the signed debt is nonnegative by the deterministic
negative-part estimate (12) of the shared clock, which applies
before cleaning. Thus the net credit is $O(1/H)$ by (3).
Below $\tau$ the negative sum is at most $dT_*\tau^3=o(1)$
and the edge credit is at most $2\tau^2$. At a simultaneous risk
exit use the usual rare-exit bound instead. Consequently the
[stopping calculation](one-rate-switch.md#drift-and-stopping)
gives $H(1-X_2)\ll 1+X+F^{2/3}X^{1/3}$ at entry. Since
$X_2\le D/(H-f)$, this proves (2).

For (1) take heights
$$
 H_j=b_j+LC(v_j)+C_1v_j\ell+
       C_2(E_j+\ell^{2/3}E_j^{1/3}).
$$
The added increments are $o(1)$ since $E_j/j\ll t^{-1/4}$
on the range, and $H_j\asymp(j+1)L$. As in the
[earlier row proof](fourth-power-transfer.md#row-sum),
$X\ll L E_j+t^{-.01}+L^{17/2}H_j^{-1/4}$ for $H_j\ge L^{100}$.
In fact the contribution for $B=\sqrt H/L^2$ is
$H I/B^3=L^{17/2}H^{-5/4}$, smaller than the displayed bound
and negligible even in the mixed term. The cap $Ht^{-.48}$
is at most $t^{-.01}$ for
$H\le t^{.47}$ and is covered by $LE_j$ thereafter.
Thus $C_2$ pays the two terms in $X$ by the same row differences.

For the reserve, $\log H_j=v_jL+O(\ell)$ gives
$$
 \tfrac12\log(H_j/U)=
 L\max\{0,(3v_j-1)/4,4v_j/3-1/2\}+O(\ell).
$$
The maximum is $C(v_j)+(1-v_j)C'(v_j)$ by differentiation,
including at both joins. Since $C$ is convex, increasing and has
bounded derivative, the [local difference](small-row-profile.md#the-local-price)
applies with $C'$ in place of the earlier slope. In detail,
$D_j=t\exp(H_j-H_{j+1})$ satisfies
$$
 H_j-D_j\ge L[C(v_j)+(1-v_j)C'(v_j)]-O(\ell)
 +C_1\ell/10+\Omega(C_2 L(E_j+\ell^{2/3}E_j^{1/3}))
$$
on these rows for fixed sufficiently large constants. The
increments of the correction are nonnegative, preserving the
initial link caps. For $H_j<L^{100}$ use the direct three and
small-row independence estimates in the
[graph induction](small-row-profile.md#graph-induction), increasing
$C_1$ to pay $5\log H_j+1010$ for $j\ge1$. The small-row
term $C_1 v_j\ell$ itself gives the needed divisor shift even
though $C(v_j)=0$. Finally the mixed term is absorbed into
$O(v_m\ell+E_m)$ since $v_m$ is bounded below on $m\ge t^{.1}$
and $E_m^{1/3}$ is polynomially small below that scale.
This proves (1) subject to the cited drafts.

# Pricing the two sides of the sparse child minimum separately

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft outside Lean.
[Frontier](../../README.md) · [Sparse induction](../targets/sparse-frontier.md)
· [Matched degree changes](../targets/degree-sparse.md)

Use the same starting value $A_0$ giving $R\le Q B^k e^{-.003k}$
for $t\ge S(k)=A_0 k^{3/2}\sqrt{\log k}$, where
$Q=\binom{t+k-2}{k-1}$ and $B=1-1/e$.
Retain $C=e/2+1/B$, $c=C-1/2$, $h=k/(t+Ck)$,
$s=1/(e-2)$, $e^\rho=e+\rho$, $1.4<\rho<1.5$.
For $100k<t<S(k)$ take any fixed order of the
[matched parameter](../targets/degree-sparse.md#curvature-and-the-higher-orders)
$u=.0029875(t/(A_0k^{3/2}))^a H(L,W)$ with the indicated
replacement of $.00298$ by $.0029875$. Here $L=\log k$,
$1.5a+e^{-a}=e$, $r=e^{-a}$, $W=\log t-rL$.
In particular one may use $H$ from (1) there. Write
$F(u)=u+1.375u^2$. Then
$$
 \boxed{\log(R/Q)\le k\log B+c k^2/t-kF(u)
       -k h^\rho-7k^3/t^2+(s+1/2)\log k+O(1).}              \tag{1}
$$
The coefficient of $-kh^\rho$ rises from $.05$ to $1$.
The linear boundary discount increases by a factor $1195/1192$.
Even accounting for the smaller quadratic term, if $u_o$ is the
old parameter then
$$
 F(u)-(u_o+2u_o^2)\ge (3/1192-.625\cdot .00298)u_o> .00065 u_o .
$$
Thus at $t\sim k^{7/5}$ the additional saving in log order is
$\Omega(k^{1-a/10}/(\log k)^{a/2})$. The constant depends on $A_0$.

## Proof

Use the [powered recursion](../targets/sparse-frontier.md#the-powered-recursion)
with the [matched payment](../targets/degree-sparse.md#matching-the-degree-payment).
The two functions of the child scale move in opposite directions.
Charge only one curvature loss on each side and localize the tangent
bound before completing squares. All notation below follows those proofs.

Put $D(h)=h^\rho+4h^2$ and cap the parameter at $.0029876$,
extending the capped value constantly above $S(k)$ when outside
the formula's range. Then $F(.0029876)<.003$. At a preceding
clique row just beyond $S(k-1)$ use the same smooth matched formula
in the small enlargement before capping, so that the cap remains
inactive there for large $k$. The starting estimate still holds.

At $z_0=t/k\in[15,100]$ the earlier compact comparison has margin,
after multiplication by $z_0$, at least
$$
 c-1.14-.011z_0-(C^2/2+4)/z_0-z_0^{-.4}
 +.010 z_0 ((z_0-1)/(z_0+1))^{100}.
$$
Indeed $z_0h^\rho\le z_0^{-.4}$ and the last term retains part of
the highest power in the [uniform profile](uniform-profile.md).
Omit it up to 90 and replace it by $.09$ thereafter, since
$(89/91)^{100}>.1$ by $\log(91/89)<2/89$.
On each interval the remaining expression is concave and positive
at the endpoints using $c>2.44$, $C<2.95$,
$15^{-.4}<.34$, $90^{-.4}<.17$, $100^{-.4}<.159$.
This suffices because $u=o(1)$ uniformly there.

For $h<.01$ let $b=1.5a-1$, $D_1=(H_L-rH_W)/H$.
The preceding-row discount payment can now be taken as
$$
 m=(b-D_1)u+1.375(2b+1-2D_1)u^2-O(u/k).
$$
Since $1.68<a<1.70$ and $D_1=o(1)$, $0\le m\le1.58u$ eventually.
For the pure correction the same argument gives
$$
 Ch-Ch/k-(1+\rho)h^\rho-12h^2\le R_0\le Ch .
$$
In particular $R_0>0$. The unchanged Taylor calculation for
$v_0$ in the [pure correction](../targets/sparse-frontier.md#uniform-cost-of-the-pure-correction)
now yields
$$
 (v_0/q-1)/s\ge -(1+\rho)h^\rho-15h^2-Ch/k.
$$
The first two losses total less than $.55h$ since $h^{.4}<.159$.
Consequently $v_0/q$ stays bounded below and
$s^{-1}\log(v_0/q)\ge -(1+\rho)h^\rho-16h^2-O(h/k)$
by $\log(1-y)\ge-y-y^2$ for $0\le y\le1/2$ and $s<1.4$.
Including $m$ adds at least $m-3u^2-O(hu)$ as before.

## Localizing the payment

In (3) of the sparse induction write $l=e(j+Ck)/(t+Ck)$ and
$R_1=rH(L,W-1)/H(L,W)$, so $R_1\to r$.
We may take
$$
 J=D(eh)-3h^2+R_1u-.10u^2-O(hu+1/k).
$$
For $l<1/2$ the original compact argument allows $.15$.
For $l\ge1/2$ the linear discount at child $j$ is at least
$$
 R_1u-1.2u((1-l)_+/e+Ch)
$$
by monotonicity, $j/t\ge l/e-Ch$ and the matched derivative
bound on $[.15,1/e]$. Drop the positive quadratic child term.
For $l\le1$, $D(eh/l)\ge D(eh)$, and the tangent cost
$l-1-\log l\ge(l-1)^2/2$ pays for the linear loss with remainder
at most $(1.2/e)^2 u^2/2<.10u^2$.
For $1\le l\le1.3$, the tangent to $D(eh/l)$ at one has slope
of magnitude
$$
 A=\rho(eh)^\rho+8e^2 h^2\le1.7h
$$
by $h^{.4}<.159$ and $e^{1.5}<4.49$. The tangent cost is at
least $(l-1)^2/(2\cdot1.3^2)$, so the loss is at most
$1.3^2 A^2/2<3h^2$. For $l\ge1.3$ the tangent cost exceeds
$.03>D(eh)$ since $D(eh)<.011$. The remaining prefactor costs
$O(1/k)$ on $l\ge1/2$. This proves the asserted $J$.

In the resulting cost $E_*$ of (4) in the sparse induction the
$h^\rho$ terms cancel. The coefficient of $h^2$ is bounded by
$4(e-1)-4e^2+16+3<-3$, and that of $u^2$ by
$$
 1.375(e-1-(2b+1))+3+.10+o(1)<-.08 .
$$
The matched linear term contributes at most $-u L^{-m_*}+O(u/k)$
for some fixed $m_*$ by (3) of the matched proof. Therefore
$E_*\le -3h^2-.08u^2-uL^{-m_*}+O(hu+1/k)$.
As there, $h\le L^{-m_*-1}$ gives $hu=o(uL^{-m_*})$,
and otherwise $u=o(h)$. Hence $E_*\le O(1/k)$ uniformly,
closing the induction and giving (1) by the same Stirling comparison.

## Crossing

Define $T$ by $TF(u(k,T))/k=c$. It exists uniquely between
$100k$ and $S(k)$ for large $k$ by monotonicity.
The [crossing calculation](../targets/degree-sparse.md#a-smaller-threshold-at-the-same-starting-constant)
gives $T/T_{\rm old}\to(1192/1195)^{1/(a+1)}$, with
$T_{\rm old}$ defined at the same matched order. Indeed both
parameters tend to zero there, and the logarithmic derivative in
$t$ of $tF(u)$ tends to $1+a$ uniformly near either crossing.
The same power correction yields $R\le QB^k$ whenever
$$
 t\ge T[1-d_*(k/T)^{\rho-1}],\qquad
 0<d_*<1/((a+1)c)
$$
eventually. The change is at a fixed starting constant and leaves
the powers in the threshold and the growing-divisor range unchanged.

# Matching the sparse children to every fixed logarithmic order

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Sparse frontier](sparse-frontier.md) · [Earlier logarithmic slope](transition-direct.md) · [Degree finish](../lemmas/degree-finish.md)

**Mathematical draft, outside Lean.** At $t\sim k^{7/5}$ the new
bound saves an additional
$$
 \Omega\left(
 \frac{k^{1-a/10}\log\log k}{(\log k)^{1+a/2}}\right)
$$
in log order over the preceding sparse frontier, with $a\approx
1.68906$. It keeps the same starting constant, the same $.00298$
boundary discount and the same compact input. It also increases
the coefficient of the relative $\log\log k/\log k$ correction at
the exact sparse crossing. The leading powers and the coefficient
on $k^2/t$ are unchanged.

**Proof flow.** First test the [degree finish](../lemmas/degree-finish.md)
against the powered recursion. Its upper tests need $A=t/H^2$
at least logarithmic. Even with $H$ only of order $k$, at
$t\sim k^{7/5}$ this gives $A$ of order $k^{-3/5}$.
The degree concentration estimate therefore cannot be imported
directly. Instead keep the precise change in the preceding
degree cap and match it to the smaller second set near $t/e$.
Solve for the starting point of this comparison implicitly.
Use the positive curvature of the smaller-target payment to fund
the next correction. The same procedure gives every fixed
order in $1/\log k$.

## Statement

Retain the [notation and bound (1)](sparse-frontier.md) including
$B,Q,C,c,h,s,\rho$, $\sigma=3/2$, $a>1$ solving
$\sigma a+e^{-a}=e$, $r=e^{-a}$, $b=\sigma a-1$, $\nu=a/2$,
$S(k)=A_0 k^\sigma\sqrt{\log k}$ and $F(u)=u+2u^2$.
Set $L=\log k$, $d=\sigma-r$, $W=\log t-rL$ and let $V>0$
be the unique solution of
$$
 dV+\tfrac12\log V+\log A_0=W .
$$
For $100k<t<S(k)$ one has $V\asymp L$ and $V<L$. Put
$$
 z=\frac{L-V}{V},\qquad
 \kappa=\frac{r\nu(\nu+1)}{2d^2}.
$$
Define the new discount parameter by
$$
 u_1=.00298\left(\frac{t}{A_0k^\sigma}\right)^a V^{-\nu}
 \left(1+\frac{\kappa z}{V}-\frac{M_1 z}{V^2}\right),        \tag{1}
$$
where $M_1>0$ is a sufficiently large fixed constant. Then
$$
 \boxed{\log(R/Q)\le k\log B+c k^2/t-kF(u_1)
 -.05kh^\rho-7k^3/t^2+(s+\tfrac12)\log k+O(1).}             \tag{2}
$$
The term involving $M_1$ can alternatively be omitted from the
formula with an additional $O(ku_1 z/V^2)$ allowance in (2).
Each fixed higher-order formula below keeps the same bound with
its corresponding parameter in place of $u_1$.

To compare, let $u_{\rm old}$ be the discount parameter from
[the preceding bound](sparse-frontier.md). Write
$g(v)=d+(\tfrac12\log v+\log A_0)/v$. Since $W=Vg(V)$,
$$
 \frac{u_1}{u_{\rm old}}=
 \left(\frac{g(V)}{g(L)}\right)^\nu
 \left(1+\frac{\kappa z}{V}-\frac{M_1 z}{V^2}\right)>1
$$
eventually throughout the open interval, by monotonicity of $g$.
For $t=k^{\beta+o(1)}$, $1<\beta<\sigma$, put
$p=(\beta-r)/d$. Then $V/L\to p<1$, giving
$$
 \frac{u_1}{u_{\rm old}}=
 1+\left(\frac{\nu}{2d}(p^{-1}-1)+o(1)\right)
             \frac{\log L}{L}.
$$
This proves the log saving claimed above since
$u_{\rm old}\asymp k^{-a/10} L^{-\nu}$ at $t\sim k^{7/5}$.

## Matching the degree payment

Write $u=.00298(t/(A_0 k^\sigma))^a H(L,W)$.
For (1) take $H=V^{-\nu}(1+\kappa z/V-M_1z/V^2)$.
In this section $H_L,H_W$ are partial derivatives in these
two arguments. Define
$$
 \mathcal T H=-H_L+r\big(H_W+H(L,W-1)-H(L,W)\big).
$$
The first derivative in $W$ comes from changing the clique row
at fixed $t$. The unit shift in $W$ comes from $t\mapsto t/e$.
It suffices for the induction that, uniformly in the specified
range for some fixed $m$,
$$
 \mathcal T H/H\ge L^{-m},\qquad
 \frac{H_W}{H}=O(1/L),\quad
 \frac{H_L}{H}=O(1/L),\quad
 H(L,\log S(k)-rL)=L^{-\nu},                              \tag{3}
$$
with the first two derivatives of $\log H$ bounded on the small
enlargement used for a one-row step and a fixed-factor change in
$t$. All the formulas here satisfy those bounds by differentiation.

Indeed put $D_1=(H_L-rH_W)/H$. In the
[degree payment of the powered proof](sparse-frontier.md#the-powered-recursion)
replace its $m$ by
$$
 m_0=(b-D_1)u+2(2b+1-2D_1)u^2-O(u/k).
$$
Taylor expansion in $L$ at fixed $t$ gives
$(k-1)F(u(k-1,t))-kF(u(k,t))\ge m_0$, since the second
derivatives of $ku$ and $ku^2$ in $L$ are $O(ku)$ there.
We have $0\le m_0\le1.58u$ eventually. The derivative of
$\log u$ in $\log t$ is $a+O(1/L)$, so $u$ increases to
$.00298$ at the boundary. As in the preceding proof cap at
$.002981$ above it. This cap stays inactive at the previous row
in the interior for large $k$. The compact estimates are unchanged
because $u=o(1)$ on bounded ratios.

For a second set with $y=j/t\in[.15,1]$, its linear discount
divided by $u$ is $y^a H(L,W+\log y)/H(L,W)$. Its derivative
in $y$ converges uniformly to $ay^{a-1}$. Thus the same
bound of $1.2$ for its slope on $[.15,1/e]$ applies and the
new base value at $1/e$ is $rH(L,W-1)/H(L,W)$. The sum of the
linear payments minus $(e-1)u$ is precisely
$$
 u\mathcal T H/H-O(u/k)
$$
since $b+r=e-1$. The quadratic coefficient in the cost is
still bounded above by $-.7$ because $D_1=o(1)$.
The rest of the [correction calculation](sparse-frontier.md#including-the-discount)
therefore gives a cost at most
$$
 -4h^2-.7u^2-uL^{-m}+O(hu+1/k).
$$
If $h\le L^{-m-1}$ the mixed term is $o(uL^{-m})$. Otherwise
$t/k\le L^{m+1}$ and $u=o(h)$ uniformly. This verifies the
required induction without changing either power correction.

## Curvature and the higher orders

At fixed $L$ differentiation in $W$ uses
$V_W=(d+1/(2V))^{-1}$ and $z_W=-(1+z)V_W/V$.
At fixed $W$ differentiation in $L$ simply gives $z_L=1/V$.
For $H_0=V^{-\nu}$,
$$
 \mathcal T H_0=\kappa V^{-\nu-2}+O(V^{-\nu-3}).
$$
Indeed the first-order terms in the shift cancel and the leading
term is $r(H_0)_{WW}/2$. The explicit derivative of the term
$\kappa z V^{-\nu-1}$ cancels this, while its shifted difference
starts at order $V^{-\nu-3}$. Adding $-M_1 z V^{-\nu-2}$ to
$H$ gives
$$
 \mathcal T H=V^{-\nu-3}\left(M_1+O(1)+O(M_1/V)\right).
$$
Choose $M_1$ large. This proves (3) with $m=4$, establishing (2).

More generally for every fixed integer $n\ge1$ one may take
$$
 H^{[n]}=V^{-\nu}\left(1+
    \sum_{i=1}^n V^{-i}P_i(z)-M_n z V^{-n-1}\right)
$$
with $P_i(0)=0$, $P_1(z)=\kappa z$, and $M_n$ sufficiently
large. To define $P_i$, apply $\mathcal T$ to the partial sum ending
at $i-1$ without the $M$ term. Set $P_i'$ equal to the coefficient
of $V^{-\nu-i-1}$ in that expansion. This coefficient is a
polynomial in $z$. Indeed, each $W$ derivative of $V^{-p}P(z)$
is $V^{-p-1}[-pP-(1+z)P']/(d+1/(2V))$. The denominator has a
power expansion with uniform remainder, $z$ stays in a fixed
compact interval, and Taylor's theorem for the unit shift to
any fixed order has a uniform next-order error by the same
derivative rule. The new $L$ derivative cancels the chosen
coefficient exactly. The shift and $W$ derivative on the new
term cost one order less by their cancellation. After $n$ steps
the residual is $O(V^{-\nu-n-2})$. The last term with $M_n$
makes it positive at this order as before, so (3) holds with
$m=n+3$. Each correction vanishes at the starting boundary.

## A smaller threshold at the same starting constant

Use $\theta=a/(2(a+1))$, $T_*=k(k\log k)^\theta$,
$p_*=(1+\theta-r)/d$ and the same
$\lambda_*=(c A_0^a p_*^\nu/.00298)^{1/(a+1)}$
as in the [earlier threshold](transition-direct.md#the-exact-sparse-threshold).
Let $T_1$ be the unique real solution of
$T_1 F(u_1(k,T_1))/k=c$ in $(100k,S(k))$. Then
$$
 \frac{T_1}{\lambda_* T_*}
 =1-\frac{D_1^*\log L+D_0^*}{(a+1)L}
       +O\!\left(\frac{(\log L)^2}{L^2}\right)
$$
where
$$
 D_1^*=\frac{\nu(1/2-\theta)}{1+\theta-r},\qquad
 D_0^*=\nu\frac{\log(A_0/\lambda_*)+\tfrac12\log p_*}{1+\theta-r}
                  +\frac{\kappa(1-p_*)}{p_*^2}.
$$
To check this, at $t=\lambda_* T_*$ the implicit equation gives
$$
 V=p_*L+
 \frac{(\theta-1/2)\log L+\log(\lambda_*/A_0)-\tfrac12\log p_*}{d}
 +O(\log L/L).
$$
Substitution into (1) gives
$tF(u_1)/(ck)=1+(D_1^*\log L+D_0^*)/L+O((\log L)^2/L^2)$.
The quadratic part of $F$ gives a smaller relative error since
$u_1=O(k^{-\theta})$ there. The logarithmic derivative of $tF(u_1)$
is $1+a+O(1/L)$ in this interval. This proves the expansion.
The improvement in $D_1^*$ over the earlier coefficient is
$$
 \frac{\nu}{2}\left(\frac1{1+\theta-r}-\frac1{\sigma-r}\right)>0.
$$
As in the [power correction](sparse-frontier.md#crossing-the-exact-sparse-factor),
for each fixed $0<d_*<.05/((a+1)c)$ one obtains $R\le QB^k$
throughout
$$
 t\ge T_1[1-d_*(k/T_1)^{\rho-1}]
$$
eventually. This last assertion uses the implicit $T_1$, since
the power correction is smaller than the displayed logarithmic
remainder. The proof does not yield a growing divisor at $k^{7/5}$.

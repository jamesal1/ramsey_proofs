# A negative correction of fractional order in the sparse transition

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Logarithmic slope](transition-direct.md) · [Earlier correction](../lemmas/sparse-transition.md) · [Compact profile](../lemmas/uniform-profile.md#the-compact-obligations)

**Mathematical draft outside Lean.** Write $B=1-1/e$,
$Q=\binom{t+k-2}{k-1}$ and set
$$
 C=e/2+1/B,\quad c=C-1/2,\quad s=1/(e-2),\quad
 e^\rho=e+\rho,\qquad 1.4<\rho<1.5 .
$$
Use the same $S(k)=A_0 k^{3/2}\sqrt{\log k}$ and the same
discount $F(u)=u+2u^2$ as in the [preceding proof](transition-direct.md#result).
Explicitly $a>1$ solves $1.5a+e^{-a}=e$, $r=e^{-a}$, $\nu=a/2$,
$W=\log t-r\log k$ and
$$
 u=.00298(t/S(k))^a
       \left(\frac{\log S(k)-r\log k}{W}\right)^\nu .
$$
For $100k<t<S(k)$ put $x_0=k/t$, $h=k/(t+Ck)$. Then
$$
 \boxed{\log(R(k,t)/Q)\le
 k\log B+ c kx_0-kF(u)
 -.05 k h^\rho-7 kx_0^2
 +(s+\tfrac12)\log k+O(1).}                              \tag{1}
$$
Thus the previous $O(k x_0^\rho)$ remainder above the leading
coefficient becomes a **saving** of at least
$(.05-o(1))k x_0^\rho$ when $t/k\to\infty$ in this range.
At $t\sim k^{7/5}$ this is at least
$(.05-o(1))k^{1-2\rho/5}$, with exponent about $.432$.
The leading coefficient $c=2.4411176\ldots$ and the power of
the exact sparse threshold stay unchanged.

**Proof flow.** Tracking shrinkage of the second set alone does
not give first-order slack. In the powered split the leading cost
of shrinking both sets on a red step agrees with the tangent
price because $(1+s)/B=se$. Instead match the compact bound at
ratio 100. Use the exact shift $C$ from the outset and keep the
homogeneous correction with a positive sign in the discount.
The compact margin permits that sign. A quadratic discount pays
the scalar errors from the degree and second-set comparisons.
To pay for the interaction with $u$, retain the small positive
slope term dropped in the previous proof.

## Crossing the exact sparse factor

Let $T_0$ be the real solution in $(100k,S(k))$ of
$$
 T_0 F(u(k,T_0))/k=c .
$$
The left side increases from $o(1)$ to infinity since the
logarithmic derivative of $u$ in $t$ is $a-\nu/W>0$.
As in the [threshold computation](transition-direct.md#the-exact-sparse-threshold),
$T_0\sim\lambda_* k(k\log k)^{a/(2(a+1))}$ with the same
$\lambda_*$. For every fixed $0<d<.05/((a+1)c)$, (1) gives
$$
 R(k,t)\le QB^k \quad\text{whenever}\quad
 t\ge T_0\left[1-d(k/T_0)^{\rho-1}\right]                 \tag{2}
$$
eventually. This expresses a power correction **after** retaining
all logarithmic terms of the earlier discount.

Indeed on the interval from the displayed threshold to $T_0$
the logarithmic derivative of $tF(u)$ in $t$ is $a+1+o(1)$
uniformly. Dividing (1) by $kx_0$ after removing $k\log B$,
the leading deficit is at most
$(c(a+1)d+o(1))(k/T_0)^{\rho-1}$, while the correction supplies
$(.05+o(1))(k/T_0)^{\rho-1}$. For $t\ge T_0$ up to $S(k)$
the leading deficit is nonpositive. The $O(\log k)$ cost is
$o(kh^\rho)$ throughout, since $\rho<1.5$. Above $S(k)$ use
the starting estimate.

## Matching the compact ratios

Put $\delta=.05$, $D(h)=\delta h^\rho+4h^2$, $T=t+Ck$,
$P=M k^s h$, and $\bar u=\min(u,.002981)$. For $t\ge15k$
use induction on $k+t$ with
$$
 R(k,t)\le\lceil N\rceil,\qquad
 N=P((e-1)T/k)^k\exp[-k(D(h)+F(\bar u))].
$$
The finitely many bounded $k$ are covered by a large fixed $M$
using the binomial bound, defining $\bar u=0$ if necessary at
small $k$. Above $S(k)$ the old comparison still applies since
$D(h)=o(1)$ and $F(.002981)<.003$.

For $15\le z_0=t/k\le100$, use the
[compact profile](../lemmas/uniform-profile.md#the-compact-obligations)
with $f(y)=.15769+.15y+.14y^3+(-\log B-.44769)y^{100}$ and
$y=(z_0-1)/(z_0+1)$. Write
$E(z_0)=(1+z_0)\log(1+z_0)-z_0\log z_0$.
We have
$$
 E(z_0)\le 1+\log z_0+1/(2z_0),\qquad
 z_0(-\log B-f(y))\le1.14+.011z_0.
$$
For the first inequality integrate $\log(z_0+v)$ from zero to
one and use the tangent at zero. For the second use
$1-y^3\le3(1-y)$ and $-\log B-.44769<.011$.
The margin between $\log((e-1)(z_0+C))-D(h)$ and
$E(z_0)-f(y)$, multiplied by $z_0$, is therefore at least
$$
 c-1.14-.011z_0-(C^2/2+4)/z_0-\delta .
$$
This is positive at 15 and 100 using $2.94<C<2.95$,
and concave between. Since $\bar u=o(1)$ uniformly there,
the induction holds throughout this compact range.

## The powered recursion

Now take $100k<t<S(k)$ so $0<h<.01$. Retain the
[singleton summation and discount calculation](transition-direct.md#induction-and-the-singleton-cost).
The cap is inactive at the current and preceding clique row
for large $k$ and at all smaller red targets at least $15k$.
Put $L=\log k$, $b=1.5a-1$ and
$$
 m=\left(b-\nu r/W+L^{-2}\right)u+
        2(2b+1-2\nu r/W)u^2 .
$$
Then $(k-1)F(u(k-1,t))-kF(u(k,t))\ge m$ and $0\le m\le1.58u$.
Indeed the logarithmic derivative argument in the earlier proof
discarded the contribution from the factor
$$
 \left(1.5-r+\frac{(\log L)/2+\log A_0}{L}\right)^\nu .
$$
Its negative logarithmic derivative in $k$ is at least $L^{-2}$
throughout $[k-1,k]$ eventually, by differentiation. Keep this
term for the linear part.

Set $q=h/B$, $z=eh$, $x=\exp(-sz)$ and
$$
 R_0=Ch(1-1/k)+(k-1)D((k-1)/(T-C))-kD(h),\quad
 p=1-q e^{-R_0-m},\quad v=p^s-x .
$$
We have
$$
 Ch-Ch/k-\delta(1+\rho)h^\rho-12h^2\le R_0\le Ch ,
$$
by bounding the previous $h$ between $(1-1/k)h$ and $h$
and using Bernoulli's inequality. Thus $R_0>0$ eventually.
The ratio of prefactors is at most $1-1/k$ as in the previous
proof, giving the same red density margin $q/(2k)$.

For a child red parameter $j$ put $l=e(j+Ck)/T$ and $h_j=eh/l$.
For $j\ge15k$ take a common lower bound
$$
 J\le l-1-\log l+D(h_j)+F(u(k,j))-\log(e/l)/k .            \tag{3}
$$
At smaller $j$ use the compact estimate $G(j/k)$ with shift
three instead, replacing $D+F$ in (3) by
$-\log((j+3k)/(j+Ck))>-.021$. Such children have $l<1/2$.
For all $l<1/2$, the tangent margin exceeds $.19$ and
$\log(e/l)\le10(l-1-\log l)$, so $J$ up to $.15$ is valid
there for large $k$. For $l\ge1/2$ the prefactor costs $O(1/k)$.

The [same cancellation](transition-direct.md#the-two-changes-in-the-discount)
now gives, if the graph avoids,
$$
 P\le 2v(4k)^s\exp(sk E_*),\qquad
 E_*=(e-1)(D(h)+F(u))-J-s^{-1}\log(v/q).                 \tag{4}
$$
Below we check $0<v<4h$ and $E_*\le O(1/k)$ uniformly,
contradicting (4) for large fixed $M$.

## Uniform cost of the pure correction

First take $m=0$ just in the formula for $v$, writing $v_0$.
Taylor's inequality for $(1-qe^{-R_0})^s$ through its quadratic
term is a lower bound since $1<s<2$. Use the fourth-degree
upper Taylor bound for $\exp(-seh)$. Since
$s(eB-1)=1$ and $C=(se^2 B-(s-1)/B)/2$, this gives
$$
 \frac{v_0/q-1}s
 \ge R_0-Ch-\frac{R_0^2}2-\frac{s-1}{B}hR_0
       +\frac{s^2 e^3B}6 h^2-\frac{s^3 e^4B}{24} h^3
 \ge -\delta(1+\rho)h^\rho-15h^2-Ch/k .
$$
For the last inequality use $1.39<s<1.4$, $.632<B<.633$,
$2.718<e<2.719$ and $R_0\le Ch$. The loss before the $Ch/k$
term is at most $.18h$ since $h^{\rho-1}\le .01^{.4}<.159$.
Thus $v_0>0$ and
$$
 s^{-1}\log(v_0/q)\ge-\delta(1+\rho)h^\rho-16h^2-O(h/k)
$$
by $\log(1-y)\ge-y-y^2$ for $0\le y\le1/2$.
Increasing $m$ increases $v$, and $v\le1-x<4h$.

For $l\ge1/2$ use the tangent to
$D(eh/l)$ at $l=1$, valid by convexity. Its slope has magnitude
$$
 A=\delta\rho(eh)^\rho+8 e^2 h^2\le .66h .
$$
Indeed the two coefficients after dividing by $h$ are at most
$.05\cdot1.5\cdot e^{1.5}\cdot .159$ and $.08e^2$.
Completing the square against
$l-1-\log l\ge(l-1)^2/(2e^2)$ loses at most
$e^2 A^2/2\le 2h^2$. Thus without the child discount one may use
$J=D(eh)-2h^2-O(1/k)$. Altogether the pure correction contributes
at most
$$
 [4(e-1)-4e^2+16+2]h^2+O(1/k)\le -4h^2+O(1/k)
$$
to $E_*$. The $h^\rho$ terms cancel since $e^\rho=e+\rho$.

## Including the discount

On the fixed range $0<h\le .01$ the smooth expansion from the
[earlier proof](transition-direct.md#cancellation-for-small-h)
gives
$$
 s^{-1}\log(v/q)\ge s^{-1}\log(v_0/q)+m-3u^2-O(hu).
$$
Indeed at $h=R_0=0$ the difference is
$s^{-1}\log(1+s(1-e^{-m}))\ge m-(1+s)m^2/2$.
The mixed error is uniform by $R_0\le Ch$ and $v_0/q$ bounded
away from zero, after canceling $h$ in the ratio.
For $l\ge1/2$, $y=j/t\ge l/e-Ch\ge .15$. As before
$$
 u(k,j)=u\, y^a(1+\log y/W)^{-\nu}
 \ge u[r(1+\nu/W)-1.2(|l-1|/e+Ch)] .
$$
Complete the previous square now with slope $A+1.2u/e$.
This permits $J=D(eh)-2h^2+r(1+\nu/W)u-.72u^2-O(hu+1/k)$,
also below $.15$ for smaller $l$. Since $b+r=e-1$, the
remaining total cost is bounded by
$$
 E_*\le -4h^2-.7u^2-u/L^2+O(hu+1/k) .
$$
Here the quadratic coefficient in the discount is at most
$2(e-1)-2(2b+1-2\nu r/W)+3+.72<-.7$ eventually.
If $h\le L^{-3}$ the mixed error is $o(u/L^2)$.
Otherwise $t/k\le L^3$ and $u=o(h)$ uniformly, so it is $o(h^2)$.
This proves (4) yields the desired contradiction.

Finally the [Stirling comparison](transition-direct.md#cancellation-for-small-h)
with the new shift contributes $k\log B+(s+1/2)\log k+O(1)$
and at most
$$
 k\left[c x_0-\left(C^2/2-1/6-C^3 x_0/3\right)x_0^2\right]
$$
before subtracting $k(D(h)+F(u))$. The bracketed quadratic
coefficient exceeds four for $x_0\le .01$, while
$4h^2>3 x_0^2$. This proves (1).

The gain comes from the compact boundary allowing a positive
homogeneous term. It does not remove the leading $c k^2/t$ cost
or establish a growing divisor below the three-halves power.

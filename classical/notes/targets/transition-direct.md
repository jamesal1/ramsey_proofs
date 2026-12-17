# Carrying the logarithmic slope through the sparse transition

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Earlier transfer](../lemmas/sparse-transition.md) · [Starting scale](../lemmas/terminal-edge-ramsey.md#fixed-exponential-savings-and-transfer) · [Powered split](../lemmas/powered-excess.md#a-two-set-inequality)

**Mathematical draft, outside Lean.** This is a direct improvement
of the upper bound throughout $250k<t<S(k)$ using the same starting
constant. It increases the discount in the exponent and decreases
the sufficient threshold prefactor for the exact sparse factor.
The polynomial and logarithmic powers are unchanged.

**Proof flow.** Keep the compact and large-ratio branches of the
earlier induction. In the middle use a discount depending on
$\log t-e^{-a}\log k$. The loss from differentiating this factor
along the previous clique row is paid by the gain at the smaller
red target near $t/e$. Bound the second-order loss on that branch
by using the derivative on the short interval where the discount
decreases. In the powered recursion sum the singleton contributions
by the remaining blue parameter. This permits a smaller prefactor.

## Result

Write $B=1-1/e$, $Q=\binom{t+k-2}{k-1}$, $\sigma=3/2$,
$a>1$ the root of $\sigma a+e^{-a}=e$, $r=e^{-a}$,
$b=\sigma a-1$, $\nu=a/2$, $s=1/(e-2)$ and $L=\log k$.
Take the **same** sufficiently large $A_0$ as in the earlier
transfer, so $S(k)=A_0 k^{3/2}\sqrt L$ suffices for
$R(k,t)\le QB^k e^{-.003k}$ for $t\ge S(k)$.
For $250k<t<S(k)$ set
$$
 W=\log t-rL,\qquad
 G=\left(\frac{\log S(k)-rL}{W}\right)^\nu,\qquad
 u=.00298(t/S(k))^a G,\quad F(u)=u+2u^2 .
$$
With $h=k/(t+3k)$ and $D$ the small-$h$ correction from the
[earlier transfer](../lemmas/sparse-transition.md#the-correction-at-small-h)
with constants chosen below, the bound is
$$
 \log(R/Q)\le k\log B+\frac{5k^2}{2t}-kD(h)-kF(u)
                +(s+\tfrac12)\log k+O(1).                \tag{1}
$$
In particular for $t/k\to\infty$ in this range,
$$
 \boxed{\log(R/Q)\le k\log B+
 \left(\frac e2+\frac1B-\frac12\right)\frac{k^2}t-kF(u)
 +O\left(k(k/t)^\rho+\log k\right),}                      \tag{2}
$$
where $1<\rho<3/2$ solves $e^\rho=e+\rho$.
For $w=(t/S(k))^a$ we have $G\ge1$ and
$$
 F(u)-(.0029 w+.0000841w^2)
 \ge .00008w-(.0000841-2(.00298)^2)w^2>0 .
$$
At $t=k^{\beta+o(1)}$, $1<\beta<3/2$, the new linear discount
divided by the former linear discount tends to
$$
 \frac{.00298}{.0029}
 \left(\frac{3/2-r}{\beta-r}\right)^{a/2}.
$$
This compares the discounts. The common error in (2) may absorb
the difference at the bottom of the range.

## The exact sparse threshold

Let $\theta=a/(2(a+1))$, $T_*=k(k\log k)^\theta$, and put
$$
 G_*=\left(\frac{\sigma-r}{1+\theta-r}\right)^\nu,\quad
 c=\frac e2+\frac1B-\frac12,\quad
 \lambda_*=\left(\frac{c A_0^a}{.00298 G_*}\right)^{1/(a+1)},
 \qquad
 D_*=\nu\left(\frac{1/2}{\sigma-r}
                  -\frac{\theta}{1+\theta-r}\right)>0 .
$$
For any fixed $0\le d_*<D_* /(a+1)$ we get
$$
 R(k,t)\le QB^k
 \quad\text{throughout}\quad
 t\ge\lambda_* T_*
 \left(1-d_*\frac{\log\log k}{\log k}\right)              \tag{3}
$$
eventually. Relative to the earlier sufficient prefactor the ratio
is $(.0029/(.00298G_*))^{1/(a+1)}<.95$. For instance,
$1.68<a<1.70$, $.182<r<.187$ and $.313<\theta<.315$ by
substitution. Thus $G_*>(1-.14)^{-.84}>1.132$ by the first
three terms of the binomial series, enough for the comparison.
The absolute value of $A_0$ is still unspecified.

Indeed at the left edge of (3),
$$
 G=G_*\left(1+D_*\frac{\log L}{L}+O(1/L)\right),\qquad
 \frac{ku}{k^2/t}
 =c\left(1+(D_*-(a+1)d_*)\frac{\log L}{L}+O(1/L)\right).
$$
Positivity of $D_*$ follows from $\sigma=3/2$ and $\theta<1/2$.
The relative error in (2) after dividing by $k^2/t$ is
$O((k/t)^{\rho-1}+t\log k/k^2)=o(1/L)$ uniformly up to $S(k)$.
Also $tu$ increases with $t$ since its logarithmic derivative
is $1+a-\nu/W$. These observations prove (3), including the
leading prefactor itself.

## Induction and the singleton cost

Use $T=t+3k$, $P=M k^s h$, $M$ sufficiently large and fixed.
Induct on $k+t$ with
$$
 R(k,t)\le\lceil N\rceil,\qquad
 N=P((e-1)T/k)^k\exp[-k(F(\bar u)+D(h))] .
$$
Use $\bar u=\min(u,.002981)$ for $t>250k$, and zero below
or at $250k$. For the finitely many small $k$ where definitions
are unnecessary omit the discount. The binomial bound suffices
there on increasing $M$, because $N$ grows as $t^{k-1}$.
Use the [compact margin](../lemmas/uniform-profile.md#the-compact-obligations)
up to $250k$. At $t\ge S(k)$ use the starting bound,
$F(.002981)<.003$, $D(h)=o(1)$ and
$Q\le \frac{k}{t+k-1}(e(t+k)/k)^k$. In the middle $u$ increases
with $t$ up to $.00298$, since $a-\nu/W>0$. At $(k-1,t)$
the cap remains inactive eventually by $S(k)/S(k-1)\to1$.

In the [powered inequality](../lemmas/powered-excess.md#a-two-set-inequality)
write $x+v=p^s$, $0<v<1$. The factor $j+l$ in (4) there
can be replaced by
$$
 H_l=\sum_{i=0}^{l-2}v^i\le 1/(1-v),\qquad H_1=0 .
$$
Indeed after factoring out $(1-p)^s A^s x^{-j}v^{-(l-1)}$
from its recurrence (3), the children cost at most
$xH_l+vH_{l-1}$ and the singleton costs $v^{l-1}$.
Their sum is $p^s H_l$ for $l\ge2$. The same argument works
for any common upper bound $A x^{-j/s}$ for the second sets.

## The two changes in the discount

For the previous clique row use
$$
 m_0=\left(b-\frac{\nu r}{W}\right)u+
       2\left(2b+1-\frac{2\nu r}{W}\right)u^2.
$$
Then $(k-1)F(u(k-1,t))-kF(u(k,t))\ge m_0$.
In fact $ku$ at fixed $t$ is a constant times
$$
 k^{-b}\left(\sigma-r+
     \frac{\frac12\log L+\log A_0}{L}\right)^\nu W^{-\nu}.
$$
The parenthesized expression decreases with $k$ eventually.
Along $[k-1,k]$ the negative logarithmic derivative with
respect to $k$ in log coordinates is at least $b-\nu r/W$
at the right endpoint, since $W$ is larger at smaller $k$.
For $ku^2$ the analogous bound is $2b+1-2\nu r/W$.
Integrate and use $(1-1/k)^{-d}\ge 1+d/k$ for $d\ge0$.
In particular $0\le m_0\le1.58u$ for large $k$.

Use the [earlier parameters and calculation](../lemmas/sparse-transition.md#induction-and-the-two-payments)
with the present $m_0$, denoting its degree payment by $r_0$
to distinguish it from $r=e^{-a}$. Explicitly
$$
 q=h/B,\quad z=eh,\quad x=e^{-sz},\quad
 p=1-qe^{-r_0-m_0},\quad v=p^s-x .
$$
Take $r_0=2.99h$ when $h\ge h_0$ and otherwise
$r_0=3h(1-1/k)+(k-1)D((k-1)/(T-3))-kD(h)$.
The new ratio of prefactors
$(1-1/k)^{s+1}/(1-3/T)$ is at most $1-1/k$ for $t>250k$.
Thus the initial red density is still at least $p+q/(2k)$.
The following estimates also establish $0<v<4h$.

For the second sets write $l=e(j+3k)/T$, $h_j=eh/l$.
The new prefactor ratio is $e/l$. Hence with
$A=P(B/z)^k e^{3kz}$ the bound $2A x^{-j/s}e^{-kJ}$ holds
for every common lower bound
$$
 J\le l-1-\log l+F(\bar u(k,j))+D(h_j)-\log(e/l)/k
                    \qquad (1\le j\le t).                \tag{4}
$$
At $j=t$ use $\lceil N\rceil\le2N$. For $l<1/2$ the
subtraction in (4) is at most $10(l-1-\log l)/k$, so the
remaining tangent margin exceeds $.18$ eventually. Elsewhere
it costs $O(1/k)$. The powered bound, now with $H_k\le2$,
and the same cancellation give
$$
 P\le 2v(4k)^s\exp(sk E),\qquad
 E=(e-1)(F(u)+D(h))-J-s^{-1}\log(v/q).                   \tag{5}
$$
Since $v<4h$, a bound $E\le O(1/k)$ independent of $M$ is
sufficient by choosing $M$ large.

For $h\ge h_0$ one has $u=o(1)$ uniformly and $D(h)=0$.
Take $J=-O(1/k)$ and use the
[shift-three inequality](../lemmas/cross-density.md#smaller-loss-on-the-sparse-side)
$v/q\ge1+.018sh$ at zero discount, which can only increase
when $m_0$ is restored. Hence $E<0$ eventually in this case.

## Cancellation for small h

For clarity set $c_*=e/2+1/B$, $d=3-c_*$ and use
$D_0(h)=dh-C h^\rho+K h^2$ with
$C=(d+Kh_0)h_0^{1-\rho}$. Take $D=D_0$ below $h_0$, and
zero above. Choose $K$ large then $h_0$ sufficiently small.
The [earlier small-$h$ proof](../lemmas/sparse-transition.md#the-correction-at-small-h)
gives $r_0=3h-D_0(h)-hD_0'(h)+O(h^2+h/k)$, $0<r_0<4h$.
Its smooth expansion and
$\log(1+s(1-e^{-m_0}))/s\ge m_0-(1+s)m_0^2/2$ imply
$$
 s^{-1}\log(v/q)\ge r_0-c_* h+m_0-3u^2-O(h^2+hu),
$$
since $(1+s)1.58^2/2<3$.

On $l\ge1/2$, taking $h_0$ small ensures $j>250k$ and
$y=j/t\ge .15$. The discount there is
$$
 u(k,j)=u f(y),\qquad f(y)=y^a(1+\log y/W)^{-\nu}.
$$
This function increases on $[.15,1]$. On $[.15,1/e]$ its
derivative is at most $1.2$ eventually, by uniform convergence
to $a y^{a-1}$. Thus
$$
 f(y)\ge r(1+\nu/W)-1.2(|l-1|/e+3h),
$$
using $y\ge l/e-3h$ and $f(1/e)\ge r(1+\nu/W)$.
As before $D(h_j)\ge D_0(eh)-O(h)|l-1|$, with absolute
constants. Complete the square against
$l-1-\log l\ge(l-1)^2/(2e^2)$, dropping the nonnegative
quadratic part of the child discount. Including $l<1/2$
by its fixed margin, (4) permits
$$
 J=r(1+\nu/W)u+D_0(eh)-.72u^2-O(hu+h^2+1/k).
$$
The extra linear payment $r\nu u/W$ exactly offsets the loss
in $m_0$. Since $b+r=e-1$, all linear discount terms in (5)
cancel. The quadratic coefficient is at most
$$
 2(e-1)-2(2b+1-2\nu r/W)+3+.72<-.7
$$
eventually. The pure correction terms combine to
$$
 eD_0(h)+hD_0'(h)-D_0(eh)-dh=-K(e^2-e-2)h^2 .
$$
The other errors are $O(hu+h^2+1/k)$ independently of $K$
for sufficiently small $h_0$ as in the earlier proof. Absorb
the mixed term into $.7u^2+O(h^2)$ and choose $K$ to finish
the bound $E\le O(1/k)$. This proves the induction.

Finally
$Q=t^{k-1}\prod_{i=0}^{k-2}(1+i/t)/(k-1)!$.
The log product is at least
$k^2/(2t)-k^3/(6t^2)-O(k/t)$.
On $k/t\le1/250$, the quadratic saving in
$k\log(1+3k/t)\le 3k^2/t-4k^3/t^2$ covers this cubic error.
The prefactor $M k^s h$ cancels the inverse $k/t$ from the
comparison with the factorial. Stirling's formula gives (1),
and the expansion of $D$ gives (2).

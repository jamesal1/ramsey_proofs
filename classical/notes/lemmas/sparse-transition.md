# A smaller loss and a larger discount in the sparse transition

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Previous comparison](cross-density.md#smaller-loss-on-the-sparse-side)

**Mathematical draft outside Lean.** Use $Q=\binom{t+k-2}{k-1}$,
$B=1-1/e$, $s=1/(e-2)$ and $1.5a+e^{-a}=e$ with $a>1$.
Fix the **same** sufficiently large $A_0$ giving the
[starting bound](terminal-edge-ramsey.md#fixed-exponential-savings-and-transfer)
$R\le QB^ke^{-.003k}$ for $t\ge S=A_0k^{3/2}\sqrt{\log k}$.
Set
$$
 w=(t/S)^a,\quad u=.0029w,\quad F(u)=u+10u^2,\quad
 c_*=\frac{s e^2 B-(s-1)/B}{2}=\frac e2+\frac1B,\quad
 d=3-c_*>0.
$$
For $250k<t<S$ and large $k$ the draft gives
$$
 \log(R/Q)\le k\log B+\frac{5k^2}{2t}-kF(u)-kD(h)+O(\log k),
 \qquad h=\frac{k}{t+3k},\qquad
 D(h)=\begin{cases}
 dh-Ch^\rho+K h^2 & h<h_0,\\
 0 & h\ge h_0 .
 \end{cases}                                             \tag{1}
$$
Here $e^\rho=e+\rho$ with $1<\rho<3/2$ (the unique root in
this interval). Choose $K>0$ sufficiently large, then $h_0>0$
sufficiently small and $C=(d+Kh_0)h_0^{1-\rho}$.
In particular for $k=o(t)$ in this range,
$$
 \boxed{\log(R/Q)\le k\log B+
 (c_*-\tfrac12)\frac{k^2}t-kF(u)
 +O\left(k(k/t)^\rho+\log k\right).}                     \tag{2}
$$
The coefficient is $2.44112$ to five decimal places, down
from $2.5$. The former discount per row was $.001w+.0001w^2$.
The new one is $.0029w+.0000841w^2$, larger for every $0<w\le1$.
For bounded ratios the gain may be smaller than the rounding allowance.

## Induction and the two payments

Use [the powered inequality (4)](powered-excess.md#a-two-set-inequality)
with the [sparse induction](sparse-threshold.md#transfer-proof).
Write $T=t+3k$, $P=M_0k^{10}$ and induct on $k+t$ with
$$
 R(k,t)\le\lceil N\rceil,\qquad
 N=P((e-1)T/k)^k\exp[-k(F(\min(u,.00291))+D(h))].
$$
Omit the discount at $k=1$. Bounded $k$ follow by increasing $M_0$
using the finite powered bound. Below or at $250k$ take $h_0<1/253$
and use the [compact margin for $G$](uniform-profile.md#the-compact-obligations)
since $u=o(1)$ there. Above or at $S$, $F(.00291)<.003$ and
$D(h)=o(1)$ uniformly. Use the starting bound and
$Q\le(e(t+k)/k)^k$. In the interior the cap is inactive also at
$(k-1,t)$ since $S(k)/S(k-1)\to1$, and at $(k,j)$ for $j\le t$.

Put $b=1.5a-1$, $m_0=bu+10(2b+1)u^2$. The change in the $kF$
discount at $(k-1,t)$ is at least $m_0$, by the powers of $k$
and monotonicity of the log factor. Here $1.4<b<1.55$,
$0\le m_0\le2u$. Let $\Delta$ be the change in $kD$, namely
$(k-1)D((k-1)/(T-3))-kD(h)$. Put
$$
 q=h/B,\quad z=eh,\quad x=e^{-sz},\quad
 p=1-q e^{-r-m_0},\qquad v=p^s-x
$$
where $r\le 3h(1-1/k)+\Delta$ is specified below. The preceding
order divided by $N$ is at most $q(1-1/k)^{10}e^{-r-m_0}$,
using $(1-3/T)^{k-1}\le e^{-3h(1-1/k)}$. Thus the red density
at the root is at least $p+q/(2k)$, since $e^{-r-m_0}>.6$ and
$1/N=o(q/k)$.

For the second set write $l=e(j+3k)/T$, $h_j=eh/l$ and
$A=P(B/z)^k e^{3kz}$. Induction, or $n=\lceil N\rceil$ at $j=t$,
gives $|Y|\le2A x^{-j/s}e^{-kJ}$ for any common lower bound
$$
 J\le l-1-\log l+u(j/t)^a+D(h_j),\qquad 1\le j\le t.
$$
Since $1+s=s(e-1)$, the powered inequality and cancellation
of $A^sx^{-t}q^{-k}$ as in the original proof give
$$
 P\le 4k(4k)^s\exp(sk E),\qquad
 E=(e-1)(F(u)+D(h))-J-s^{-1}\log(v/q).                    \tag{3}
$$
Here $0<v\le1-x<4h$ and $r+m_0\ge0$ in the choices below.
It suffices to show $E\le O(1/k)$ with absolute constants.

For $h\ge h_0$ we have $D(h)=0$, $\Delta\ge0$ and $u=o(1)$
uniformly. Take $r=2.99h$. The [shift-three calculation](cross-density.md#smaller-loss-on-the-sparse-side)
at $m_0=0$ gives $v/q\ge1+.018sh$, and $m_0\ge0$ can only
increase it. Thus $J=0$ suffices for all large $k$.

## The correction at small h

Write $D_0(h)=dh-Ch^\rho+Kh^2$ for the untruncated expression.
Require $Kh_0$ sufficiently small relative to $d$. On $(0,2eh_0]$
the ratio $D_0(h)/h$ decreases, since
$(\rho-1)C(2eh_0)^{\rho-2}>K$. It vanishes at $h_0$.
Thus $D\ge0$ everywhere and $D\ge D_0$ through $2eh_0$.
For $h<h_0$ take $r=3h(1-1/k)+\Delta$. Uniformly here,
$$
 r=3h-D_0(h)-hD_0'(h)+O(h^2+h/k).
$$
Indeed the preceding argument of $D$ is smaller than $h$,
its difference from $h$ is $-h(1-3h)/(k-3h)$, and
$|D_0'|+h|D_0''|=O(1)$ on $(0,2eh_0]$ independently of $K,h_0$.
In particular $0<r<4h$ eventually. We claim
$$
 s^{-1}\log(v/q)\ge r-c_*h+m_0-8u^2-O(h^2+hu).             \tag{4}
$$
The expression extends smoothly to $h=0$ treating $r,m_0$
as independent variables, by cancelling the common factor $h$.
At $m_0=0$ the linear terms are $r-c_*h$ from the second-order
expansions of $(1-qe^{-r})^s$ and $e^{-seh}$. At $h=r=0$
it equals $s^{-1}\log(1+s(1-e^{-m_0}))$, at least
$m_0-(1+s)m_0^2/2$ by $\log(1+x)\ge x-x^2/2$.
The mixed difference is $O((h+|r|)m_0)$ by bounded derivatives
on a fixed neighborhood with $0\le m_0\le.006$. This proves (4)
and positivity of $v$.

For the other payment we may take
$$
 J=e^{-a}u+D_0(eh)-a^2u^2/2-O(hu+h^2).                    \tag{5}
$$
For $l\ge1/2$ use $D(h_j)\ge D_0(h_j)\ge D_0(eh)-O(h)|l-1|$,
$(j/t)^a\ge e^{-a}-a(|l-1|/e+3h)$ and
$l-1-\log l\ge(l-1)^2/(2e^2)$. Complete the square.
For $l<1/2$ the tangent deficit alone exceeds $.19$ and
$D(h_j)\ge0$. All constants in (4) and (5) are independent of $K,h_0$.

Substitute in (3). The linear term in $u$ cancels by
$b+e^{-a}=e-1$. The quadratic coefficient is at most
$10(e^{-a}-b-1)+8+a^2/2<-10$. The terms in $h$ combine to
$$
 eD_0(h)+hD_0'(h)-D_0(eh)-dh
 =-K(e^2-e-2)h^2.
$$
The $h^\rho$ term cancels by choice of $\rho$. This allows us
to join the compact estimate without using up any linear margin.
Absorb $O(hu)$ into $10u^2+O(h^2)$. Since $e^2-e-2>0$, choose
$K$ large enough to dominate the remaining $O(h^2)$ uniformly.
This proves $E\le O(1/k)$, contradicting (3) for large $k$.
The [Stirling comparison](uniform-sparse.md#removing-the-polynomial-prefactor)
gives (1), and $h=k/t+O((k/t)^2)$ gives (2).

## Where the exact sparse factor starts

Put $\theta=a/(2(a+1))$ and $T_*=k(k\log k)^\theta$.
For $t\sim\lambda T_*$, $\lambda>0$ fixed, (2) gives
$$
 \log(R/(QB^k))\le
 \left(c_*-\tfrac12-.0029\,\lambda^{a+1}/A_0^a+o(1)\right)k^2/t.
$$
Thus any fixed $\lambda>((c_*-1/2)A_0^a/.0029)^{1/(a+1)}$
suffices for $R\le QB^k$ eventually throughout $t\ge\lambda T_*$.
Indeed the payment relative to $k^2/t$ only increases up to $S$,
the errors are uniformly negligible there, and the starting bound
covers larger $t$. Compared with the analogous balance for the
previous estimate this multiplies the sufficient prefactor by
$((c_*-1/2)/(2.5\cdot2.9))^{1/(a+1)}\approx .667107$.
The absolute $A_0$ is unspecified. This changes the comparison
at the same starting constant and leaves the power unchanged.

**Arithmetic check.** At 60 decimal digits the roots are
$a\approx1.6890590683$ and $\rho\approx1.4203701180$, with
$c_*-1/2\approx2.4411176211$. A short VM check evaluated the
expression in (3) at $K=1000$, $h_0=10^{-8}$, $k=10^{35}$,
$h/h_0\in\{1,.999,.5,1/e,.1,.001,10^{-5}\}$,
$u\in\{0,h,\sqrt h,.0029\}$ and
$l\in\{.5,.9,1,1.1,e,1\pm h,1\pm u\}$. It used the exact
$\Delta$, $r=3h(1-1/k)+\Delta$ and the individual tangent
expression for $J$. All 252 evaluations were negative. The inputs
vary independently to test signs. This check supplies neither
a uniform bound nor explicit admissible cutoff constants.

# A sharper threshold for the exact sparse factor

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


The [terminal information update](terminal-edge-ramsey.md) supplies the input $\sigma=3/2,\lambda=1/2$, giving $K k(k\log k)^{.314061354\ldots}$ with the exact exponent there.

16 December 2026 · Proof flow · [Original induction](uniform-sparse.md) · Rational brackets

Mathematical draft, outside Lean. The initial version uses the paper
[continuation of the half product](renewed-marks.md). The transfer
itself needs only the [powered two-set bound](powered-excess.md).

The subsequent [density drift argument](sparse-drift.md) supplies (2)
with $\sigma=2,\lambda=0$. Thus the transfer on this page also gives
the stronger threshold $Kk^\tau$ and discount $c\min(k,t^a/k^{2a-1})$.
The [weighted selection proof](compensated-drift.md) supplies (2)
with $\sigma=5/3,\lambda=2$, lowering the sufficient polynomial
exponent to $1.399641168\ldots$ with a log factor.
The [square-root information bound](square-root-ramsey.md) gives
$\sigma=3/2,\lambda=1$ and hence the threshold
$K k^{1.314061354\ldots}(\log k)^{.628122709\ldots}$.

## Result

Write $B=1-1/e$, $C=-\log B$, $Q(k,t)=\binom{t+k-2}{k-1}$. Let
$2a+e^{-a}=e$ with $a>1$, $\tau=2-1/(a+1)=1.547521484\ldots$.
For absolute constants $K,c>0$, all sufficiently large $k$ and all
$$
 t\ge K k^\tau(\log k)^{a/(a+1)},
$$
we obtain
$$
 R(k,t)\le Q(k,t) B^k
 \exp\left[-c\min\left\{k,\frac{t^a}{k^{2a-1}(\log k)^a}\right\}\right]. \tag{1}
$$
The threshold log power is $.547521484\ldots$, down from $10/(a+1)$
by direct balancing in the earlier proof. The polynomial exponent is
unchanged. If using only the Lean half product as the starting input,
replace $(\log k)^a$ by $(\log k)^{6a}$ and multiply the threshold log
power by six.

## What input would suffice for a smaller power?

Fix $3/2\le\sigma\le2$, $\lambda\ge0$ and $A_0,d>0$. Assume that
for all sufficiently large $k$,
$$
 t\ge S(k)=A_0 k^\sigma(\log k)^\lambda
 \quad\Longrightarrow\quad R(k,t)\le Q(k,t)B^k e^{-dk}. \tag{2}
$$
Define $a$ afresh by $\sigma a+e^{-a}=e$ and set $b=\sigma a-1$.
Then (1) holds with
$$
 \tau=\frac{\sigma a+1}{a+1},\qquad
 \text{threshold log power } \frac{\lambda a}{a+1},
 \qquad \text{discount } c\min\{k,t^a k^{-b}(\log k)^{-\lambda a}\}.
$$
Here $K,c$ can depend on the input. All roots have $1.2<a<1.7$ and
$1.4<b<1.54$, by substitution and monotonicity.

| Starting power $\sigma$ | Output power $\tau$ | Status here |
|---|---|---|
| 2 | 1.547521484… | With $\lambda=0$ from [density drift](sparse-drift.md) or $\lambda=1$ from the continued product |
| 1.90 | 1.506140850… | Covered by weighted deletion |
| 1.88 | 1.497572307… | Covered by weighted deletion |
| 1.85 | 1.484530528… | Covered by weighted deletion |
| 1.80 | 1.462279002… | Covered by weighted deletion |
| 1.70 | 1.415765551… | Covered by weighted deletion |
| 5/3 | 1.399641168… | With $\lambda=2$ from [weighted deletion](compensated-drift.md) |
| 3/2 | 1.314061354… | With $\lambda=1$ from [the square-root bound](square-root-ramsey.md) |

Indeed $\tau=3/2$ requires $1.5a+0.5+e^{-a}=e$ and
$\sigma=1.5+0.5/a=1.885642890\ldots$. The root $a$ decreases with
$\sigma$ and $(e+1-e^{-a})/(a+1)$ decreases with $a$ in this range.
The rational calculation
brackets each displayed decimal by consecutive multiples of $10^{-9}$
(extended job `roottransfer1216a`, exit 0). These are checks of the scalar
constants only.

For the unconditional input take $\sigma=2,\lambda=1$ and $A_0$ large.
In the [continued product comparison](renewed-marks.md#the-product-and-the-book-multiplier)
$m=k-2$ then satisfies $m\le D/10$, since $D$ is asymptotic to a
positive constant times $\sqrt{t/\log t}$ and $t/\log t$ increases.
That comparison gives $e^{-m}$ beyond its cutoff $M$ and
$(m+1)(0.4\log t)^{-m}$ through $M$, before rounding. Both imply (2)
with $d=1/4$ for large $k$, since $C<.46$ and rounding costs at most
a factor two. Alternatively the direct [half-product comparison](uniform-sparse.md#inductive-estimate)
gives (2) for $\sigma=2,\lambda=6$.

## Transfer proof

Take $s=1/(e-2)$, so $s(b+e^{-a})=1+s$. For $k\ge2$ let
$$
 u=\epsilon(t/S(k))^a,\quad F(u)=u+100u^2,\qquad
 W(k,t)=kF(\min\{u,2\epsilon\})
$$
with $\epsilon\le10^{-5}$ positive and $F(2\epsilon)<d$. Set $W(1,t)=0$.
We prove by induction on $k+t$ for all positive integers
$$
 R(k,t)\le\lceil N\rceil,\qquad
 N=P\left(\frac{(e-1)T}k\right)^k e^{-W(k,t)},\quad
 P=M_0 k^{10},\quad T=t+20k. \tag{3}
$$
For bounded $k$ enlarge $M_0\ge1$ using the finite powered bound.
For $t\ge S(k)$ use (2) and $Q\le(e(t+k)/k)^k$. Below $S(k)$ the cap
is inactive even at $(k-1,t)$ for large $k$, since $S(k)/S(k-1)\to1$.
It is also inactive at $(k,j)$ for $j\le t$. There
$$
 W(k-1,t)-W(k,t)\ge m_0:=bu+100(2b+1)u^2\le2u.
$$
Indeed the linear and quadratic terms in $W$ contain the powers
$k^{-b}$ and $k^{-2b-1}$ respectively, with nonincreasing log factors.
Apply $(1-1/k)^{-c'}\ge1+c'/k$ separately. This larger coefficient
$2b+1$ in the degree comparison is the purpose of the quadratic term.

Put $h=k/T\le1/20$, $q=h/B$, $z=eh$, $p=1-q e^{-8h-m_0}$,
$x=e^{-sz}$ and $v=p^s-x$. As in the [shift 20 proof](uniform-sparse.md#the-exact-sparse-factor-also-follows-without-the-density-calculations),
the previous blue row gives maximum blue degree below
$N q(1-1/k)e^{-8h-m_0}$ on an avoiding graph of order $\lceil N\rceil$.
The ordered red density including the diagonal in the denominator is
at least $p+q/(2k)$, since $e^{-8h-m_0}>.6$ and $N/T\to\infty$
uniformly by (3)'s formula.

Here we need some of the margin from the shift. At $m_0=0$, Bernoulli's
inequality and $e^{-sz}\le1-sz+(sz)^2/2$ give
$$
 v/q\ge 1+s(1-e^{-8h}-s e^2 B h/2)\ge1+2sh
$$
by $1-e^{-8h}\ge6h$ and $s e^2 B/2<3.3$. Restoring $m_0$ adds at least
$s(1-qe^{-8h})^{s-1}e^{-8h}(1-e^{-m_0})$ by convexity. The product
preceding the last parenthesis, apart from $s$, is at least $1-10h$.
Thus $v/q\ge1+s(1.9h+m_0-m_0^2/2)$. Using
$\log(1+y)\ge y-y^2/2$ and $(1.9h+m_0)^2\le 8h^2+2m_0^2$ yields
$$
 \log(v/q)\ge s(h+m_0-8u^2),\qquad q\le v<4h. \tag{4}
$$
The upper bound follows from $v\le1-x$.

For the second set keep just the linear discount $ku(j/t)^a$.
Put $A=P(B/z)^k e^{20kz}$ and $l=e(j+20k)/T$. For $j\le t$,
induction (or $\lceil N\rceil\le2N$ at $j=t$) gives
$$
 |Y|\le 2A e^{zj}\exp[-k(l-1-\log l)-ku(j/t)^a]
 \le 2A x^{-j/s}\exp[k(-e^{-a}u+20ahu+a^2u^2/2)] . \tag{5}
$$
The last inequality uses $l-1-\log l\ge(l-1)^2/(2e^2)$ on $(0,e]$
and $(j/t)^a\ge e^{-a}-a(|l-1|/e+20h)$, followed by completing the square.

Apply the [powered inequality (4)](powered-excess.md#a-two-set-inequality)
with (5), exactly as in the original induction. The root score is at
least $N^{1+s}(q/(2k))^s$. Cancel using
$A^s x^{-t}q^{-k}=N^{1+s}e^{(1+s)k F(u)}/P$ and $(t+k)v\le4k$.
By (4) this gives
$$
 P\le4k(4k)^s\exp\left(sk\left[
 (b+e^{-a})F(u)-e^{-a}u+20ahu+a^2u^2/2-h-m_0+8u^2
 \right]\right).
$$
The linear terms in $u$ cancel. The coefficient of $u^2$ is
$100(e^{-a}-b-1)+a^2/2+8<0$ and $20au<1$. This contradicts
$P\ge k^{10}$ and proves (3).

For $k^\tau(\log k)^{\lambda a/(a+1)}\le t<S(k)$, Stirling as in the
original proof gives
$$
 \log(R/Q)\le -Ck+20k^2/t-ku+O(\log k).
$$
The ratio $ku/(k^2/t)$ equals
$\epsilon A_0^{-a} t^{a+1}/(k^{\sigma a+1}(\log k)^{\lambda a})$.
Taking $K$ sufficiently large makes it at least 80. Also $ku$ grows at
least as fast as a positive power of $k$ at the left endpoint and
increases thereafter. This gives (1) with the stated replacements,
using (2) beyond $S(k)$.

## Limitation of this calculation

For a monomial discount $t^a k^{-b}$ of at most linear size at
$t=k^\sigma$, one needs $b\ge\sigma a-1$. The first-order payment
in this split requires $b+e^{-a}\ge e-1$. Balancing the discount
against $k^2/t$ then needs a power at least
$$
 \max\left\{\frac{\sigma a+1}{a+1},
             \frac{e+1-e^{-a}}{a+1}\right\}.
$$
For $a>0$ the first expression increases and the second decreases,
so the table attains the minimum for this test. The quadratic term
fixes the error at equality. It does not move the crossing of the two
curves.

There is a comparison argument even without a monomial ansatz. Consider
the idealized first-order condition for a discount $W$,
$$
 k\partial_k W(k,t)+(e-1)W(k,t)\le W(k,t/e).
$$
Assume it holds for real $k\ge1$, $1\le t\le k^\sigma$, with $W$
differentiable in $k$ in the interior and continuous up to the starting
point. Assume $W(t^{1/\sigma},t)\le M t^{1/\sigma}$ and
$W(k,t)\le M t^a k^{-b}$ for $0<t<1$. Here $a,b$ have the critical
values from the transfer. Then everywhere on this domain
$$
 W(k,t)\le M t^a k^{-b}.
$$
In fact the proposed upper bound solves the equality and matches the
starting envelope. Subtract it and induct over $1\le t<e$, $e\le t<e^2$,
and so on. In each band the right-hand difference is nonpositive by
the preceding band, so the difference times $k^{e-1}$ is nonincreasing
from $k=t^{1/\sigma}$. Thus changing the shape alone cannot improve the
power in this continuous model. This comparison imposes a specific
bottom boundary and a linearized inequality. It is not a lower bound
on Ramsey numbers or a necessity result for every discrete recursion.

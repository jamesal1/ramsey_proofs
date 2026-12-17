# Integrating the entire sparse transfer by a stopped Poisson process

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Separate curvature estimates](transition-saving.md) · [Degree matching](../targets/degree-sparse.md) · [Powered split](powered-excess.md) · [Frontier](../../README.md)

**Mathematical draft outside Lean.** Keep the same $A_0$ with
$R(k,t)\le Q B^k e^{-.003k}$ for $t\ge S(k)=A_0k^{3/2}\sqrt{\log k}$,
where $Q=\binom{t+k-2}{k-1}$ and $B=1-1/e$.
Write $\sigma=3/2$, $\sigma a+e^{-a}=e$, $a>1$, $r=e^{-a}$,
$\nu=a/2$, $b=\sigma a-1$, $C=e/2+1/B$, $c=C-1/2$,
$s=1/(e-2)$ and $e^\rho=e+\rho$ with $1.4<\rho<1.5$.

Put $L=\log k$, $x=\log t$, $w=k/t$, $h=k/(t+Ck)$ and
$f(v)=\sigma v+\tfrac12\log v+\log A_0$. Take a Poisson process
$N_z$ of rate $r$ starting at zero. Run the clock from $L$ down
to 1. Stop at the first time $z$ when
$$
 x-N_z\ge f(L-z)
$$
or at $z=L-1$ if earlier. Write $V_*=L-z$ at the stop, and put
$$
 H(L,x)=\mathbb E V_*^{-\nu},\quad
 u=.0029886 \left(\frac{t}{A_0k^\sigma}\right)^a H(L,x),
 \qquad F(u)=u+1.275u^2.
$$
Uniformly for $100k<t<S(k)$ the resulting bound is
$$
 \boxed{\log(R/Q)\le k\log B+c kw-kF(u)-kh^\rho
     -7kw^2+O(kwu)+(s+\tfrac12)\log k+O(1).}                 \tag{1}
$$
One may instead replace $u$ in $F$ by $u(1-Kw/(1+10^4Kw))$
for $K=10$ and omit the $O(kwu)$ term.

The stopping expectation replaces every fixed inverse-logarithmic
truncation of the degree matching. The relative loss in the discount
from damping it is $O(k/t)$, polynomially small at every fixed
power $t\sim k^\beta$, $1<\beta<3/2$. At $t\sim k^{7/5}$ the
increase from $.0029875$ alone gives a further
$\Omega(k^{1-a/10}/(\log k)^\nu)$ in log order at the same $A_0$.
The exact sparse factor $QB^k$ has a sufficient threshold specified
below to within $O(k)$ in $t$. This concerns the upper certificate.
The leading powers and the growing-divisor threshold stay unchanged.

**Proof flow.** As in the [suffix rank argument](integrated-suffix.md),
account for all remaining levels of the process. In the upper
recursion the change in the preceding degree bound acts by
differentiation in $L$ at fixed $x$, and the smaller red target
near $t/e$ acts by the translation $x\mapsto x-1$. These are
exactly the drift and jumps of one stopped process. A small change
of the discount pays the finite shift of the red target. Keep the
quadratic cost of the blue degree separately from that of the
smaller red target.

## An exact matching equation

When $1<L$ and $x<f(L)$, put $v=\max(1,f^{-1}(x))$. Conditioning
on the first jump gives
$$
 H(L,x)=e^{-r(L-v)}v^{-\nu}+
           \int_v^L r e^{-r(L-y)} H(y,x-1)\,dy.
$$
Hence in the interior
$$
 H_L(L,x)=r\big(H(L,x-1)-H(L,x)\big).                       \tag{2}
$$
This also follows by differentiating once continuity is known.
Continuity in $L$ at fixed $x$ follows directly from the integral
of a bounded function, including at $L=v$.

Here are uniform bounds for large $L$ and $.9L\le x\le f(L)$.
For $0\le d\le1$,
$$
 H(L,x)\asymp L^{-\nu},\qquad
 0\le H(L,x-d)-H(L,x)\ll dL^{-\nu-1}.                       \tag{3}
$$
Indeed except with exponentially small probability $N_L\le.4L$
by the Poisson exponential moment, since $r<.19$. On this event
the clock stops by remaining height $.3L$. Couple the two inputs
with the same process. At the first stop the process for $x-d$
needs at most $d/\sigma$ extra time if it has no further jumps,
since $f'\ge\sigma$. Each new jump adds at most $1/\sigma$
to the time needed. By independent increments at the stopping
time, the extra time is bounded by the total service time of an
initial interval of length $d/\sigma$ followed by an interval of
length $1/\sigma$ for each new jump, including arrivals during
these intervals. The number of descendants of one such jump
including itself has an exponential tail: to process at least
$n$ individuals the first $n-1$ intervals must produce at least
$n-1$ jumps, of mean $r(n-1)/\sigma$. The initial count is
Poisson of mean $rd/\sigma$, so the total extra time $Z$ satisfies
$\mathbb E(e^{\epsilon Z}-1)=O(d)$ for small fixed $\epsilon>0$,
conditionally on the first stop. If the first stop has remaining
height at least $.3L$ and $Z\le.1L$, the change in the reward is
$O(Z L^{-\nu-1})$. On the remaining paths use the global Lipschitz
bound on the reward for heights at least one, the conditional
moment and the exponential tails. This gives (3), also for a
fixed bounded enlargement of the lower limit on $x$.

By (2) and (3), $H_L/H=O(1/L)$ and $H_{LL}/H=O(1/L)$ inside
the domain, using (2) again at $x-1$. For the preceding clique
row only, when it crosses the boundary, extend the formula
linearly in $L$ from $v$ at fixed $x$ by the interior derivative.
This gives the same first-order Taylor estimate with quadratic
remainder for that step. The extended discount stays below
$.00298861$ for large $k$, since the enlargement is $O(1/k)$
and the original discount increases with $x$ by (3).
The starting comparison applies there since $F(.00298861)<.003$.
Above this enlargement simply use the starting bound.

For comparison with [the finite expansions](../targets/degree-sparse.md#curvature-and-the-higher-orders),
let $\mathcal H(L,x)=H^{[n]}(L,x-rL)$ be any fixed order of
their lower approximation including its negative remainder.
Their positivity calculation gives
$$
 -\mathcal H_L+r(\mathcal H(L,x-1)-\mathcal H(L,x))\ge0 .
$$
It holds on $.5L\le x\le f(L)$ by the same calculation since
the implicit height in that proof is comparable to $L$ and the
scaled distance is bounded (increase $M_n$ if needed).
Stop the present experiment also if $x-N_z<(L-z)/2$ or
$L-z\le .3L$. Both extra stops have exponentially small probability
by the preceding Poisson tail, for $x\ge L+\log 100$.
Until stopping, the expected change per unit time is the displayed
operator, by conditioning on zero, one or multiple arrivals. All
functions and derivatives here are bounded on the stopped domain
including one jump beyond it, so integration gives
$\mathcal H(L,x)\le H(L,x)+O(e^{-\Omega(L)})$ by equality
of the terminal rewards at the boundary. Thus the linear
comparison retains all fixed orders at polynomial ratios.

## Paying the mixed cost

Apply the [separate curvature proof](transition-saving.md#proof)
using the damped discount $U=uG(w)$, where
$$
 G(w)=1-\frac{Kw}{1+10^4Kw}.
$$
Here $K=10$.
The compact comparison is unchanged since $U=o(1)$ there.
In the interior $1-10^{-4}\le G\le1$ and
$|wG'(w)|\le .000025$. The first two derivatives in $\log w$
are uniformly bounded independently of $K$.
Put
$$
 D_1=H_L/H+wG'(w)/G(w),\qquad
 R_1=r\frac{H(L,x-1)G(ew)}{H(L,x)G(w)}.
$$
In particular $|D_1|\le .0001$ eventually. The finite difference
of $kF(U)$ toward the preceding clique row is bounded below by
$$
 m=(b-D_1)U+1.275(2b+1-2D_1)U^2-O(U/k).
$$
This follows by Taylor in $L$ at fixed $x$ using the bounds above,
including the crossing step. We have $0\le m\le1.553U$ eventually
since $1.533<b<1.535$ and $U\le .00298861$.
In the expression for $s^{-1}\log(v/q)$ of the separate curvature
proof (where $v$ denotes its split parameter), increasing the
degree payment from zero to $m$ adds at least
$$
 m-1.2 m^2-O(hU)\ge m-2.895U^2-O(hU).
$$
In fact at $h=R_0=0$ the increment is
$s^{-1}\log(1+s(1-e^{-m}))\ge m-(1+s)m^2/2$ by the quadratic
bounds on the exponential and logarithm. The mixed error follows
from the same smoothness calculation, since $R_0\le Ch$.

For the child payment (3) of the [powered recursion](../targets/sparse-frontier.md#the-powered-recursion)
take
$$
 J=D(eh)-3h^2+R_1U-.07U^2-O(hU+1/k),\qquad D(h)=h^\rho+4h^2.
$$
Indeed $U(k,yt)/U(k,t)$ increases with $y$ and has Lipschitz
constant below one on $[.15,1/e]$. Its a.e. derivative is bounded
by $(a+.0001+O(1/L))y^{a-1}(1+O(1/L))$ from (3) and monotonicity
of $G(w/y)$, using $G(w/y)\le G(w)$ for $y\le1$.
Here $1.68<a<1.7$ gives $1.701e^{-.68}<1$.
Thus for $1/2\le l\le1$ the child loses at most
$U((1-l)/e+Ch)$ relative to $R_1U$.
Completing the square costs $U^2/(2e^2)<.07U^2$.
On $l\ge1$ the same child loses at most $ChU$ while the earlier
pure correction loses at most $3h^2$. The $l<1/2$ comparison
is unchanged.

Inserting both payments, the quadratic coefficient is bounded above by
$$
 1.275(e-1-(2b+1)+.0002)+2.895+.07<-.025.
$$
The linear payment beyond $(e-1)U$ is exactly
$$
 (b-D_1+R_1-(e-1))U
 =\frac{U}{G(w)}\left[-wG'(w)+r\frac{H(L,x-1)}{H(L,x)}
                      (G(ew)-G(w))\right]                 \tag{4}
$$
by (2). When $w\to0$ this is
$(1-r(e-1)+o(1))KwU$ with $1-r(e-1)>.67$.
Here is an explicit check on the mixed constants when $w,U\to0$.
Differentiate the blue payment with respect to $m$. Its derivative
at zero is
$$
 \frac{e^{-R_0}(1-qe^{-R_0})^{s-1}}{v_0/q}
 =1-(C+(s-1)/B)h+o(h)
$$
because $R_0=Ch+o(h)$ and $v_0/q=1+o(h)$.
The derivative difference from the $h=R_0=0$ expression
changes by $O(hm)$ over $[0,m]$, by smoothness after cancelling
$h$ in the denominator. Thus the adverse mixed coefficient here
is at most $b(C+(s-1)/B)+o(1)<5.51$. For the child, use
$$
 j/t=l/e-Cw(1-l/e).
$$
For $l\ge1$ this is at least $1/e-CBw$. For $l\le1$ subtract
$(1+Cw)(1-l)/e$ from that same lower bound. The Lipschitz
constant on $[.15,1/e]$ is at most $ae^{1-a}+o(1)<.87$
as $w\to0$. Therefore the adverse mixed coefficient here is
at most $.87 CB+o(1)<1.63$, still with square cost below $.07U^2$.
The combined residual mixed term after (4) is at most $.45hU$,
paid by $3h^2+.025U^2$ since $.45^2<4\cdot3\cdot.025$.
If $w\to0$ with $U$ bounded below the original $O(hU)$ is
$o(U^2)$ instead. Along any subsequence
with $w$ bounded below, the entire discount cost is $O(U)=o(h^2)$.
Thus the cost $E_*$ of the powered recursion is at most
$O(1/k)$ uniformly by subsequences. The same induction
and Stirling comparison give the damped version of (1). Replacing
$U$ by $u$ costs $O(kwu)$ as claimed.

## A crossing through the first power correction

Let $T$ solve
$$
 F(u(k,T))+\left(\frac{k}{T+Ck}\right)^\rho=c\,k/T
                 \qquad (100k<T<S(k)).
$$
After multiplication by $T/k$ the left side is below $c$ near
$100k$ and exceeds it at $S(k)$. All crossings have $T/k\to\infty$.
There $(T/k)F(u)$ has logarithmic derivative $1+a+O(1/L+u)$
with respect to $T$, while the scaled power term and its derivative
are $O((k/T)^{\rho-1})$. Thus at every crossing the sum is
strictly increasing with slope bounded below in log coordinates,
and the crossing is unique. Derivative comparisons here can
equivalently be integrated by (3). Consequently
$$
 R(k,t)\le QB^k \qquad\text{for }t\ge T+2.7k
$$
eventually. Indeed for $t/T\to1$ the damping costs at most
$(10c+o(1))kw^2$ in log order, while $2.7k$ more in $t$ pays
at least $(2.7(a+1)c+o(1))kw^2$ by the logarithmic derivative.
We have $2.7(a+1)c+7>10c$ and $\log k=o(kw^2)$ there, since
$T=k^{1+a/(2(a+1))+o(1)}$ by (3). Further up, the scaled
discount increases at a fixed positive logarithmic rate, and
the relative damping is $O(w)$, while above $S$ use the initial
bound. Equivalently the damped equation gives a sufficient
crossing directly, since $kw^2\gg\log k$ in its vicinity.

For the leading constant, if $\log T/L\to\beta$, the uniform
law $N_z=rz+o(L)$ in probability for $0\le z\le L$ gives
$V_*/L\to(\beta-r)/(\sigma-r)$ by the boundary equation.
The law follows from the Poisson variance on a fixed fine mesh
and monotonicity, and the earlier exponential tail controls
the expectation. Thus with $\theta=a/(2(a+1))$,
$p_*=(1+\theta-r)/(\sigma-r)$,
$$
 T\sim\left(\frac{c A_0^a p_*^\nu}{.0029886}\right)^{1/(a+1)}
             k(k\log k)^\theta.
$$
The mixed error in the crossing has relative order $k/T$.
This is smaller than the retained relative power correction
of order $(k/T)^{\rho-1}$ and every fixed logarithmic correction.

# A uniform exponential saving up to the diagonal

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


The [varying-input proof](varying-start.md) improves both numerical claims and retains the sparse argument below.

16 December 2026 · Proof flow · Integer checker · [Replay](../../experiments/README.md)

For all sufficiently large integers $k$ and **all** integers $t\ge k$ the draft gives
$$
 \boxed{R(k,t)\le \binom{k+t-2}{k-1}\exp(-0.156785 k).}
$$
The calculation at equality separately gives
$$
 \limsup_{k\to\infty}k^{-1}\log R(k,k)\le 1.22950835229260,
 \qquad R(k,k)\le 3.41955^k\quad\text{eventually}.
$$
The diagonal log saving is $2\log2-1.22950835229260=0.1567860088\ldots$
per smaller target. Thus the uniform comparison gives up less than
$0.00000101$ in this coefficient. This compares two upper bounds and
does not say how large the optimal saving is.

This computer-assisted proof uses the [symmetric contraction](dense-contraction.md)
and the [powered excess estimate](powered-excess.md). The graph arguments
need independent review. There is no Lean verification or priority claim.

## The diagonal

Use the two-set score of [Chen, Fan and Wang](https://arxiv.org/abs/2612.04894)
and [Gu's change of weight and contraction](https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/cbbd4f87ad3630d1eeefce5c0a193b7f8664ca63/diagonal-ramsey/paper/diagonal_ramsey_bounds.tex).
We use the notation and graph implications in the [contraction proof](dense-contraction.md).
The checker re-establishes the global planes $I=(.6148,.6148)$,
$O=(1.06,.319905)$ and $P=(.72,.5235)$ in either color order. A plane
$(a,b)$ bounds the log order by $au+bv+o(N)$ for targets $u,v\le N$,
uniformly. A density plane requires a specified minimum red density.

Keeping $O$ fixed, increase the half-density calculation from 2,304 to
8,192 rows, with seed $.3456$, slope $.49$ and curvature $-.2$.
This gives the density plane $(.76130510307239,.46820324922021)$.
One color has density at least half, so the sum suffices on the diagonal.
The checker verifies $1.22950836<\log(3.41955)$, leaving room for the
uniform error. This is a numerical refinement of the contraction.

## Seven intervals away from equality

Write $\rho=k/t$ and $c=.156785$. On $[.01,1]$ the log binomial coefficient
is $tE(\rho)+O(\log k)$ uniformly, with
$E(\rho)=(1+\rho)\log(1+\rho)-\rho\log\rho$. We need a rate per $t$
strictly below $E(\rho)-c\rho$. By concavity it suffices to check
each affine bound at the two ends of its interval.

Orient each plane here as $at+bk$. Let $T_{r,s}(a,b)$ start a density
chain at $(a,b)$ with endpoint $x=ra$, seed $sx$, 64 rows, slope $.27$
and curvature zero. Write $(u,v)$ for its plane at density $1-x$.
Return $(u,\max(v,-\log x))$. Whenever the graph misses this density,
a blue neighborhood retains at least $x$ times the order minus one
and decreases the blue target. The second coefficient pays for each
step by the [degree argument](dense-contraction.md). Only one density
estimate is used at the end. For $D(a,b)$ set $x=.7a$ and use just the
initial unrestricted weight step at $1-x$ with tangent $x/2$, followed
by the same degree argument. Cutoffs and seeds are rounded down in
units of $10^{-14}$. Plane coefficients are rounded up.

Put $H=(.319905,1.06)$, $T=T_{.7,.5}$, and $A=T^4(H)$.
The last column rounds down the lower bound for the smaller endpoint gain.

| Interval for $\rho$ | Plane | Log saving per $k$ |
|---|---|---:|
| $[.010,.019]$ | $D^2(A)$ | .157412 |
| $[.019,.032]$ | $D(A)$ | .162855 |
| $[.032,.073]$ | $A$ | .162567 |
| $[.073,.198]$ | $T_{.65,.45}(T(H))$ | .156810 |
| $[.198,.406]$ | $T_{.75,.40}(H)$ | .156915 |
| $[.406,.633]$ | $H$ | .157077 |
| $[.633,.750]$ | $(.5235,.72)$ | .175442 |

## At and near equality

Write $m=(t+k)/2$, $y=(t-k)/(t+k)$, so $k=m(1-y)$ and $t=m(1+y)$.
The target per $m$ is the concave function
$$
 B(y)=2\log2-(1-y)\log(1-y)-(1+y)\log(1+y)-c(1-y).
$$
The entropy loss has second derivative $2/(1-y^2)$ and vanishing value
and derivative at zero. Integrating twice on $[0,y]$ gives
$$
 B(y)\ge 2\log2-\frac{y^2}{1-y^2}-c(1-y).
$$
The checker rounds the right side down using a strictly truncated
positive series for $\log2$. This gives a **strict** lower bound even
at zero. At $.001$ and at $1/7$ rounded up, this lower bound is at
least $1.2296$. Hence $I$ works on $[.001,1/7]$ by concavity.

Closer to equality, a fixed split at one half gives the worse of two
lines whose slopes are roughly $\pm .293$. The target increases initially
at rate $.156785$. Move the split with the imbalance to prevent the
steeper line from using up the margin.

On each interval starting at $y_0$ put $\delta=.37y_0$ rounded down.
At red density at least $.5-\delta$, use the chain from $O$ ending at
$x=.5+\delta$ with seed $.3456+y_0/5$. Otherwise apply the reversed
chain ending at $x=.5-\delta$ with seed $.3456-y_0/5$. Round $y_0/5$
down before adding or subtracting. Use the same slope and curvature as
at equality. The row counts are 8,192 at zero, 6,400 for positive
$y_0<.000015$, 4,608 from there up to $.00004$ exclusive and 2,304
afterwards. For resulting planes $(a,b)$ and $(u,v)$ check both
$$
 a(1-y)+b(1+y),\qquad u(1+y)+v(1-y)
$$
against the lower bound for $B$ at both endpoints. The checker requires
strict advance and covers $[0,.001]$ in 11 consecutive intervals.
Concavity of $B$ extends both comparisons throughout each interval.

There are finitely many strict endpoint comparisons, giving a fixed
positive margin on the compact range. Since $t\le100k$ there, the
uniform $o(t)$ and Stirling errors are absorbed for all sufficiently
large $k$.

## The sparse tail

For $100k<t\le k^4$ the [finite powered estimate](powered-excess.md)
and $\binom{t+k-2}{k-1}\ge t^{k-1}/(k-1)!$ give a log ratio at most
$k\log(1.2(1-1/e))+O(\log k)$. The coefficient is less than $-.27$.
For $t>k^4$ use the [small-row product comparison](powered-excess.md#the-uniform-consequence-and-choice-of-power),
which gives a ratio at most $2(k-1)(2/\log t)^{k-2}$ eventually.
This proves the uniform assertion without using an $o(t)$ error when
$t/k$ is unbounded. No effective threshold for $k$ is claimed.

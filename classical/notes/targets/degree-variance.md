# Tracking degrees with the posterior adjustment

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Ordinary degree finish](../lemmas/degree-finish.md) · [Profile](../lemmas/degree-profile.md) · [Information bound](triangle-endpoint.md#reporting-a-partner-label) · [Weighted clock](../lemmas/weighted-clock.md)

**Mathematical draft outside Lean.** Put $m=k-2$, $L=\log t$,
$\ell=\log L$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$,
$v_j=\log(j+1)/L$. Write $J_a(v)=0$ for $v\le a$ and
$J_a(v)=v-a+(1-v)\log((1-v)/(1-a))$ otherwise. With the
weighted-clock and earlier row estimates as inputs, for a
sufficiently small absolute $a_0>0$ and all sufficiently large $t$,
uniformly for $0\le m\le a_0\sqrt{t/L^3}$, we get
$$
 \boxed{\log R(k,t)\le b_m+\tfrac54 L J_{2/5}(v_m)+
 O\left(v_m\ell+L^8m^{15/2}/t^{7/2}\right).}                \tag{1}
$$
In particular the overhead on the ideal recurrence is
polylogarithmic through $m\le t^{2/5}\exp(O(\sqrt{L\ell}))$.
The earlier two transitions at $1/3$ and $3/7$ become a single
transition at $2/5$. The $7/15$ endpoint error is unchanged.

## Proof flow

At a clean graph report a random neighbor to the channel already
used to predict a vertex's adjacency profile. Its extra likelihood
cost is $O(L)$. By preparing this report on an arbitrary population
of bad centers we control the squared prediction error of their
neighborhoods outside an exceptional set of tiny mass. Use these
predictions to adjust weights during the final interval. Track each
vertex under the law tilted by its surviving mass, including lower
rounding. Allow the deletion rate to increase gently as the clock
runs down. This keeps the late fluctuations below the available
degree margin without charging a logarithmic budget for the rate
increase.

Use the [profile proof](../lemmas/degree-profile.md#local-scales)
with $H\ge L^{100}$, $p=H/t$, $A=t/H^2\ge C_0 L$,
$B=\min(A,\sqrt H/L^2)$, and replace its last interval by
$$
 U=\min\{H,\sqrt{B/p}\,L^{-10}\},\quad
 \sigma=L^{-5}\sqrt{U/H},\quad f=\tfrac12\log(H/U)+400\ell,
 \qquad q=(H-f)/t .
$$
Take $D\le H-f$. We will exclude a clean unswitched state of risk
at most $\rho_1$, $y_s\in[\sigma,4]$, $U-q\le u_s\le U$.
At this state use the last-interval option with successive
selection rates
$$
 Q=Q(u)=q(1+L^{-2}/u),\qquad u_{\rm next}=u-Q ,
$$
down to $L^9\le u\le L^9+1$. Trim at the current closed-degree
threshold $QN$, including at the terminal clock. No links are
taken on this branch. The information predictor and weighted
tests below use the current $Q$.

The permission to take this branch is included in the risk
experiment. The order reference remains $N_0e^{u-H}$. Its list
proof permits a predictable rate comparable to $p$ as in the
[ordinary finish](../lemmas/degree-finish.md#adding-the-option).
In detail the moving list references are $N_0e^{u-H}p^s$, the
factor $e^Q$ in the tangent bound is between one and two, and
all block sums are bounded with the same absolute constants
since $p/2\le Q\le2p$. Active ranks satisfy
$s|\log(p/Q)|\ll sL/H+sL^{-2}/u=o(1)$.
Also $\sum(Q-q)\ll L^{-2}\int_{L^9-1}^U dv/v=o(1)$.
Hence $q\alpha\le u-f+o(1)$ and $Q\alpha\le u-f+o(1)$
throughout. The weighted static tests and weight alarm apply
unchanged. Additional deterministic removals after a selection
are allowed restrictions.

## A report giving pointwise control outside a small set

At a clean state use mass law $\mu$, open adjacency $T$ divided
by $Q$, $d_j=\int T_j\le1$ and test error
$e\ll L/B+L^{3/2}/\sqrt u$. Let $P_j$ be the posterior predictor
of [the adjusted selection](cubic-selection.md#weighted-conventions-and-inherited-tests),
including the fallback if its mean is below $1-Ce$. Write
$\mathcal P h=h-\int h$, $U_j=\mathcal P P_j$ and
$r_j=\mathcal P(T_j-P_j)$, using the pivot as column variable.
In this section $U_j$ denotes a function, distinct from the
scalar interval length $U$. We claim
$$
 \left\|\int T(x,j)r_j\,d\mu(j)\right\|_2^2
       \ll e L/u                                           \tag{2}
$$
for all but $O(t^{-5})$ of the center mass.

To see this, let $\nu$ be $\mu$ conditioned on any subset of
mass at least $t^{-5}$. Call $j$ eligible when
$\int T(x,j)\,d\nu(x)\le2$. Ineligible mass is $O(t^{-40})$
by the weighted upper test. Refine the predictor of row $j$
by reporting success and $x$ with subprobability
$$
 \tfrac12\mathbf1_{\{j\ {\rm eligible}\}}T(x,j)\,d\nu(x).
$$
Otherwise report failure. Given the row this extra message is
independent of the old label. Its extra likelihood cost is
at most $\log(2t)$ relative to a fair bit and $\nu$. The
[energy estimate](triangle-endpoint.md#reporting-a-partner-label)
bounds the squared gain by $O(eL/u)$. This estimate holds
simultaneously for every such refinement of the fixed channel.

On success, condition on the reported center and old label.
The mean of $T_j$ minus its original posterior is the posterior
increment. Multiply by the success mass and average over the
old label. Conditional Jensen, using $\int T(x,j)\,d\mu(j)\le1$,
therefore gives
$$
 \int\left\|\int_{j\ {\rm eligible}}
     T(x,j)\mathcal P(T_j-P^{\rm raw}_j)\,d\mu(j)\right\|_2^2
     d\nu(x)\ll eL/u .
$$
Here $P^{\rm raw}_j$ averages the original unclipped posterior
over private labels given $j$. The ineligible rows cost
$O(t^{-38})$ in norm by $T\le t$. Clipping costs $O(t^{-19})$
in integrated row norm and fallback $O(t^{-4})$, by the
selection proof. Multiplying by $T\le t$ leaves a negligible
error even uniformly in the reported center. Taking the set
violating (2) with a sufficiently large constant proves the claim.

We also have
$$
 \left\|\int r_j\,d\mu(j)\right\|_2\ll t^{-4},              \tag{3}
$$
since the raw prediction preserves the column average exactly.
The first absolute row moments of $r_j$ are bounded. Outside
pair mass $O(t^{-5})$ we have
$$
 |\langle r_x,r_j\rangle|\ll e.                             \tag{4}
$$
Indeed $|w(x,j)-1|\ll e$ for $w=T^2$ and both degrees are
within $O(e)$ of one off this exception. Terms involving
$U_j$ have $\int|U_j|\ll e$ and $|U_j|\le2$. The weighted
upper test applied to the law proportional to $|U_j|+e$
bounds $\int T_x |U_j|$ by $O(e)$ except on $O(t^{-40})$
of the $x$ mass. The other mixed term is identical.
For a **one-sided upper bound** in (4) on rows of degrees
at least $1-Ce$, only $w\le1+e$ is needed, so exceptional
pair mass $O(t^{-40})$ suffices there. This stronger tail
will be used for a neighborhood restricted to ordinary rows.

## The weighted survival law

Call a vertex exceptional if it has closed fraction below
$Q(1-Ce)$, violates (2), or has more than $t^{-20}$ mass
of ordinary partners violating the one-sided estimate in (4).
Here ordinary partners are those with closed fraction at least
$Q(1-Ce)$, adjusting absolute constants for the negligible
self-atom. The exceptional mass is $O(t^{-5})$ by (2), the
two-sided degree test, and Markov on the sharper pair tail.
For the last two classes delete any survivors after the random
move. For the first class use the prescribed forced deletion.

Write $J_j$ for the closed mask as a function of the pivot and
$a_j=\int J_j$. Use the weighted-clock proposal on ordinary rows
$$
 g_j=(1-J_j)(1+Q U_j+c_j),\qquad
 c_j=(a_j-Q+Q\int J_jU_j)/(1-a_j).
$$
On low-degree rows use the virtual constant $g_j=1-Q$.
Let $G_j$ denote the realized multiplicative factor after
independent lower rounding, before upper clipping and additional
deletions. Thus $\mathbb E[G_j\mid\text{pivot}]=g_j$ and
$\mathbb E G_j=1-Q$. Virtual low-degree factors are left
constant. We have $0\le G_j\le1+O(Q)$, including at rounding.
For a set $S$ let $R_S$ be one minus the weighted average
of $G_j$ over $S$. Use $R_{\rm all}$ for the entire support
and $R_x$ for the closed neighborhood of $x$.

For any nonexceptional $x$, under the original law,
$$
 \begin{aligned}
 \mathbb E R_{\rm all}=\mathbb E R_x&=Q,\\
 \mathbb E(R_{\rm all}-Q)^2+\mathbb E(R_x-Q)^2
 &\ll Q^2 e L/u + Q^4+t^{-5}.                               \tag{5}
 \end{aligned}
$$
To check this, on ordinary rows use
$g_j-(1-Q)=-Q r_j+E_j$ with
$|E_j|\ll Q^2+QJ_j+\mathbf1_{i=j}+K_{\max}/N$ for pivot $i$
and mass ceiling $K_{\max}=\exp(d+10)$ of the weighted clock.
The average of $QJ_j$ on the full set is at most $Q^2$.
On the closed neighborhood it is $O(Q^2)$ except on pivot
mass $O(t^{-40})$ by the upper test there, since the relative
mass of that set is at least $Q/2\ge t^{-2}$. The omitted
low-degree rows have relative mass $O(t^{-5}/Q)$ even in
that neighborhood and $Q|r_j|\ll1$. Self-atoms and conditional
rounding variances are smaller than every inverse power of $t$
by the mass ceiling and order. The mean of $r_j$ on the open
neighborhood is exactly the vector in (2) divided by $d_x$.
These facts and (3) prove (5).

For the vertex $x$ use the **tilted** one-step law of density
$G_x/(1-Q)$ relative to the original move, stopping before a
selection that treats $x$ as exceptional. Its second moments
about $Q$ in (5) increase by at most a factor two. The required
one-sided mean estimate under this law is
$$
 \mathbb E_x[R_{\rm all}-R_x]\ll Q^2e+t^{-4}.               \tag{6}
$$
Indeed the mean equals the average covariance of $G_x$ with
$G_j$ on the closed neighborhood minus the analogous full
average, divided by $1-Q$. For distinct ordinary vertices
the covariance is
$$
 Q^2\langle r_x,r_j\rangle+
 O(Q^3(1+w(x,j))+K_{\max}/N).
$$
This is the signed pair expansion from
[compensated selection](cubic-selection.md#compensating-on-the-survivors).
The self-atom costs negligibly even with rounding. On the
neighborhood use the one-sided estimate (4), bounding the
exceptional partners by $O(t^{-20}/Q)$ of that neighborhood
times a constant for the actual covariance. For the full average
use (3), $|r_x|\ll t$, and $\int w(x,j)\,d\mu(j)\le1$.
Restoring the missing low-degree rows in the residual expression
costs $O(Q^2 t^{-4})$ by $|\langle r_x,r_j\rangle|\ll1+w(x,j)$.
Since $Q\ll e$ this proves (6).

## Finishing the clock

Use the [order and trim argument](../lemmas/degree-finish.md#order-and-deterministic-losses)
with $R_j=N_s\prod_{h<j}(1-Q_h)$, where $N_s$ is the initial
mass in this interval. Stop at an alarm, on order ratio
outside $[1/2,2]$, or if cumulative trim mass divided at each
removal by its reference exceeds $t^{-1}$. The center-dependent
removals, forced vertices and upper clipping cost $O(t^{-5})$
of the current mass on each move, including a move causing
an alarm. Since $\sum Q_h^2\ll pU=o(1)$, the reference agrees
with $N_s e^{u-u_s}$ to relative error $O(pU)$.
Thus $y\ge\sigma/3\gg t^{-.27}$ and $y\le9$ before stopping.
Given the pivot, the mean of $R_{\rm all}$ is $O(Q)$ in
absolute value by cleanliness and the bound on each allowed
adjustment. The chance $|R_{\rm all}|>C'Q$ for a sufficiently
large absolute constant is smaller than every inverse power
by independent rounding. The stopped sum of the centered
fractions has variance $O(pU)$, and the accumulated error of
the log expansion is $O(pU)$ off this negligible event.
The deterministic log losses until the stopping move are
$O(t^{-1})$, with negligible overshoot at a sequential trim.
Thus an order exit has probability $o(1)$.

Fix a vertex present at the change. Iterate the tilted law
until a stop, removal or exceptional designation. If $x$ is
upper clipped or forced out it makes no high-degree trim
charge. As in the ordinary proof, an upper bound for the log
change of its closed degree divided by total mass at random
deletion is
$$
 X=\frac{\widetilde R_{\rm all}-R_x}{1-Q}
       +C''(\widetilde R_{\rm all}-Q)^2,\qquad
 \widetilde R_{\rm all}=\min(R_{\rm all},C'Q)
$$
off the negligible truncation event. Use the tangent upper bound
for $\log(1-R_x)$ at $Q$, and the quadratic lower bound for
$\log(1-R_{\rm all})$ at the **same** point $Q$. Expanding at
zero and keeping an uncompensated $O(Q^2)$ would lose the
improvement. The tilted density is at most two at each step,
so the truncation probability stays negligible. Subsequent
deterministic removals only reduce the numerator and cost
$O(t^{-1})$ in the denominator over the entire run. By (5)–(6)
and the upper truncation,
$$
 \mathbb E_x X\ll Q^2 e+t^{-4},\quad
 \mathbb E_x X^2\ll Q^2e L/u+Q^4+t^{-5}.
$$
The centered increment is bounded above by $O(Q)$ since
$R_x\ge-O(Q)$ and the absolute conditional mean is $O(Q)$.

For a prefix ending with clock at least $v\ge L^9/2$, the total
upper bound on means and the sum of conditional variance bounds
are respectively
$$
 \begin{aligned}
 &O\big(p(UL/B+L^{3/2}\sqrt U)+t^{-3}\big)=o(1/(UL^2)),\\
 &O\big(p(L^3/B+L^{5/2}/\sqrt v)+p^3 U+t^{-4}\big)
                                =o(1/(v^2 L^6)).
 \end{aligned}
$$
Indeed sum by the deterministic clock values, using
$e(u)\ll L/B+L^{3/2}/\sqrt u$. The comparisons follow from
$$
 pU^2/B\le L^{-20},\quad pB^3\le B^2/H\le L^{-4},\quad
 p U^{3/2}\le (pB^3)^{1/4}L^{-15},\quad
 pU\le\sqrt{pB}\,L^{-10}.
$$
Here $v\le U$, and $U\le H\le\sqrt t$ makes the negligible
terms harmless.

For trim times with clock in $[v,2v]$, the ratio of the current
degree threshold to its initial upper bound at $q$ has log at
least $1/(3vL^2)$. A high-degree trim therefore requires a
centered partial sum exceeding $1/(4vL^2)$, apart from negligible
truncation probability. Use $\lambda=400vL^3$ up to the first
crossing or passage below $v$. Then $\lambda Q=o(1)$ and the
accumulated log moment cost is $o(1)$ by the variance bound
and $e^z\le1+z+2z^2$ for $z\le1$. The probability is at most
$\exp(-100L+o(1))$. A union over $O(L)$ dyadic choices covers
all times, including a trim in the terminal cleanup.

On a path where $x$ is trimmed after $j$ selections its current
mass divided by $R_j$ is exactly its initial mass divided by
$N_s$ times the product of the $j$ likelihood factors
$G_x/(1-Q)$. This is because it has neither been clipped nor
removed on that path. Thus its expected normalized trim charge
under the original law is its initial mass fraction times
its trim probability under the tilted law. Summing gives at
most $t^{-30}$ in expectation. The trim stop has probability
$o(1)$ by Markov. The initial future alarm risk is small, so
some path reaches the terminal clock clean with $y\ge\sigma/3$.
The [terminal contradiction](../lemmas/degree-finish.md#terminal-contradiction)
applies with the present $Q(u)$ and $Q\alpha\le u-f+o(1)$.
This excludes the hypothesized state at $u_s$.

## Consequences for the profile

Use [the small-order continuation](../lemmas/degree-profile.md#a-separate-bound-at-a-small-order-exit)
at all earlier exits with $\tau\le y<\sigma$. The estimate (3)
there remains valid with $I=L^{3/2}/\sqrt{BH}$. The new check is
$$
 UqHI\le L^{-17/2}\sqrt{pH}=L^{-17/2}/\sqrt A,\qquad
 Uq^2H\le pU/A .
$$
Hence $H y^2(1-X_2)\ll1$ as before. The same signed stopping
argument therefore gives the local cost
$\tfrac12\log(H/U)+O(\ell+X+F^{2/3}X^{1/3})$ with unchanged
$X,F$ from the profile proof.

For $H=H_j\asymp(j+1)L$ the new reserve is
$$
 \tfrac12\log(H/U)=
 \max\{0,(5v_j-2)/4,(5v_j-2)/8\}\,L+O(\ell)
 =\tfrac54(v_j-2/5)_+ L+O(\ell).
$$
Indeed substituting $B=A$ or $B=\sqrt H/L^2$ gives the two
nonconstant affine functions. With $C(v)=\tfrac54 J_{2/5}(v)$,
we have $C(v)+(1-v)C'(v)=\tfrac54(v-2/5)_+$.
This function $C$ is increasing, convex, and has bounded
derivative on $[0,1/2]$. Thus the [profile summation](../lemmas/degree-profile.md#stopping-and-summation)
applies without any change to the other terms, proving (1).
The argument does not reduce the information error in earlier
selections. Its remaining variance cost is the term proportional
to $pU^2/B$ in the final interval.

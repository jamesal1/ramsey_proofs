# Fixed-ratio bounds by tilting a two-set excess

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026. Mathematical draft and computer-assisted calculation. Proof flow · [Source and verifier](../../experiments/README.md).

The [subsequent refinement](refined-diagonal.md) uses this calculation
as its starting table and gives the smaller eventual base $3.43381$.

The proof gives $R(n,n)\le 3.4341^n$ for all sufficiently large $n$.
It also gives a [uniform exponential comparison](#a-uniform-consequence)
with the binomial bound and [individual rates](#certificate-and-comparisons)
for fixed ratios. Both the argument and the certificate warrant independent review.

## Scope and provenance

Use red for the target $t$ and blue for the target $k$. Write $\rho=k/t$.
An unconditional rate $G$ means $R(t,k)\le C\exp(tG(\rho))$ for a fixed
constant on the stated interval. A density rate $H_d$ gives the same forcing
threshold under the extra hypothesis that at least a fraction $d$ of
the unordered edges are red. Constants can depend on the finite derivation.
The roles of the colors may be exchanged.

The [sparse proof](powered-excess.md) uses the two-set argument of
[Gupta, Ndiaye, Norin and Wei, §2](https://arxiv.org/pdf/2407.19026#page=4).
Here the retained-set score, the use of preliminary blue choices and
the ratio recurrence come from [Chen, Fan and Wang, §2 and Lemmas 4–8](https://arxiv.org/pdf/2612.04894#page=2),
abbreviated CFW. We use a single change of the column distribution in
that score. It gives explicit costs via a tangent inequality instead of
checking a nonlinear inequality on a continuum of blue masses. At
one endpoint these are exactly the powered-excess costs. The calculation
starts from elementary binomial estimates. It uses no CFW data files
or numerical bounds as premises.

## A family of local estimates

Let $0<d<1$, $w>0$, $0<\lambda\le1$, $0<q_0<1$. Put $u=d+(1-d)\lambda$ and
$$
 D_d=u\log(u/d)+(1-u)\log((1-u)/(1-d)),
$$
taking $0\log0=0$. Choose any strict upper bounds
$$
 \begin{aligned}
 a&>-\log d+w\left[-\log(1-q_0)+q_0(1-\lambda)/\lambda\right],\\
 b&>-\log q_0-(1-\lambda)(1-q_0)+D_d/w .
 \end{aligned} \tag{1}
$$
At $\lambda=1$ these read $a>-\log d-w\log(1-q_0)$ and
$b>-\log q_0-(\log d)/w$. For $w\le1$ this is the
[powered split](powered-excess.md#a-two-set-inequality) with power
$1/w$, $x=d^{1/w}(1-q_0)$ and $y=d^{1/w}q_0$, allowing slack in $d$.

Here is the graph implication. Let $X,Y$ be disjoint nonempty sets
with red density between them at least $d_0$ for a suitable $d_0<d$.
Suppose $X\cup Y$ has no red $K_j$, $X$ has no blue $K_l$, and $Y$
has no blue $K_k$. Suppose every subset of $Y$ without a red $K_i$
has order at most $C\exp(ai+B k)$ for $1\le i\le j$. Then
$$
 |X|^w |Y|\le C'\exp(aj+B k+wb l). \tag{2}
$$
The constants $C',d_0$ can be chosen independently of the target sizes.

### The scalar inequality

Take $p<d$ close enough to $d$ and $0<\beta<1$ close enough to 1.
By strictness (1) still holds with $-\log p/\beta$ replacing $-\log d$
and $D_p/\beta$ replacing $D_d$. Put $\mu=e^{-b}$. For $0<q\le\mu$ define
$$
 A_p(q)=\frac{1-q}{q}\left(a+\frac{\log p}{\beta}+w\log(1-q)\right).
$$
Then
$$
 \lambda A_p(q)>w\log(\mu/q)+D_p/\beta. \tag{3}
$$
In fact with $z=q/(1-q)$ it suffices to bound
$$
 w\log(1+z)+\frac{z}{\lambda}
       \left[w\log\frac{\mu(1+z)}z +D_p/\beta\right]
$$
by $a+(\log p)/\beta$. If $b$ is set at its lower threshold
with $D_p/\beta$, the derivative vanishes at $z_0=q_0/(1-q_0)$
and the second derivative is $-w(1+\lambda z)/(\lambda z(1+z)^2)$.
The value at $z_0$ is the bracketed expression in the first line
of (1) times $w$. Increasing $b$ decreases the function pointwise.
In particular $a+(\log p)/\beta+w\log(1-\mu)>0$.

For a short proof using CFW directly, apply the variational lower bound
for a two-point log moment generating function with tilted probability
$p+(1-p)\lambda$. Jensen's inequality gives
$$
 \log\!\left(p e^{\beta A}+(1-p)e^{-\beta p A/(1-p)}\right)
 \ge\beta\lambda A-D_p .
$$
Thus (3) verifies both scalar conditions of CFW Claim 2.1 with
$x=e^{-a}$. We give the direct argument next to make clear what is
being used about the graph.

### The retained sets and the tilt

Choose constants $p<c<d_0<d$. For a large fixed $\tau$ take
$\xi=1-w/\tau$, $\zeta=1-1/(\beta\tau)$, both in $(0,1)$.
For the red incidence matrix $h$ of a pair $X,Y$ define
$$
 K=\max_{\alpha,\nu}
 \sum_{i\in X,y\in Y}\alpha_i^\xi\nu_y^\zeta(h_{iy}-c),\qquad
 \Phi=|Y|^{1-1/\beta}K_+^\tau ,
$$
where $\alpha,\nu$ are probability vectors. Empty pairs have score zero.
Hölder gives $\Phi\le |X|^w |Y|$ and at density at least $d_0$ uniform
weights give $\Phi\ge(d_0-c)^\tau |X|^w|Y|$.

Replace the pair by a subpair maximizing the score, assumed positive.
Drop zero-weight rows. All column weights are positive since dropping
a zero-weight column would strictly increase the score.
For maximizing weights let $W_{iy}=\alpha_i^\xi\nu_y^\zeta(h_{iy}-c)/K$.
Its row and column sums equal $\alpha$ and $\nu$, respectively, by
differentiation on the two simplices. These entries may be signed.
For subsets $U,V$ of masses $u,m>0$, renormalizing the weights gives
$$
 \frac{\Phi(U,V)}{\Phi(X,Y)}
 \ge u^w m^{1/\beta}
     \left(\frac{W(U,V)_+}{um}\right)^\tau .
$$
We used $(|V|/|Y|)^{1-1/\beta}\ge1$. Taking all rows and retaining
that factor shows $m\le(|V|/|Y|)^{1-\beta}$. Applying this to the
complement of each column gives $\nu_y\ge(1-\beta)/|Y|$.
The probability law proportional to $\nu_y^\zeta$ is within $o(1)$
in total variation of $\nu$, uniformly in the sizes. Indeed the
normalization of $(|Y|\nu_y)^\zeta$ under the uniform measure is at most
one, and the positive part of $(|Y|\nu_y)^\zeta-|Y|\nu_y$ is uniformly
$o(1)$ on $[1-\beta,\infty)$. The positive row sums therefore imply
$\nu(N_R(v)\cap Y)\ge p$ for every retained row $v$ when $\tau$ is large.
Also, writing $M=|Y|$ and $R_v=\sum_y |W_{vy}|$, we have
$\alpha_v\le R_v\le \alpha_v^\xi (M/\Phi)^{1/\tau}$.
Thus $R_v\le(M/\Phi)^{1/w}$.

Suppose $\Phi\ge M\tau^{3w}$. Choose a row $v$, write
$U=X\cap N_R(v)$, $C_v=X\cap N_B(v)$, $V=Y\cap N_R(v)$,
$u=\alpha(U)$, $q=\alpha(C_v)$ and $m=\nu(V)\ge p$.
We claim one can keep either $(U,V)$ with score fraction at least
$e^{-a}$ or $(C_v,Y)$ with fraction at least $e^{-wb}$.
If both fail, the row restriction gives $q<\mu$ and
$u=1-q+O(\tau^{-3})$. Failure on red and the column sums give
$$
 \frac{W(C_v,V)}m-q
 \ge u\left[1-\exp\left(-\frac{a+w\log u+(\log m)/\beta}{\tau}\right)\right]
       -\tau^{-3}/p .
$$
This is strictly positive and at least
$((1-q)(a+w\log(1-q)+(\log p)/\beta)-O(1/\tau))/\tau$ uniformly.
In particular $q>0$, $m<1$.

On the blue child use the normalized rows on $C_v$ and columns
$\nu_y r_y$ where $r_y=1-\lambda+\lambda{\bf1}_{y\in V}/m$.
Set $s=W(C_v,V)/(qm)-1$. The resulting lower bound for the score
fraction is $q^w$ times the positive part to power $\tau$ of
$$
 \sum_y\nu_y r_y^\zeta
    +ms\left[(1-\lambda+\lambda/m)^\zeta-(1-\lambda)^\zeta\right].
$$
By the exponential tangent the first term is at least
$1-D_m/(\beta\tau)\ge1-D_p/(\beta\tau)$. Here $D_m$ denotes the same
two-point divergence with $d=m$. It is decreasing in $m$, for example
by data processing under changing a failure to a success independently
with probability $(m-p)/(1-p)$ in both laws. The coefficient of $s$
is $\lambda+o(1)$ uniformly since $m\ge p$.

If there were failures along $\tau\to\infty$, pass to a subsequence
with $q\to q_*\in[0,\mu]$. For $q_*>0$, failure on blue bounds the
last display by $(\mu/q)^{w/\tau}$. Subtract 1, multiply by $\tau$
and take the limit to contradict (3). For $q_*=0$ the lower bound
after this rescaling is at least a positive constant times $1/q$ minus
a constant. The upper bound is at most
$w\log(\mu/q)(\mu/q)^{w/\tau}=o(1/q)$. This proves the claim for all
sufficiently large fixed $\tau$.

Iterate on maximizing subpairs. A red step lowers $j$ by one and
a blue step lowers $l$ by one. If initially $\Phi$ exceeds
$\tau^{3w}C\exp(aj+B k+wb l)$, the same strict inequality with the
new parameters persists. In particular the score always exceeds
$\tau^{3w}$ times the current second-set order. No step can reach
$j=1$ or $l=1$ with positive score. This proves (2).

## The rate calculation

We describe the precise operations that turn local estimates into a
finite proof. Write $G$ for the previous unconditional bounds, with
affine pieces on closed cells. Both one-sided limits are valid at a knot.
The initial bounds are tangents to
$E(\rho)=\log(1+\rho)+\rho\log(1+1/\rho)$ from the binomial estimate.

For each density estimate on a cell $[l,r]$, choose $a,b,w$ as above and
an upper bound $B$ on
$$
 \sup_{\sigma\ge l}\frac{G(\sigma)-a}{\sigma}.
$$
Checking both ends of all remaining cells suffices since the ratio is
monotone on each affine piece. Beyond the grid use the last entropy
tangent $A_*+B_*\sigma$, taking $B_*+\max(0,(A_*-a)/\sigma_*)$ as
a bound there. For a starting ratio $\rho$ in the cell and $i\le t$,
$k/i\ge l$. Thus $C\exp(ai+B k)$ is available in (2).

At red density at least $d$ there are disjoint sets $X,Y$ both of
order at least a constant times the original order $n$ with every
$x\in X$ having at least $d_0|Y|$ red neighbors in $Y$. Indeed take
a balanced cut of red density at least $d$ by averaging, then retain
the high-degree rows. We can apply (2) immediately with $j=t,l_{\rm blue}=k$.
This gives the density rate
$$
 H_d(\rho)=\frac{a+B\rho+w b\rho}{1+w}. \tag{4}
$$

Alternatively we can spend part of the blue target in $X$ before using
(2). Suppose a decreasing chain of cells from $\rho$ to a knot
$\theta$ carries previously proved red density bounds $h_i$ at
thresholds $d_i$. Give each interval cost per unit length
$s_i>-\log(1-d_i)$. Denote the integrated cost from $\rho$ down to
$z$ by $D_\rho(z)$. We obtain the upper rate
$$
 \max\left\{
 \max_{\theta\le z\le\rho}(h_i(z)+D_\rho(z)),\quad
 \frac{a+B\rho+w(b\theta+D_\rho(\theta))}{1+w}
 \right\}. \tag{5}
$$
At a knot include all applicable interval values. To see this, assume
avoidance and start with $n$ larger than a suitable constant times
the resulting exponential. At each remaining blue target $j>\lceil t\theta\rceil$
put $z=j/t$. The current first set is large enough for $h_i(z)$.
It cannot have a red $K_t$ or blue $K_j$ because all earlier blue
choices extend the latter. Its red density is therefore less than $d_i$.
A vertex with at least an $e^{-s_i}$ fraction of the set as blue
neighbors exists by averaging, absorbing the loss of one vertex in
the strict slack of $s_i$. Keep those neighbors and decrease $j$.
The sum of costs differs from $tD_\rho(z)$ by at most a constant for
the finite chain, since the number of steps in each interval differs
from its length times $t$ by at most two. This proves the required
size inequalities inductively after enlarging the initial constant.
All rows still have their original red degree into $Y$. At the end
(2) with blue target $\lceil t\theta\rceil$ gives the second expression
in (5). The argument requires only multiplicative constants, even at
equality in the displayed rate comparisons.

For clarity, in the implementation a chain starts at the **right**
endpoint $r$ of a cell and runs to $\theta\le l$. Define $P$ as the
first maximum of (5) there and $D=D_r(\theta)$. Let $s$ be the cost
of the starting cell. For a variable start $\rho\in[l,r]$, the peak
is bounded by $P-s(r-\rho)$, since $D_\rho(z)=D_r(z)-s(r-\rho)$
for every remaining $z$. The full loss is $D-s(r-\rho)$. At fixed
start, all the interior maxima occur at endpoints. At variable start,
the maximum of the two affine upper estimates is convex and is bounded
by the chord joining its endpoint values. This justifies the two numbers
stored for each density record, including the left endpoint when there
are no preliminary choices there.

Finally for any $d$ we may take the chord over the cell of
$$
 \max\{H_d(\rho),\ \rho H_{1-d}(1/\rho)\}. \tag{6}
$$
Every coloring meets at least one threshold. The reversed expression
is affine whenever the reciprocal cell has an affine bound. At $\rho=1$
we may also use $H_{1/2}(1)$ alone by swapping the colors. This last
estimate is a point bound and is never used as a bound on an interval.
The calculations use earlier stages only, so all multiplicative
constants can be chosen successively. The finite grid specifies a proof for every ratio in its range.

## Certificate and comparisons

The integer replay
gives the upper exponent $1.2337523170$ per diagonal target. It verifies
the strict inequality with $\log(3.4341)$ by a rational logarithm bound.
Thus $R(n,n)\le C\exp(1.2337523170\, n)$ and eventually
$$
 \boxed{R(n,n)\le 3.4341^n.}
$$
The displayed base before rounding and absorbing constants is about
$3.43409118945$. The comparison is with the $3.4451$ in
[CFW, Theorem 1](https://arxiv.org/abs/2612.04894).
No claim about priority or an exhaustive comparison with other work is made.

Below are upper rates for fixed ratios. The last column is a lower
bound on the asymptotic logarithmic saving per **smaller** target,
relative to $\binom{k+t-2}{k-1}$. Rates have been rounded up and
savings down. Each row has the form $R(t,k)\le C\exp(tG)$.

| $k/t$ | $G$ | $(E(\rho)-G)/\rho$ at least |
|---:|---:|---:|
| $1/50$ | 0.09178732 | 0.3325 |
| $1/20$ | 0.18726725 | 0.2749 |
| $1/10$ | 0.30864447 | 0.2645 |
| $1/5$ | 0.48568334 | 0.2749 |
| $1/4$ | 0.55845814 | 0.2681 |
| $1/3$ | 0.66591675 | 0.2515 |
| $2/5$ | 0.74407066 | 0.2337 |
| $1/2$ | 0.84897591 | 0.2115 |
| $3/5$ | 0.94185608 | 0.1944 |
| $2/3$ | 0.99846287 | 0.1848 |
| $3/4$ | 1.06391907 | 0.1748 |
| $4/5$ | 1.10096959 | 0.1694 |
| $9/10$ | 1.17014490 | 0.1602 |
| $1$ | 1.23375232 | 0.1525 |

These point bounds apply to exact ratios. Changing one target by a bounded
amount for rounding also preserves the asymptotic rates by monotonicity,
using the next larger integer multiple of the rational target pair.

The run starts from binomial tangents, with 600 ratio subdivisions below
one, their reciprocals above one, and 1,000 density subdivisions. There
are 28 stages, 774,296 tilted estimates, 31,247 powered estimates, 23,656,345
preliminary intervals and 15,217 complementary splits in the replay.
The proof archive
contains the choices. The verifier needs no search or floating-point
assumptions to check them. The [reproduction notes](../../experiments/README.md)
describe the arithmetic, exact file format and the search diagnostics.

### Which part helped

On a separate common grid with 400 ratio subdivisions, 500 density
subdivisions, resolution 18 and 33 rounds, using only the powered
endpoint with preliminary choices gave a diagonal base near 3.95237.
Allowing interior tilts alone gave 3.43691013. The union gave the
same diagonal output to the last stored digit. At $k/t=1/50$ the
last-stage rates were 0.0984391401, 0.0929896500 and 0.0923190896
respectively. The interior tilts and blue choices are important
on the diagonal. There is no evidence here of an extra diagonal gain
from adding the powered endpoint to the interior tilts. These are
diagnostics of the search method. All theorem claims above use the
separate 600-grid replay.

## A uniform consequence

For all $t\ge k$ as $k\to\infty$ the calculation gives
$$
 \boxed{\displaystyle
 R(t,k)\le \binom{t+k-2}{k-1}\exp(-0.15234 k+O(\log k)).}
$$
On $[1/100,1]$ check the difference between the binomial rate and
the candidate chord, divided by $\rho$, at both endpoints of each
cell. If a stage gives at least $c$ at both ends, then
$E(\rho)-G(\rho)-c\rho$ is nonnegative throughout that cell by
concavity. The verifier takes the best such minimum per cell, then
the worst over cells. The lower bound is $0.15234346$, with limiting
cell $[598/600,599/600]$. Stirling's formula costs $O(\log k)$
uniformly on this interval.

For $100k<t\le k^4$ the [finite powered bound](powered-excess.md)
and $\binom{t+k-2}{k-1}\ge t^{k-1}/(k-1)!$ give a log ratio at most
$k(\log(1-1/e)+\log(1.2))+O(\log k)$, which suffices.
For $t>k^4$ use the small-row product as in
[the sparse comparison](powered-excess.md#the-uniform-consequence-and-choice-of-power).
In that last range the result is much stronger. No estimate of the
finite threshold for the new diagonal claim is intended.

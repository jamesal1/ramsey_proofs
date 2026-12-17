# Testing the upper estimates on ordered projective graphs

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, outside Lean. [Projective lower bounds](../targets/growing-flags.md) · [Common quotient](intermediate-refresh.md) · [Moving profile](moving-profile.md) · [Deficit entropy](../targets/degree-extend.md)

**Result.** In growing dimension the iid ordered constructions
have very small centered residuals, including after the reverse
incidence veto. On lists of length $N=Q^{d+o(d)}$ with field
order $Q$, even the actual tilted degree costs are $N^{-\Omega(1)}$
on every clean bounded-weight restriction of mass at least $N^{.51}$,
under the scale conditions below. The rates of the known lower
witnesses are too high to start the upper argument.

At $k=t^{\beta+o(1)}$, $0<\beta\le .47$, one can thin the lists
to the right rate. We separate two cases.

* Within $(1+o(1))k$ of ideal log order along a sequence, an example passes the initial
  clique caps, degree and density tests and both atom tests with
  those tiny residuals. Its independence number exceeds the budget
  by a factor $\Omega(\log\log t)$.
* At ideal log order even arbitrary edge deletions from an iid list
  cannot satisfy both the lower density tests and the **light**
  atom test, with high probability. These tests alone force a loss
  of at least $(1-o(1))k$ in log order in this model. A thinned
  example still passes the initial clique caps and ordinary diffuse
  tests there.

These are tests of upper proof inputs. The stronger independence
obstruction for these constructions already appears in the
[nested subspace argument](growing-flag-obstruction.md).

## Proof flow

First compute the population degree and codegree on edges, separating
the three possible insertion positions. Then bound the centered
matrix in operator norm by cutting the order into rectangles. This
controls every posterior channel, even after adaptive restrictions,
and bounds degree fluctuations directly before the covariance
expansion. Finally compare rates and check the initial link caps
and the two different atom cutoffs separately.

## The ordered rule and the triangle sign

Write $M=1+Q+\dots+Q^d$ and let $R,S,V$ be the same sums ending
at $d-1,d-2,d-3$ respectively. Assume $d\ge3$. Sample independent
uniform flags $(a_i,H_i)$ of the specified type. Use either rule
from the [construction](growing-flag-obstruction.md).

* For nonincident flags, $a_i\notin H_i$, join $i<j$ when
  $a_i\in H_j$. Then $k=d+2$.
* For incident flags, $a_i\in H_i$, require $a_i\in H_j$ and
  $a_j\notin H_i$. Then $k=d+1$.

Let $\pi$ be the probability of adjacency to a fixed flag, in either
orientation, and let $c_2$ be the probability that a fresh flag is
adjacent to both ends of a fixed edge. The following answers for
$c_2$ are independent of the insertion position.

| Rule | $\pi$ | $c_2$ |
|---|---|---|
| Nonincident | $R/M$ | $S/M$ |
| Incident | $Q^d S/(MR)$ | $Q^{d-1}(Q-1)V/(MR)$ |

Indeed let the endpoints be $(a,H),(b,G)$ in order. For the
nonincident rule they have distinct points and distinct forms.
An outside insertion uses the intersection count or its dual.
In the middle the new hyperplane contains $a$ and differs from
$G$, then the new point lies in $G$ outside that hyperplane.
This gives $(R-1)(R-S)/(M(M-R))=S/M$.

For the incident rule the degree numerator is $(R-1)(R-S)$.
An earlier insertion takes a point in $H\cap G$ other than
$a$, then a hyperplane through it missing both $a,b$. This point
lies outside their line since $b\notin H$. The count is
$(S-1)(R-2S+V)$. The later count agrees by duality and order
reversal. In the middle the point lies in $G\setminus H$ outside
the line $ab$, then the hyperplane contains this point and $a$
but misses $b$. This gives $(R-S-Q)(S-V)$, the same count.

In particular the population triangle excess $c_2/\pi^2-1$ is
strictly negative for both rules. For the first it equals
$-Q^{d-1}/R^2$. For the second, writing $z=Q^{1-d}$,
$$
 \frac{c_2}{\pi^2}=
 \frac{(1-Qz)(1-z/Q)(1-z/Q^2)}{(1-z)^2}<1.
$$
Independent edge retention with probability $\theta$ multiplies
$\pi,c_2$ by $\theta,\theta^2$. The sign concerns the population.
Sampling errors can be larger than this difference.

## Operator estimate on the actual lists

Assume $d\to\infty$, $Q\le t^{O(1)}$, $\log N\le t^{O(1)}$,
$t=N^{o(1)}$ and $\log M\sim\log N$. With high probability the
open adjacency matrix $A$ after independent retention satisfies
$$
 \|A-\theta\pi\mathbf1\mathbf1^\top\|_{\rm op}
 \le t^{O(1)}\sqrt{N(1+N/M)}=N^{1/2+o(1)} .                \tag{1}
$$
The stronger first expression matters for the light test.
For the nonincident rule without thinning there is also a
deterministic estimate. With both multiplicities at most $m_0$,
replace the right side by $O(1+m_0 Q^{(d-1)/2}\log(2N))$.
Indeed the centered incidence matrix on the two projective spaces
has norm $Q^{(d-1)/2}$ by the incidence identity. Taking a rectangle
of the list repeats either side at cost at most $\sqrt{m_0}$ each.
Bisect the order recursively. At each level use the rectangles
from the left half to the right half of each current interval.
Their row sets and column sets are disjoint at that level, so only
the maximum norm enters. Sum levels and add the transpose and
diagonal correction.

Here is a proof of (1) for both iid models. On one such rectangle
condition on all flags on the left. The centered columns $v$ on the
right are independent. If two left flags have distinct points and
distinct forms, the off-diagonal entry of $\mathbb E vv^\top$ is
$O(Q^{O(1)}/M)$. For the nonincident rule this follows from
$S/M-(R/M)^2$. For the incident rule the new hyperplane must
contain both left points, of probability $S/M$. Except when it
lies in the pencil spanned by the two left forms, the fraction
of its points missing both left forms is $(R-2S+V)/R$.
The pencil costs at most $(Q+1)/M$ in absolute probability.
Thus the joint probability differs from $\pi^2$ by
$O(Q^{O(1)}/M)$, by substitution. Retention only multiplies
the covariance by $\theta^2$.

With high probability all point and form multiplicities are
$O(N/M+\log N)$ by binomial tails. Hence on left samples satisfying
this bound the maximum absolute row sum gives
$\|\mathbb E vv^\top\|\le B=t^{O(1)}(1+N/M)$. This conditioning
uses only the left sample of the rectangle.

For completeness, $\|\sum vv^\top\|\le O(N(B+\log N))$ except
with conditional probability $N^{-5}$. To see this, put
$P=vv^\top/N$, so $0\le P\le I$. For fixed symmetric $D$,
$f(s)=\operatorname{tr}\exp(D+sP)$ has
$f'(s)=\operatorname{tr}(P e^{D+sP})$ and $f''(s)\le f'(s)$.
Indeed in an eigenbasis with eigenvalues $\lambda_i$ of $D+sP$
the second derivative sums
$|P_{ij}|^2\int_0^1 e^{r\lambda_i+(1-r)\lambda_j}\,dr$,
by differentiating the exponential series. Convexity upper bounds
this by $\operatorname{tr}(P^2 e^{D+sP})$. Therefore
$f(1)\le f(0)+(\exp(1)-1) f'(0)$. Adding columns successively
bounds the expected trace exponential by $N\exp(2B)$.
Markov gives the claim. Union over fewer than $N$ rectangles
and sum levels as above to obtain (1).

## Residuals and the tilted degree cost

These estimates hold deterministically on (1). Take any weighted
restriction of mass $W\ge N^{.51}$ with weights in $[1/2,2]$,
law $\mu$, and rate $t^{-O(1)}\le q=o(1)$. Set
$T=A/q$, $c=\theta\pi/q$, and use $L^2(\mu)$ operators. Then
$$
 \|T-c\|_{\rm op}\le N^{1/2+o(1)}/W=:\lambda
$$
by multiplying the centered matrix on both sides by the square
root of the diagonal law. Here and below $c$ in a kernel denotes
the constant kernel. Let $u\le\log W+o(\log N)$, as at the matching
clock, and take **any** channel of cost at most $h=u/100$,
including the channels in the [triangle](../targets/triangle-endpoint.md)
and [deficit](../targets/degree-extend.md) proofs. If
$S(z|x)\le e^h\rho(z)$ and $\nu_z$ is the posterior on rows,
$$
 \mathbb E_z\|\nu_z/\mu\|_2^2
 \le\mathbb E_z\|\nu_z/\mu\|_\infty
 =\sum_z\max_x S(z|x)\le e^h .
$$
Conditioning the prior on mass $\ge t^{-5}$ loses only $t^5$.
Consequently the integrated squared distance of the posterior
profiles from $c$ is at most
$$
 t^5\lambda^2 e^h\le N^{1+o(1)}W^{-1.99}\le N^{-.0149+o(1)}. \tag{2}
$$

Clip profiles at the prescribed threshold, average over the
private label at each row, and center in the column to obtain
$U_x$. Comparison to the clipped constant $c$, Jensen and
orthogonal projection preserve (2), and fallback to a constant
only lowers this centered energy. Use the unconditioned prior for
the predictor in the selection rule. Write
$r_x=\mathcal P T_x-U_x$ with $\mathcal P$ denoting column
centering. The residual operator has norm at most
$\lambda+\|U\|_{\rm HS}$, since column centering removes $c$.
For $K(x,j)=\langle r_x,r_j\rangle$ and $M_x=\int T(x,j)r_j\,d\mu(j)$
we get
$$
 \sup_x\left(\|M_x\|_2+\int T(x,j)|K(x,j)|\,d\mu(j)\right)
 \le N^{-.007+o(1)} .                                      \tag{3}
$$
Indeed apply the residual operator or its adjoint to $r_x$ or
$T_x$, whose norms are $t^{O(1)}$, and use Cauchy-Schwarz.
In particular this bounds the signed survival bias in absolute
value as well as the positive edge contribution.

Even the error of the usual covariance expansion can be avoided.
At a clean state use the [weighted proposal](weighted-clock.md)
and the [tilted law](../targets/degree-variance.md#the-weighted-survival-law).
Let $R_S$ be one minus the average multiplicative factor on the
whole set or any closed neighborhood of mass fraction at least
$q/2$. As in that calculation take virtual constant factors on
low-degree rows, include independent lower rounding and evaluate
before clipping or further removals. Then
$$
 \mathbb E(R_S-q)^2\le N^{-.014+o(1)},\quad
 \mathbb E_x(R_S-q)^2\le N^{-.014+o(1)},\quad
 |\mathbb E_x(R_S-q)|\le N^{-.007+o(1)}                    \tag{4}
$$
for any ordinary survival tilt. Indeed on the ordinary rows the
conditional proposal is $(1-J_j)(1+c_j+qU_j)$ with $J_j$
the closed mask and $c_j=O(q)$. The average of the last term
$q(1-J_j)U_j$ has squared norm at most $t^{O(1)}\|U\|_{\rm HS}^2$
by Jensen. For $(1-J_j)(1+c_j)$ subtract its mean in the pivot.
This uses the centered adjacency operator with row coefficients
of $L^2$ norm $t^{O(1)}$, so the resulting norm is at most
$t^{O(1)}(\lambda+1/W)$ including the diagonal. The combined
proposal has the required mean. Conditional rounding variance is
$O(1/(qW))$ by independence. The tilt has density at most two,
which proves (4). Thus even summing polynomially many such
one-step bounds costs less than any inverse power of $t$.
This statement stops at the size cutoff and concerns the random
part of a step. It gives no control of the late small orders or
of the total deterministic trim.

## Rates on the actual lower witnesses

Write $L=\log t$. Compare the mean density to an initial upper
rate $p=H/t$, $H=\log N+O(L)$, using $H\sim\log N$. Both iid
rules have degree fraction $(1+o(1))\pi$ simultaneously at all
vertices by conditioning on the root and using binomial tails.

* At $k=t^{\beta+o(1)}$, $0<\beta<1/2$, use the
  [polynomial nonincident construction](../targets/growing-flags.md#approaching-the-construction-ceiling)
  with $Q\asymp t/(kL\log L)$, $d=k-2$,
  $\log N\sim d\log Q$. Then $\pi/p\asymp_\beta\log L$.
* On the [common quotient rows](intermediate-refresh.md#revised-refresh)
  take $k\to\infty$, $k\le\sqrt L$, $d=k-1$,
  $Q\asymp t/(k^2 L\log L\,w^{20})$ with $w$ as there.
  Here $\pi/p\asymp k\log L\,w^{20}$. The slowly diverging
  auxiliary factor belongs to the explicit sequence proof.
  These rows have $H\ll L^{3/2}$ up to a constant and use
  the [short terminal argument](constant-profile.md), outside
  the long degree clock.

In both cases the ambient hypotheses for (1) hold. The high
probability estimates can coexist with the corresponding
independence conclusions of the lower drafts. The actual rates
violate cleanliness. In fact (1) gives mean edge fraction
$\theta\pi+O(N^{1/2+o(1)}/W)$ on every restriction of mass $W$.
Thus for the original unthinned lists even arbitrary trimming to
a clean graph at rate $(1+o(1))p$ leaves at most $N^{1/2+o(1)}$
mass. The calculation with the natural density in (2)–(4)
does not put these hosts on the upper proof's clock.

## Two normalized examples

Fix $k=t^{\beta+o(1)}$ with $0<\beta\le .47$ and put
$d=k-2$. Use iid nonincident flags over a dyadic field of order
$$
 \frac{t}{8kL}\le Q\le\frac{t}{4kL}.
$$
Compare $H_-=d\log Q-L$ and $H_+=b_{k-3}$, where $b_0=L$ and
$b_{i+1}=b_i+L-\log b_i$. For either value of $H$ let
$$
 D=H-L^2,\quad N=\lceil te^H/D\rceil,\quad
 p=H/t,\qquad \theta\pi=(H-2L^2)/t.
$$
Thus $H\sim(1-\beta)kL$, $0<\theta<1$, and both orders are
$Q^{d+o(d)}$. In both examples take initial rates
$q=(H-O(L\log L))/t$ with $q\le p$, as in the preliminary clock
or the constant-reserve start. The same checks allow an extra
$O(1/t)$ upward margin. Use the [shared tests](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm)
with the long ranks of the [degree profile](degree-profile.md#local-scales)
and [constant reserve](constant-profile.md#a-constant-price-for-the-larger-initial-rows).
Their largest initial rank $\bar s\asymp\min(t/H^2,\sqrt H/L^2)$
gives $e=1000L/\bar s=o(1)$, $L^2/H=o(e)$ and
$\bar s^2L=O(k/L^2)$.

**Initial caps.** With high probability for every clique of
size $s\ge1$ with $2sL\le H$ its common neighborhood has order
at most $e^H p^{s-1}$. The points and the forms of the roots
are each linearly independent by triangular evaluation.
For an insertion after $a$ roots, first sample an independent
point and form. Vanishing on the earlier points and membership
in the later hyperplanes have joint probability at most
$Q^{-a}Q^{-(s-a)}$. Conditioning the new pair to be nonincident
costs at most $(1-\pi)^{-1}$. After thinning, any fresh position
therefore has success probability at most
$$
 (\theta/Q)^s/(1-\pi)
 \le p^s(1-2L^2/H)^s(1+O(1/Q+s/M))
 \le p^s(1-3L^2/(2H)).
$$
Here $Q\pi=1-1/M$ and $1/Q=o(L^2/H)$. Conditional on the roots
the trials are independent. The stated cap is
$Np^s(1-L^2/H+O(1/N))$ and $Np^s\ge\exp(H/2)$, so the binomial
tails pay the union over all root sets. In particular every
closed degree is at most $qN$.

**Density tests.** For either example on the initial whole list
the squared column norm of $\int T(x,\cdot)\,d\nu(x)-c$ for
a probability law of largest atom $a$ is bounded by
$$
 t^{O(1)}(1+N/M)a                                            \tag{5}
$$
by (1). For $a\le 2t^{50}\exp(-.6H)$ this is exponentially
small in $H$, including at $H_+$. Thus the diffuse upper test
holds since $c=1-O(L^2/H)$. This also gives the lower internal
and cross tests on all sets of the indicated polynomial fractions,
with relative error $O(L^2/H)$, less than the $L^4/H$ allowance.
At $H_-$ we have $N/M=O(1)$, hence (5) works also for the light
cutoff $a=\exp(-20\bar s^2L)$, even with any fixed polynomial
factor. The costs in (2)–(4) apply at both heights.

**Independence budget.** At $H_-$, $\log N=d\log Q-O(L)$.
Take $R_0=\lfloor\log Q\rfloor$ in the
[nested subspace theorem](growing-flag-obstruction.md#statement).
Its dimension, field and logarithmic conditions hold since
$d,Q$ are positive powers of $t$ up to subpower factors, and
the allowed log shortfall is $\Omega(d)\gg L$. The same length
condition holds at $H_+$. Thus both examples satisfy
$\alpha\gg Qd\log Q\log\log Q\gg_\beta t\log\log t$
even after thinning. Passing the initial tests at $H_-$ leaves
this global hypothesis missing.

## The light test at ideal order

Here allow either iid construction, any field $Q$ and **arbitrary**
edge deletions chosen after seeing the entire list. Keep the
polynomial range above, $H\sim(1-\beta)kL$, $\log N=H+O(L)$
and $q\sim H/t$. Use the same long rank $\bar s$ as above.
Assume internal and cross densities on the whole
set and its two consecutive halves are $(1+o(1))q$. Also require
the initial light upper test for every law with largest atom at
most $\exp(-20\bar s^2L)$, with threshold $(1+e)q$ and exceptional
fraction $t^{-40}$. With high probability these hypotheses force
$$
 \log N\le d\log(t/H)+o(k).                                 \tag{6}
$$
Here $d$ is the applicable projective dimension. The statement
is uniform along any sequence of fields.

First the unthinned host has edge fraction at most $1/Q+o(q)$
with high probability. Indeed $\pi\le 1/Q$ in either rule and
conditional on one root the other trials are independent, so
even an additive $t^{-2}$ deviation is negligible. We must
therefore have $Q\le(1+o(1))t/H$. For these fields with high
probability every point lies on at most $.55$ of the hyperplanes
in the second half, by binomial tails and a union bound over $M$
points. The forward incidence is necessary for both rules.

Partition the first half by the point label. In any class
of size at least $\exp(20\bar s^2 L)$ the uniform law meets
the light cutoff. Its relative edge density to the second
half is at most
$$
 .55(1+e)q+O(t^{-40}),
$$
since the remaining hyperplanes permit no edges. The smaller
classes together contain at most $M\exp(20\bar s^2 L)$ rows.
If $N\ge t^3 M\exp(20\bar s^2 L)$ their contribution is $o(q)$,
contradicting the cross lower bound. This proves (6), using
$\bar s^2 L=O(k/L^2)=o(k)$ and $L=o(k)$.

Finally
$$
 b_{k-3}-d\log(t/b_{k-3})=(1+o(1))k.
$$
Indeed summing the recurrence leaves, up to $O(L)$, the sum
of $\log(b_{k-3}/b_j)$ for $0\le j< k-3$. We have
$b_j\asymp(j+1)L$ uniformly since $k=t^{\beta+o(1)}$.
For $j/k\to x>0$ summing the increments gives
$b_j\sim j(1-\beta)L$, using
$\sum_{i<j}\log b_i=\log(j!)+j\log L+O(j)$.
The normalized sum therefore tends to
$\int_0^1-\log x\,dx=1$ by the integrable bound
$O(1)+\log(k/(j+1))$. The function $h-d\log(t/h)$ has
derivative $1+o(1)$ between these comparable heights, so (6)
implies $H\le b_{k-3}-(1-o(1))k$. The same computation gives
$b_{k-3}-H_-=O(k)$ for the dyadic choice above. In particular
the thinned $H_+$ example fails the light test despite passing
the other stated static tests. This distinguishes the two
atom scales without requiring any large prediction error.

## Sharpness for the static tests

For a fixed field in the normalized examples let $H$ vary between
the two heights, with $N,D,\theta$ as before. The same rank and
ordinary density calculations work throughout. The cutoff between
passing and failing the light test is determined to $O(L)$ in
log order. Specifically for a sufficiently large fixed $C$,
$$
 \begin{array}{ll}
 \log(N/M)\le20\bar s^2 L-CL &\Longrightarrow
                   \text{pass with high probability},\\
 \log(N/M)\ge20\bar s^2 L+3L &\Longrightarrow
                   \text{fail with high probability}.
 \end{array}
$$
Use (5) and Chebyshev in the first case, taking $C$ large enough
to absorb the polynomial factor, $e^{-2}$ and $t^{40}$.
The second follows from the half-list argument since the cross
lower bound holds. Here $\bar s$ is evaluated at the tested height.
The assertions apply along any sequence of such choices.

One can also attain the coefficient one in the height loss.
Instead of rounding a field down, take dyadic $Q\to\infty$,
$d=\lfloor Q^{\beta/(1-\beta)}\rfloor$, $k=d+2$ and
$t=\lceil Qd(\log Q+2)\rceil$. Then
$H_+\sim d\log Q$, $t/(QH_+)\to1$, so the recurrence calculation
gives $H_+-d\log Q=(1+o(1))k$. Thus $t/Q-H_+\sim k$, which
still permits thinning throughout the interval. All the other
estimates used only $Q\asymp_\beta t/(kL)$ and admissible retention.
At $H_-$ every stated static test passes with high probability
and $H_+-H_-=(1+o(1))k$. The nested subspace obstruction remains.

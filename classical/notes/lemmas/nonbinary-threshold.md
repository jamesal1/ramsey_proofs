# An upper threshold from a regular prefix and sparse suffix dependencies

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Fixed ratios](../targets/growing-flags.md#a-field-choice-for-fixed-ratios).
Mathematical draft for review. Logs use base $q$ unless marked $\ln$.

## Result

Use the iid [nonincident construction](flag-ratio-profile.md) over
a fixed prime power $q>2$. In $\mathrm{PG}(k-2,q)$ sample uniform
point and form pairs $(x_i,y_i)$ with $x_i\cdot y_i\ne0$, independently
across positions. Join $i<j$ when $x_i\cdot y_j=0$. Put
$$
 \alpha=1-1/q,\quad \lambda=-\log_q\alpha,\quad u=1/\lambda,\quad
 v=(1+\log_2 q)/2 .
$$
Suppose $t/k\to r$ with $1\le r<u+v$. For every fixed $\epsilon>0$,
on $N=\lfloor q^{(\lambda r/2+\epsilon)k}\rfloor$ vertices this graph
has an independent $t$-set with probability tending to one.

Consequently for $1\le r\le u$ the exponential threshold is exactly
$\lambda r/2$ in base $q$, by the [first moment](flag-ratio-profile.md#fixed-ratios).
For $u<r<u+v$ the width left above the old first moment is at most
$$
 \frac{r}{2u}-\left(1-\frac{u}{2r}\right)=\frac{(r-u)^2}{2ru}.
$$
At $q=3$ and $r=r_{23}=2.81597007\ldots$ this is below $0.00075$,
even before the [strict lower improvement](fixed-ratio-overlap.md).
This is an upper threshold for the **random list**. It places no
upper bound on general Ramsey numbers.

The main issue is that the unconditional expected number of witnesses
can be inflated by repeated suffix forms. We construct a distribution
on successful witnesses with uniform bounds on its marginal densities
at every possible overlap. The suffix uses forms with small total
weight of linear dependencies.
Depending on the overlap, either the prefix or the suffix pays for most
of the constraints between the two.

## 1. Prefixes below saturation

Write $n=k-1$, $Q=(q^n-1)/(q-1)$ and
$\rho=q^{n-1}/Q=\alpha/(1-q^{-n})$. For a list of points $x$, let
$M_i$ count the forms missing the first $i$ points, with $M_0=Q$.
For forms we use the dual count of points missing all the listed forms.
Choose an integer $a$ with $a/k$ in a compact subinterval of $(0,u)$.
For $a$ iid points,
$$
 M_i=(1+O(k^{-3}))Q\rho^i\qquad(0\le i\le a) \tag{1}
$$
with probability tending to one. Indeed the [incidence identity](flag-ratio-profile.md#product-estimate)
gives conditional mean $\rho M_{i-1}$ and variance at most $M_{i-1}/q$.
Demand an error at most $k^{-4} M_{i-1}$ at each step. Until the first
failure the domain has exponential size, so the union bound suffices.

For $a$ iid nonincident pairs the probability of independence is
$$
 (1+o(1))\rho^{\binom a2}. \tag{2}
$$
For the lower bound condition on (1) and use
$\prod_{i=1}^a (M_i/(\rho Q))$. For the upper bound mark a step as
a stall if $M_i>(\rho+k^{-4})M_{i-1}$. The probability of a successful
stall given any successful history is at most $O_q(k^8/Q)$ by the
variance bound times $M_{i-1}/(\rho Q)$. A successful nonstall after
$g$ nonstalls costs at most $(1+O_q(k^{-4}))(\rho+k^{-4})^g$, even for a fixed point,
by the same conditional success formula with $M_i\le(\rho+k^{-4})M_{i-1}$
on a nonstall. Thus patterns with $b$ stalls
contribute at most
$$
 (1+o(1))\binom ab (C_q k^8/Q)^b\rho^{\binom{a-b}2}.
$$
After division by $\rho^{\binom a2}$ sum the binomial bound, using
$a C_q k^8/(Q\rho^a)=o(1)$. This proves (2).

Generate prefix points iid conditioned on (1), then independently choose
each form uniformly among the $M_i$ available to it. The resulting
law is within $o(1)$ in total variation of the iid pair law conditioned
on independence. Indeed (1) and (2) give density $1+o(1)$ on the
retained event and this event has conditional probability $1-o(1)$.
By reversing order and interchanging points and forms the analogous
statement holds with forms generated first. In particular the marginal
law of the prefix forms is within $o(1)$ of iid uniform forms.

We record a uniform consequence for these forms. With probability
$1-o(1)$ every subset of $b$ of them has at most
$$
 Q\rho^b\exp(o(b)) \tag{3}
$$
common avoiding points, with a deterministic uniform error and
equality for the empty subset. To see this, work first with iid forms.
For any specified subset examined in index order, if its final domain
is at least $Q\rho^b$, its domain throughout has size at least
$Q\rho^a\ge q^{\kappa k}$ for a constant $\kappa>0$.
While above this threshold each stall has probability
$O_q(k^8 q^{-\kappa k})$. A union bound over all $2^a$ subsets and
marked stall positions shows that a sufficiently large constant
number of stalls never occurs on such paths with high probability.
For $b\le\sqrt k$ the number of subsets is $\exp(o(k))$, so there
are no stalls on those paths with high probability. It follows that
the multiplier on $Q\rho^b$ is at most $1+O_q(k^{-3})$ for small
nonempty subsets and $O_{q,r,a/k}(1)$ for the others. This proves
(3) and total variation transfers it to the generated prefix.

## 2. Controlling all suffix dependencies

Take $a+m=t$ so that $a/k$ tends to a fixed value in $(0,u)$,
$m/k$ tends to a value in $[0,v)$, and $a\ge m$. For $r<u$ we may
take $m=0$. For $u\le r<u+v$ take $a/k$ just below $u$, close enough
that $m/k$ stays below $v$. Here $u>\log_2 q>v$.

Given the prefix, choose $m$ suffix forms independently and uniformly
from its final domain of size $M_a$. Write $C_w$ for the number of
minimal dependent subsets (circuits) of size $w$ among the suffix forms.

A minimal dependence has support $w\ge2$ and all coefficients nonzero.
There are at most $Q^{w-1}(q-1)^{w-2}$ ordered projective tuples with
this property, since the first $w-1$ entries are independent and the
last has all coordinates nonzero in their basis. A fresh uniform point
avoids them all with probability
$$
 \frac{\alpha^w}{1-q^{-n}}
 \left(1+\frac{(-1)^w}{(q-1)^{w-1}}\right). \tag{4}
$$
Indeed for a uniform vector the first $w-1$ evaluations are iid,
and conditional on their being nonzero the last evaluation is a sum
of $w-1$ independent uniform nonzero scalars. Additive character
orthogonality gives (4) upon excluding the zero vector.

On (1) the denominator for sampling a tuple is
$M_a^w=(1+o(1))(Q\rho^a)^w$ uniformly in $w\le m$. Average the numerator
over the original iid prefix points, dropping (1) at cost $1+o(1)$.
By (4) each expected circuit count satisfies
$$
 \mathbb E C_w\le \frac{1+o(1)}Q
 \binom mw(q-1)^{w-2}
 \left(1+(q-1)^{1-w}\right)^a . \tag{5}
$$
For $w\le\sqrt k$ the sum before division by $Q$ is at most
$\exp(o(k))\alpha^{-a}$, giving $o(1)$ after division. For $w>\sqrt k$
the last factor is $1+o(1)$ since $q>2$. Applying the same argument
to the first $m'=\min(m,n-\lceil\sqrt k\rceil)$ suffix forms gives
expected number of circuits of size above $\sqrt k$ there at most
$(1+o(1))q^{m'}/Q=o(1)$. Consequently, with high probability there
are no small circuits and the space $D$ of linear relations among
the $m$ suffix forms has dimension $d\le m-m'$.

Fix one vector representative of each form. For a relation $c$
let $|c|$ denote its support size. We have
$$
 \sum_{0\ne c\in D}(q-1)^{-|c|}
 \le q 2^d\sum_w C_w(q-1)^{-w}.
$$
Indeed every nonzero relation contains a circuit in its support.
For any circuit $S$ of size $w$, restriction of $D$ to coordinates
outside $S$ has kernel of dimension one by minimality. Pick $d-1$
outside coordinates giving full rank on the image. Each possible
assignment has at most $q$ preimages. For relations whose supports
contain $S$, count only the weight on $S$ and the chosen coordinates.
Summing over each chosen coordinate costs $1+(q-1)/(q-1)=2$.

By (5) the expected weighted circuit sum over $w>\sqrt k$ is
$O_q(2^m/Q)$. Since $2^{m-m'}2^m/Q=q^{-\Omega(k)}$ by $m/k\to
\xi<v$, Markov's inequality shows the left side is exponentially
small with high probability. It follows uniformly for all nonempty
subsets of $j$ suffix forms that the fraction of points avoiding
them is
$$
 \frac{\alpha^j}{1-q^{-n}}(1+O(q^{-\Omega(k)})).
$$
Indeed on a uniform vector expand each nonzero test as
$\alpha(1-\sum_{b\ne0}\chi(b\,x\cdot y)/(q-1))$ for a fixed
nontrivial additive character $\chi$. Only relations supported on
the given subset survive averaging. Then exclude the zero vector.

Condition the joint law on (3) and this uniform suffix estimate,
at total cost $1+o(1)$. Finally sample the suffix points independently,
each uniformly among points avoiding its own and all later forms.
The resulting law $\nu$ is supported on independent sequences of
length $t$.

## 3. Two bounds on projection densities

Let $\mu$ be the uniform nonincident pair law. For a set $J$ of
positions write $p$ and $z$ for its prefix and suffix sizes and
$\ell=p+z>0$. We claim
$$
 \left\|\frac{d\nu_J}{d\mu^{\otimes J}}\right\|_\infty
 \le q^{\lambda t\ell/2+o(k\ell)} \tag{6}
$$
uniformly over the chosen positions. Fix their pair values. For
counting densities one can use independent uniform point and form
coordinates as reference instead of $\mu$ on fixed positions. For
nonincident values this only increases the density bound by a factor
$\rho^{-\ell}$, negligible on the indicated scale.

Each selected prefix form at index $j$ has conditional density at
most $(1+O(k^{-3}))\rho^{-j}$ by (1). Each selected suffix form
has conditional density at most $(1+O(k^{-3}))\rho^{-a}$.
Each selected suffix point with $j$ remaining forms including its own
has conditional density at most $(1+o(1))\alpha^{-j}$. Thus the suffix points
cost at most $\lambda[mz-z^2/2]+O_q(\ell)$ in the logarithm.
The global conditioning from §§1–2 costs $1+o(1)$ in density. In
taking upper bounds on the marginal, integrate unselected forms
against their conditional probability laws and retain only restrictions
from selected forms on the prefix points. Unselected suffix points
integrate to one. We use two choices of the restrictions to retain.

**If $p\ge z$**, retain restrictions from selected prefix forms on all
unselected prefix points. For an unselected point $i$ let $b_i$ be
the number of selected prefix forms at indices at least $i$. By (3)
the probability of its constraints under the original uniform point
law is at most $\rho^{b_i}\exp(o(b_i))$. These tests factor because
the selected forms have been fixed. Property (3) for the fixed values
is necessary for a nonzero marginal. The sum of the $b_i$ over
unselected points equals the sum of selected prefix indices minus
$p(p+1)/2$. This cancels all but $p(p+1)/2$ of the prefix form
charges. Counting the suffix forms and points as above gives log
density at most
$$
 \lambda[p^2/2+tz-z^2/2]+o(k\ell)\le\lambda t\ell/2+o(k\ell)
$$
since $(p-z)(t-p-z)\ge0$.

**If $p<z$**, retain only the constraints from the $z$ selected suffix
forms on unselected prefix points. By §2 each such point contributes
$(1+q^{-\Omega(k)})\alpha^z$ at most. This cancels $(a-p)z$
of the $az$ suffix form charges up to negligible errors. The selected
prefix indices sum to at most $ap-p^2/2+O(p)$. The log density is
therefore at most
$$
 \lambda[ap-p^2/2+pz+mz-z^2/2]+o(k\ell)
 \le\lambda t\ell/2+o(k\ell).
$$
Indeed twice the bracket minus $t\ell$ is
$(a-m)(p-z)-(p-z)^2\le0$. This proves (6).

## 4. Weighted second moment

Split the iid stream into $t$ consecutive equal blocks of size
$L=\lfloor N/t\rfloor$, discarding leftovers. For each choice of one
index per block evaluate $d\nu/d\mu^{\otimes t}$ on the resulting
sequence, and average these nonnegative weights to obtain $Z$.
Then $\mathbb E Z=1$. For two index choices agreeing precisely at $J$,
their expected weight product is the second moment of the marginal
density in (6), hence at most its supremum. Disjoint choices give one.
Thus
$$
 \mathbb E Z^2\le 1+
 \sum_{\ell=1}^t\binom t\ell L^{-\ell}
 q^{\lambda t\ell/2+o(k\ell)}
 =1+o(1).
$$
Consequently $Z>0$ with high probability, giving an independent
$t$-set as claimed.

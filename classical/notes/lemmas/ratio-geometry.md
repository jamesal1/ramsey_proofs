# A ceiling for changing the incidence geometry at fixed ratios

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. See the [field profile](flag-ratio-profile.md).
Use natural logs, $k\to\infty$ and $r=t/k$ in a compact subset of $[1,\infty)$.
The ceiling concerns the first moment of **all** independent $t$-sets in an
iid ordered list. It leaves open analyses that discard rare lists.

## Model and conclusion

Let $\mu$ be a probability measure of full support on a finite point set.
There are $V$ forms. Write $N(x)$ for the forms incident with $x$. For
$X\sim\mu$ assume
$$
 \Pr[b\in N(X)]=\rho\quad\text{for each form }b,\qquad
 \operatorname{Var}|S\cap N(X)|\le C |S|
 \quad\text{for every set of forms }S. \tag{1}
$$
Here $\rho$ stays in a compact subinterval of $(0,1)$ and
$1\le C=\exp(o(k))$. Parameters may vary with $k$. For example, uniform
points and equal-size blocks of pairwise nonpositive incidence covariance
suffice by expanding the variance. This includes projective hyperplanes.
For a square incidence matrix and uniform $\mu$, the variance bound
also follows when the operator norm after subtracting the constant
matrix of entry $\rho$ is at most $\sqrt{CV}$, by applying the matrix
to the indicator of $S$.

Sample pairs $(x_i,b_i)$ independently from a common law $\pi$ supported
on $b_i\notin N(x_i)$. Join $i<j$ when $b_j\in N(x_i)$. Require that
the support of $\pi$ admits no length-$k$ list with all those incidences.
Let $P_t$ be the probability that $t$ specified positions are independent.
Put $p=1-\rho$, $a=-\log p$, $L=-\log\rho$ and
$$
 H_r(v,a)=\frac1r\int_0^r \min(as,v)\,ds
  =\begin{cases}
    ra/2 & ra\le v,\\
    v-v^2/(2ra)&ra\ge v.
   \end{cases}
$$
Thus $H_r(L,a)=f_{1/\rho}(r)$ extends the field formula to real $q>1$.

* For the product of $\mu$ and uniform forms, conditioned on nonincidence,
  $\log V\le k L+o(k)$ and
  $$
   -\frac{\log P_t}{kt}= H_r((\log V)/k,a)+o(1)
   \le f_{1/\rho}(r)+o(1). \tag{2}
  $$
* More generally, let $\pi$ have arbitrary form weights and arbitrary
  point laws given the form. Write $\pi(b)$ for the form marginal and
  define the overlap with the reference product law by
  $$
   \Omega=\sum_{x,b}\min\{\pi(x,b),\mu(x)\pi(b)\}. \tag{3}
  $$
  If $\log(1/\Omega)=O(k)$, then
  $$
   -\frac{\log P_t}{kt}\le f_{1/\rho}(r)+\frac{\log(1/\Omega)}k+o(1). \tag{4}
  $$
  In particular an improvement by a fixed $\epsilon>0$ forces
  $\Omega\le e^{-(\epsilon-o(1))k}$, by applying (4) on any violating
  subsequence. For $0<c<\epsilon$ the pair mass with
  $\pi(x\mid b)\le e^{ck}\mu(x)$ is at most $e^{ck}\Omega$.
  If $\mu$ is the point marginal the mutual information must be at least
  $(\epsilon-o(1))k$. Indeed the expectation under $\pi$ of the positive
  part of the log likelihood ratio is at least $\log(1/\Omega)$ by Jensen
  applied to its negative exponential. The negative part has expectation
  at most $1/e$ by $-u\log u\le1/e$.

These restrictions apply even if triangular exclusion holds only on the
sampled support. For an iid mixture, a component of mass $\exp(-o(k))$
already gives its own ceiling if the rule within the component satisfies
the hypotheses. Indeed all $t$ positions can come from it at cost
$\exp(-o(kt))$. In particular a mixture of subexponentially many ordinary
fixed-field laws cannot improve their best rate, regardless of cross edges
when the field sizes stay bounded.

## Greedy extension and an independent prefix

Mark a sampled pair good with conditional probability
$\min(1,\mu(x)\pi(b)/\pi(x,b))$ using independent coins.
Write $\eta=\Omega=e^{-hk}$ for the probability of goodness.
Retain forms for which the conditional good mass is at least $\eta/2$.
Their total good mass is at least $\eta/2$. Given any retained form
and goodness, the point law is bounded by $D\mu$ with $D=2/\eta$.
Put $u=k^{-1/2}$ and $W=\lceil 2CD/u^2\rceil$. For every set $S$ of
$M\ge W$ forms, (1) and Chebyshev give
$$
  \big||S\cap N(x)|-\rho M\big|\le u M \tag{5}
$$
with probability at least $1/2$ under each of these conditional laws.

Starting at all retained forms, take any form in the current set and a
good point for that form satisfying (5). Intersect the set with $N(x)$.
The selected form drops out, and the remaining forms are incident with
all points so far. Every step from $M\ge W$ leaves at least
$(\rho-u)M$ choices. Thus the number $B$ of retained forms satisfies
$$
 B<W(\rho-u)^{-(k-1)}, \tag{6}
$$
since otherwise $k$ steps are possible. This proves the size bound in
(2) for the conditioned product, where all forms qualify with conditional
good mass $p=\eta$.

Give each retained form weight $w_b=\pi\{b,\text{good}\}$.
Discard weights below $\eta/(4B)$ and split the rest into dyadic
intervals in both $w_b$ and the conditional good fraction
$g_b=w_b/\pi(b)\ge\eta/2$. By (6) there are $O(k^2)$ bins, so one
bin of $n$ forms has total good mass at least $\eta/O(k^2)$.
Writing $g\le g_b\le 2g$ on this bin gives for each member
$$
 w_b\ge\eta/(O(k^2)n),\qquad \pi(b)\ge\eta/(O(k^2)ng).
$$
On just these forms (5) works with
$W_g=\lceil 2C/(g u^2)\rceil$ in place of $W$, since the
conditional point law given the form and goodness is bounded by
$\mu/g$. Greedy extension therefore gives
$n<W_g(\rho-u)^{-(k-1)}$. Put
$$
 A=-\log(p-u),\qquad
 m=\min\left(t,\left\lceil\frac{(\log(n/W_g))_+}{A}\right\rceil\right).
$$
For the first $m$ positions start with this bin. At step $i+1$, take
a good pair with form in the remaining set and point satisfying (5),
then delete the incident forms. The remaining set before the step has
size at least $(p-u)^i n\ge W_g$ for $0\le i<m$. The step succeeds with
probability at least $\eta(p-u)^i/O(k^2)$, and the prefix is independent.
Repeat its last form at all later positions, or any single bin form if
$m=0$. This is sufficient because every point misses its own form.

Each suffix step costs at most $\log n+hk+\log g+O(\log k)$
in negative log probability by the bound on $\pi(b)$.
For $i\ge m$, the definition of $m$ and the bound on $n$ give
$$
 \log n\le\log W_g+\min(iA,(k-1)(-\log(\rho-u))).
$$
Since $\log W_g+\log g=o(k)$, the suffix cost is at most
$\min(ia,kL)+hk+o(k)$ per position. For $i<m$ the prefix cost
is at most $iA+hk+O(\log k)$, with $iA\le(k-1)(-\log(\rho-u))$.
Summing and using a Riemann sum proves (4). The errors are uniform
in the chosen bin.

## Varying densities, including the endpoints

In (4) one can drop the common density hypothesis entirely and keep
only the variance part of (1). Replace $f_{1/\rho}(r)$ by the maximum
of $f_{1/\rho_b}(r)$ over sampled forms, where
$\rho_b=\Pr[b\in N(X)]$ and the continuous endpoint values are zero.
This allows mixtures of densities within one incidence relation.

To prove this, split the retained forms first by $g_b$ into dyadic
intervals and by $\rho_b$ into intervals of width $u$. Keep a bin
of good mass $s\ge\eta/k^{O(1)}$ and $g\le g_b\le2g$.
Pass to any subsequence along which its densities converge to a common
limit. For an interior limit, use (5) with any density in the bin
and tolerance $2u$, since the mean differs by at most $u M$.
The cardinality bound with $W_g$ and then the dyadic split by $w_b$
work as before. If the limit is one, greedy extension alone gives
at most $W_g\exp(o(k))$ forms in the bin. Its unconditional mass is
at least $s/(2g)$, so one form has mass $\ge\eta\exp(-o(k))$ and
can be repeated throughout.

If the limit is zero, write $\lambda=\max_b\rho_b$ within this bin,
$w_*=\max_b w_b$ there and $z=1-\lambda-u$. For a remaining subset
$S$ let $s_S=\sum_{b\in S} w_b$. Under $\mu$ the incident weight in
$S$ has mean at most $\lambda s_S$ and variance at most $Cw_*s_S$.
Indeed express the incident weight as the integral over
$0\le v\le w_*$ of incident counts in $\{b\in S:w_b\ge v\}$, center,
and use Cauchy–Schwarz followed by (1). If $W_g w_*>s z^t$,
the heaviest form has unconditional mass at least
$w_* /(2g)\ge\eta\exp(-o(k))$ and again suffices. Otherwise, whenever
$s_S\ge s z^t$, Chebyshev under the conditional law for each good
form gives probability at least $1/2$ of retaining weight $\ge z s_S$
after deleting incidents. Thus the independent prefix can run for
all $t$ steps with probabilities at least $s z^i/2$ at step $i+1$.
Since $z^t=\exp(-o(k))$, this proves the zero endpoint bound too.
These subsequence bounds suffice by compactness.

The same proof of (4), including varying densities, allows
$\log C=O(k)$ at an additional cost $(\log C)/k$ on the right.
The number of weight bins remains polynomial, while
$\log(g W_g)=\log C+O(\log k)$ in the suffix and repeated-form
estimates. Hence a fixed excess $\epsilon$ over the best continuous
profile requires $C/\Omega\ge\exp((\epsilon-o(1))k)$.

## Exact rate for the conditioned product

For a current set of $M$ available forms, let $M'$ count those missing
a new point sampled from $\mu$. Its mean is $pM$. In the joint law
the unnormalized mass of a successful step at this point is
$M'\mu(x)/(pV)$. This identity allows nonconstant point degrees.
Set $F_n(z)=\prod_{i=0}^{n-1}\max(C,p^i z)$. Then
$$
  \mathbb E[M' F_{n-1}(M')]\le O_\rho(1) F_n(M).
$$
Indeed for $M\le C$ the ratio is at most one. Otherwise put $z=M/C$.
As in the [one-step estimate](flag-ratio-profile.md#product-estimate),
$y F_{n-1}(y)/F_n(M)$ is increasing and log-convex in $\log y$,
equals $p$ at $pM$ and is at most $z$ at $M$. The ratio at $M'$ is
at most $z^\theta$ with $\theta=(\log(M'/(pM)))_+/a$ and $\theta=0$
if $M'=0$. By (1), $\mathbb E\theta^2\le 1/(a^2 p^2 z)$.
Use $z^\theta\le1+\theta\log z+\theta^2 z$ and Cauchy–Schwarz.
Iteration gives $P_t\le (O_\rho(1)/(pV))^t F_t(V)$.

Conversely take $m=\min(t,\lceil(\log V)/a\rceil)$.
For iid reference points, let $M_i$ count the forms missing the
first $i$ points. The prefix probability equals
$\mathbb E[\prod_{i=1}^m M_i]/(pV)^m$ by the same joint law identity.
Applying conditional Jensen backwards at powers $1,2,\ldots,m$ with
conditional mean $p M_{i-1}$ gives at least $p^{\binom m2}$ for the
prefix probability. Repeat its final form for the suffix at cost
$V^{-(t-m)}$, prescribing one form if $m=0$. Together the bounds give
$$
 -\log P_t=\sum_{i=0}^{t-1}\min(ia,\log V)+O_\rho(t(1+\log C)),
$$
which yields (2).

## Which effective field sizes could help?

Write $x=\log q$, $a=-\log(1-1/q)$, $y=x/a$ and
$$
  T(q)=y+\frac{y^2}{2(q-1)}.
$$
The function $f_q(r)$ increases up to the unique real $q_*$ with
$T(q_*)=r$, then decreases. Indeed on $y\le r$ its derivative in
$x$ is $1-T(q)/r$, and on $y\ge r$ it is $-r/(2(q-1))$.
Here $y'/y=1/x+1/((q-1)a)\ge q/(q-1)$ by
$\log q\le q-1$ and $a\le1/(q-1)$. Hence $y$ and $y^2/(q-1)$
increase strictly, and $T$ runs from zero to infinity.

Only the bracketing prime powers need comparison, using $2$ alone if
$q_*\le2$. At every ratio $r=T(q)$ with $q$ a prime power, the field
law attains the full continuous ceiling (2), even against laws with
$\log(1/\Omega)=o(k)$. The first such ratio is $T(2)=3/2$.
At other ratios, given an achieved rate $b$, a conditioned product
geometry with a limiting positive improvement must satisfy, with slack,
$$
  ra/2>b,\qquad
  \frac{\log V}{k}>ra\left(1-\sqrt{1-2b/(ra)}\right).
$$
These follow by inverting (2). They quantify the required number of
forms at any proposed density, without assuming a field realization.

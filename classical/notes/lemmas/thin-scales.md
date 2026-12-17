# Changing the coarse mesh with depth

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. Use natural logs.
This refines [quadratic rows](quadratic-rows.md) using the
[hybrid proof](hybrid-slow-rows.md), [small-domain projection](balanced-projections.md)
(BP), [shorter blocks](cheap-blocks.md), and the external geometry
and moment arguments of the [leaf reduction](sparse-pair-input.md).
Write SI for [slow incident geometry](slow-incident-geometry.md) and
PC for [projection costs](slow-projection-cost.md).

For $3\le k\le(\log t)^{1/2}$, put $Y_t=\log\log t$ and
$B_t=k^2Y_t^2+kY_t^3$. The resulting estimate is
$$
 \boxed{R(k,t)\ge t
       \left(\frac{t}{C B_t\log t}\right)^{k-2}.}                 \tag{1}
$$
In particular it improves the base of [single-log compression](single-log-incident.md)
for $k\to\infty$, $k=o(\sqrt{\log t}/\log\log t)$.

## A slowly growing margin

Let $q$ be prime, $\sigma=\log q$, $Y=\log\sigma$,
$2\le d\le\sqrt{\sigma}$, and let $w\to\infty$ arbitrarily slowly,
$w\le Y$. Put
$$
 \kappa=(d^2 Y^2+dY^3)w^4,\qquad
 n_*=\lceil q\sigma\kappa\rceil,\qquad
 N=\lfloor n_*q^{d-1}e^{-Ad}\rfloor .
$$
We prove $\Pr(\alpha\ge n_*)<e^{-n_*}$ for the SI graph on $N$
positions with an absolute $A$. The argument works along every
sequence satisfying these conditions. The last step eliminates $w$.

The scale used during one compression is $K$. Geometric calls
use a possibly larger parameter $K'$ in the range
$$
 Y\le K\le K'\le K_{\max}=\sigma/(Y w^3),\quad
 P(K')=K'Y w^2,\qquad \tau=1/(Y w^2).
$$
The PC §1 and BP conclusions hold at this scale for product
deficit $O(K')$ and relative incidence $O(\tau)$, with coverage
at least $1-1/Y$, pointwise error $\sigma^{-100}$, and costs
using $P(K')$. To check the changed range, in the leaf reduction
use $R=2\lceil Yw\rceil$ independent batches, $L=P/R$, and retain
its $p,\chi,\xi,t_*$ formulas with this $P$. Then
$$
 \begin{gathered}
 P/\sigma\le1/w,\qquad p\to\infty,\qquad pP\ge10000\sigma,
 \qquad \log(p+2)=O(Y)=o(R),\\
 L\asymp K'w,\qquad (Y+b+P\tau)/L=O(1/w),\qquad
 R\log(2L)/P=o(1),\qquad R e^{-.95L}=o(1).
 \end{gathered}
$$
Here $b$ is the log product deficit. These are the comparisons
needed in the [scale audit](sparse-pair-input.md#scale-substitution-in-the-proof).
In particular the extra $O(Y)$ log loss in the plane reduction
fits $O(K')$, the bad-mass exponent still saves $\Omega(P)$, and
$pR e^{-cR}=o(1)$ for every fixed $c>0$. The cost is still
$O(qP(x+y+Y))$ at a leaf with log gaps $x,y$. The two projections
in PC use depth $O(Y)$ and relative errors $1/Y$ as before.
At a validation the expected missed fraction of the opposite
support is $O(\tau)=o(1/Y)$, so requiring the stronger coverage
costs only constant factors in success probability. The extra
singleton steps of BP work unchanged. All constants can be taken
independent of $w$.

## Scan and exposure

Assume the tail bound fails, and use SI §2 on a consistent
word of length $n_*$. The modified order gives for every
random subsequence $F$ of length $n$
$$
 H(F)\ge(d\sigma+Ad)\mathbb E n-3n_*.
$$
Indeed the prescribed-word argument there gives the additional
term $\mathbb E[n\log(n/n_*)]-2n_*$, at least $-3n_*$.
Use PC's two cumulative scans, giving $O(q\sigma d^2)$
expensive positions. Let $\Lambda$ be the context entropy,
and $\Delta$ the excess of its per-slot log domain above $d\sigma$.

As in quadratic rows, in the initial scan encode the expensive
subsequence itself by the [reverse scan](reverse-potential.md),
using the full domain at excess $d\sigma$. This subsequence is
consistent, so (1) there bounds its log count beyond $d\sigma$
per expensive position by
$$
 O(q\sigma d^3+q d^2\sigma^2)=O(q d^2\sigma^2).
$$
The masks specifying the subsequence and ranks cost $O(n_*d)$.
For subsequent scans use PC (3) directly. Accordingly use
deterministic upper bounds $D$ on
$$
 d+\Lambda/n_*+
 \begin{cases}
 d^2\sigma/\kappa & \text{initially},\\
 d^2\Delta/\kappa & \text{thereafter}.
 \end{cases}
$$
Thus scan entropy is at most $d\sigma\,\mathbb E n+O(n_*D)$
and the expected joint deficit is $O(n_*D)$. The initial bound
$D_0=d+d^2\sigma/\kappa$ suffices.

Choose a fixed large $C_0$ and set
$$
 K=C_0 YD,\qquad T_0=\lceil qKd/\tau\rceil,\qquad M=4T_0.
$$
Use the shorter-block tests. In open bands trim incidence above
$\tau/q$. Integer and high classes use conflict cutoffs $\tau/(qd)$,
and usable representatives require $qI_i\le\tau/d$. The retained
probability threshold is $.9$ in each pass. Since the core
comparison costs only $O(d)$, the loss from trimming and unusable
blocks is $O(n_*D/K)$ by coupled exposure. There are at most
$\sigma^4$ representatives per pass by $n_*/M$. The block losses
from additional deletions are counted separately below.

## Coarse sharing at different resolutions

As in the hybrid proof, the goal is to supply domains of log gap
$O(\sigma)$ covering at least $.9$ of every fine root support.
For bounded $d$ below a large fixed $d_0$, take the full spaces
and skip the coarse tree. Otherwise write $Z=1+\log d$.
At depth $i$ of the hybrid tree use
$$
 K_i=\min((3/2)^i K,K_{\max}),\qquad \delta=c/Z,\qquad a_0=\tau
$$
with a sufficiently small fixed $c$. In open bands mark the last
representative per grid interval of mesh $K_i$ for deletion at this
node. Use the same mixture test, with threshold $q^{-9/10}$,
and same earliest unmarked donor rule as in the hybrid proof.
Write $R_j$ for a representative's retained law in the pass in
question, $u_j$ for its actual label and $H=(d+1)\sigma$.

**An open donor always qualifies for the sparse test.**
For a chosen open donor $j$, let $F$ be $R_j$ restricted to both
inherited domains and normalized. The mass inside is at least $.95$
by induction. Let $D_j$ denote $F$ conditioned on low forms, with
conditioning probability $\pi\ge\delta$. The later marked
representative in the same grid interval has at least $.95$ of
its retained law in the domains, and its form atom bound gives at
least $e^{u_j-8K_i}$ distinct forms there. Every such form hits
the point marginal of $F$ with probability at most $2\tau/q$
by the open trim and the two conditioning probabilities $.9,.95$.
This estimate uses the whole law $F$.

Take $\lceil e^{u_j-8K_i}\rceil$ of those forms as opposite set.
Sample a point support by independent inclusion with probabilities
$e^{H-u_j-7K}F_X(x)$, using $X$ for the point variable. On inclusion
color a point red with probability $F(\text{low}\mid X=x)$,
independently across points. These are valid probabilities by the
atom bounds. The red inclusion probabilities are exactly
$\pi e^{H-u_j-7K}(D_j)_X(x)$. The mean sample size is at least
$q e^{3K}$ since $H-u_j\ge\sigma+10K$. By Chernoff we can fix
a sample where both total and red sizes are within a factor two
of their means, the opposite forms hit an $O(\tau/q)$ fraction
of the sample, and every form hitting $(D_j)_X$ with probability
at most $a_0/q$ hits $O(\tau/q)$ of the red subsample. Indeed
$\delta\tau e^{3K}\gg d\sigma$ for the union bound.

The two full supports have product at least $e^{H-O(K_i)}$
and gaps $O(G+\sigma)$ at node width $G$. Apply BP with parameter
$K_i$. Its point cap loses at most $1/Y$ of the full support.
Here we strengthen coverage to $1-C_1\tau$ by the two fresh
validations at the top of the call. Markov on the missed fraction
with expectation $O(\tau)$ gives this for sufficiently large
absolute $C_1$, preserving constant success probability and the
same sizes and costs. Thus the cap covers at least $.9$ of the
red support since $\tau=o(\delta)$. Validate afresh from its
intersection with the red support into the inherited form domain.
The log proposal overhead per sample is $O(K_i+\log(1/\delta))=
O(K_i)$ by the size of the cap and red count. Using
$C_2 q(G+\sigma)$ draws as in SI gives a form cap of size
$e^{u_j+O(K_i)}$ with pointwise error $\sigma^{-100}$ on forms
with $p_j(y)=\Pr_{D_j}(X\perp y)\le a_0/q$.
Indeed variance gives $O(e^{H}/|\text{red support}|)$ forms below
the $1/(2q)$ rate, and the remaining expected survivors fit
the cap by the inherited gap bound and binomial tails.
This last validation costs $O(q K_i(G+\sigma))$ nats.
Only the final form test is used on other representatives.

**Integer donors and other tests.** In integer bands use the
hybrid sparse classification at $a_0/q$ with the original cutoff
$\lceil e^{u_j-40K}\rceil$. Its sparse call still works, since
$\tau e^{3K}\gg d\sigma$ and the donor atom inflation
$1/\delta$ fits below $e^K$ up to fixed constants. The opposite set
has hit rate $O(\tau/q)$. A nonsparse donor has exceptional
low-rate mass $O(e^{-14K})$ inside its own band, as before.
The earliest sparse donor still suffices for all receivers
following their own sparse donors. Thus at most one sparse call
per node per orientation and pass is necessary.

Use the hybrid mutual test with $C_3q(d+Y)/a_0$ samples per
serving donor, giving pointwise failure $O(\sigma^{-100})$
and cap size $e^{d\sigma+\sigma+O(K)}$ by its same upper tail
and covariance bounds. Project onto forms by degree as there.
The upper endpoint cutoff stays $q^{-4/5}$. For any served
representative $l$ the probability of $p_j\ge a_0/q$ but
$m_j<a_0/(2q)$ is
$$
 O(q I_l/(\delta a_0))=O(Z/(cd))
$$
by (2) of the hybrid proof. Integrate pointwise errors against
each law and bound losses by $Y^{-2}$ via Markov, with failure
$O(\sigma^{-80})$ after the polynomial union bounds. Together
with the high-rate mixture cover and the reverse-rate bound,
the extra uncovered mass per node in both orientations is
$O(c/Z+Z/(cd)+Y^{-2})$. Sum on a path of length $O(Z)$, counting
the old uncovered mass once. By choosing $c$ small and then $d_0$
large, the total is below $.005$, proving the induction.
The resulting log sizes remain $v+O(\sigma)$ and $H-l_0+O(\sigma)$
at label interval $[l_0,v]$ since $K_i=o(\sigma)$.
As in the hybrid proof, SI's support sampling then meets the
$.9$ condition, even with the one-third color restrictions.

**Tree costs.** At depth $i$, BP (2) gives at most
$O(qP(K_i)\sigma d^2/2^i)$ nats over the nodes, since their widths
are $O(\sigma(1+d/2^i))$ and $2^i=O(d)$. This includes the extra
validation. Summing gives $O(qP(K)\sigma d^2)$. There are $O(d)$
serving donors per level, so all raw rows together cost
$O(qd^2\sigma(d+Y) Z/\tau)$ nats. The empirical large-rate samples
are negligible as in the hybrid proof. Summing marked and chosen
blocks over depths, and including incomplete blocks and endpoint
blocks in the fine tests, gives
$$
 O\left(d\sigma\left(\frac1K+\frac Z{K_{\max}}\right)\right)
$$
blocks because $\sum_i1/K_i=O(1/K+Z/K_{\max})$.
The total fraction of initial positions charged for them in
this compression is
$$
 O\left(\frac{d^2}{\kappa\tau}(1+Z K/K_{\max})\right)
 =O\left(\frac{1+Z K/K_{\max}}{Yw^2}\right).                 \tag{2}
$$

## Fine tests and iteration

Return to $K$ at every fine root. With the modified cutoffs above,
the integer colored supports have incidence probability
$O(dI_j)=O(\tau/q)$ and the open supports have pointwise hit
fraction $O(\tau/q)$ on the relevant tests. SI sampling applies
since $\tau e^{3K}\gg d\sigma$. Hence the fine sparse tests of
shorter blocks, including full-space revalidation, cost
$O(qP(K)d\sigma Y+q d^2\sigma K)$. Here the root gaps are
$O(\sigma)$ and at each subsequent width $G$ they are $O(G+K)$,
so BP (1) applies without any dimension factor. The direct mutual
and extreme-band tests there still cost $O(q d^2\sigma(d+Y+K))$.
The individual conflict bound $\tau/(qd)=o(1/q)$ suffices,
and all variance exceptions still have exponentially small mass
since $K=o(\sigma)$. The pointwise and overflow union bounds still
hold as there, with $C_0$ large so $e^{-K}\le\sigma^{-100}$.
Thus $\Delta'=O(K)$. The new context needs no previous tests.
The SI masks cost $O(n_*d)$ and the block metadata cost only
$\sigma^{O(1)}$. By the tree costs above,
$$
 \frac{\Lambda'}{n_*}
 \le O\left(d+\frac{P(K)(d^2+dY)+d^2(d+Y)Z/\tau}{\kappa}\right)
 \le O(d)+O(C_0 D/w^2).
$$
The term $d^2\Delta'/\kappa$ fits this bound too. Consequently
for an absolute $C_4$, eventually $D'=C_4 d+D/2$ suffices,
stopping at $D\le 4 C_4d$. The coefficient $C_4$ is independent
of $A$. Only $O(Y)$ rounds are needed, and
$$
 \sum K=O(C_0Y(D_0+dY))=o(K_{\max})
$$
since $d^2\sigma/\kappa\le\sigma/(Y^2 w^4)$, $d\le\sqrt\sigma$
and $w\le Y$. This justifies the range and makes (2) sum to $o(1)$.

Per round the dropped scan positions cost a fraction
$O(d^2/\kappa)$, and all failures other than the exposure and
block costs contribute $o(1/Y)$ as in shorter blocks.
The exposure losses over all rounds cost at most $O(1/C_0)$
of the original word by $D/K=1/(C_0Y)$.
Choose $C_0$ large to leave expected length at least $n_*/2$.
The scan upper bound at the stopping value contradicts the
subsequence entropy lower bound for sufficiently large $A$.
This proves the tail assertion.

## Uniform constants

Let $w_t\to\infty$ along any sequence of admissible $k,t$, with
$w_t\le\sqrt{Y_t}$. Set $d=k-1$ and choose a prime
$q$ between $t/(4 B_t w_t^4\log t)$ and $t/(2 B_t w_t^4\log t)$.
Then $\sigma=\log t-O(Y_t)$, $w_t\le Y$, and $d\le\sqrt\sigma$
by the unit slack. Taking $w=w_t$ gives $n_*\le t$ with
$n_*\gtrsim t$ and the SI clique exclusion, proving (1) with
$B_t w_t^4$ in place of $B_t$ and an absolute constant.
If (1) failed with every absolute constant along unbounded $t$,
there would be a sequence where
$$
 \frac1{B_t}\left(\frac{t^{k-1}}{R(k,t)(\log t)^{k-2}}\right)^{1/(k-2)}
 \longrightarrow\infty .
$$
Choosing $w_t$ so slowly that $w_t^4$ is little-oh of this
quantity contradicts the preceding estimate. This proves (1).

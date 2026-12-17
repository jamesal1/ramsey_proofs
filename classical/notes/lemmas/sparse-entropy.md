# Sparse prediction with an average information cost

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Earlier square-root bound](square-root-information.md) · [Hilbert comparison](hilbert-prior-art.md)

**Mathematical draft for review.** All logs are natural. The new
features are deterministic partitions, an average cost for observing
a product of two sparse rows, and a bound for unbounded rows with a
moment of order strictly greater than one. The bound is one-sided.

## Main consequence for unbounded features

Let $C\ge2$, $H\ge 1$ and consider two tables on standard Borel
probability spaces. The first is $a:X\times I\to[0,\infty)$ with row
law $\mu$ and column law $\lambda$. Use $b,Y,J,\nu,\kappa$ on the
other side. Assume for each table

- Both row and column averages are at most $C$ almost everywhere.
- The average is at most $C$ after any independent changes of the row
  and column probability laws to $\mu'\le e^{10H}\mu$ and
  $\lambda'\le e^{H/2}\lambda$ respectively.
- For some fixed $0<\alpha\le1$ the product-law moments
  $\int a^{1+\alpha},\int b^{1+\alpha}$ are at most $B\ge1$.

Each marginal independently admits a **deterministic partition** into
at most $\lfloor e^{H/4}\rfloor$ cells. Set $M=e^{H/100}$, $a^*=a\wedge M$.
If $Z=Z(X)$ is this partition, predict with
$u_Z=\min(C,\mathbb E[a^*_X\mid Z])$ pointwise in the column.
Use the **original** row in the centered residual
$r_x=\mathcal P_\lambda(a_x-u_{Z(x)})$, where $\mathcal P$ subtracts
the column mean. Define $s_y$ likewise.

Take any probability coupling $\pi$ of the rows, with density at most
$e^R$ relative to $Q=\mu\otimes\nu$. Take any menu of $L\ge1$ couplings
$\xi_\ell$ of the two column laws. Put
$$
 K_\ell(x,y)=\int r_x(i)s_y(j)\,d\xi_\ell(i,j),\qquad
 S=1+I_\pi(X;Y)+\log L .
$$
All choices after the partitions are simultaneous. If
$R+\log L\le\alpha H/200$, then
$$
 \boxed{\displaystyle
 \mathbb E_\pi\max_{\ell\le L}(K_\ell)_+
 \lesssim_C
 \sqrt{\frac{S}{H}\left(1+\frac{\log(2B)}{\alpha}\right)}
 + B e^{-\alpha H/200}.} \tag{1}
$$
In particular, for fixed moment parameters the rate is
$O_{C,\alpha,B}(\sqrt{S/H})$ even when the second moments are infinite.
The pair density assumption handles exceptional matches. The leading
term charges the actual mutual information, potentially far below $R$.

## Bounded tables and the more precise cost

First suppose $a,b\le M$ for $1\le M\le e^{H/100}$. Use only the row
mean and the independent changes of measure assumption. In this
section all predictions and residuals are
for the bounded tables. Fix a menu and let $T=T(X,Y)$ be the first
index attaining the maximum score. Write $K=K_T$, $\xi=\xi_T$,
$\epsilon=1/(4C)$ and
$$
 h_x=1+\epsilon r_x,\qquad g_y=1+\epsilon s_y,\qquad
 D=\int h_xg_y\,d\xi=1+\epsilon^2 K.
$$
The functions are at least $1/2$ since a residual differs from its
raw feature by at most $2C$. On $K>0$ take $\mathcal T_{xy}$ to be
the law with density $h_xg_y/D$ relative to $\xi$. Define
$$
 A=1+\int_{K>0}\mathrm{KL}(\mathcal T_{xy}\Vert\xi_T)\,d\pi .
$$
Always $A\lesssim_C\log(2M)$. For **any** coupling with finite mutual
information, even without a density cap, the same partitions give
$$
 \mathbb E_\pi\min\{K_+,10C^2\}
 \lesssim_C \sqrt{SA/H}. \tag{2}
$$
The cap limits how much a rare high-overlap pair can contribute.
For the full loss one can add
$$
 O_C\left(M\Pr_\pi\left\{\frac{d\pi}{dQ}>e^H\right\}
        +M L e^{-9H}\right) . \tag{3}
$$
Indeed $|K|\lesssim_C M$ by the row means. For each fixed $x,\ell$,
the set of $y$ where $\int a_x b_y\,d\xi_\ell>C^2+1$ has mass
below $e^{-10H}$. Otherwise conditioning on that set produces a mean
$b$ profile bounded by $C$ except on column mass at most $e^{-H/2}$
by the rectangle hypothesis. Its product with $a_x$ then integrates
to at most $C^2+M^2e^{-H/2}$. Off that set $K_\ell\le10C^2$ by
the pointwise $2C$ corrections and the row means. Take a union over
the menu and split the density at $e^H$. In (3) the probability is
at most $(I_\pi+1/e)/H$ by bounding the negative part of $t\log t$.
The [rare identical-row example](feature-information.md#sparse-records-and-the-importance-of-the-density-cap)
shows the importance of this term when the density is unrestricted.

For $\pi\le e^H Q$ and $\log L\le H$ we get a further simplification.
Write $E_a=\int (1+a)\log(2+a)\,d\mu\,d\lambda$ and $E_b$ similarly.
Then
$$
 A\lesssim_C 1+E_a+E_b. \tag{4}
$$
Indeed on $K>0$ the log density is bounded above by a constant
plus $\log(2+a)+\log(2+b)$ and its density by $O_C((1+a)(1+b))$.
To integrate the term involving $\log(2+a)$, fix $x$ and an index
$\ell$. In the conditional law of $Y$ given $x$, restrict to
$T=\ell$. If its mass is below $e^{-3H}$, all such pieces cost at most
$O_C(L e^{-3H}(1+M)^2\log(2+M))$. Otherwise the normalized law has
density at most $e^{4H}$ relative to $\nu$. Its average $b$ profile
is bounded by $C$ off a set of column mass at most $e^{-H/2}$.
Integrating over $\xi_\ell$ costs at most
$(1+C)\int (1+a_x)\log(2+a_x)\,d\lambda$
plus $O((1+M)^2\log(2+M)e^{-H/2})$.
Restore the masses and sum. Interchange endpoints for the other term.

## Choosing deterministic predictors

For $0\le u\le C$ define the score
$Q_a(x,u)=\int(2a_x u-u^2)\,d\lambda$.
For any cell its best predictor is the cell mean clipped at $C$.
The conditional score gain over any other admissible predictor is
at least the squared $L^2$ distance between them by projection.
Scores lie between $-C^2$ and $2C^2$.

Over all finite measurable partitions $Z$ choose one within $1/H$
of the supremum of
$$
 \mathbb E Q_a(X,u_Z)-\frac{32C^2}{H}\operatorname{Ent}(Z),
$$
where $\operatorname{Ent}$ is Shannon entropy. The constant partition
scores at least zero. Thus $\operatorname{Ent}(Z)\le H/16+1/(32C^2)$
and the largest mass $p_0$ is at least $e^{-H/8}$.
Merge a cell of mass $p$ into the largest cell whenever
$\log(p_0/p)>3H/32$. This costs at most $3C^2p$ in score by using
the old large-cell prediction on the merged cell. The entropy decreases
by at least $p\log(p_0/p)$. The penalized score therefore increases.
At termination every cell has mass at least $e^{-H/4}$, as required.

For any finite or countable message $W$, randomized given $X$, a
refinement by $W$ costs at most $O_C((1+\operatorname{Ent}(W))/H)$
in available score gain. To see this, fix the random seed of the
channel and compare with the deterministic refinement. Average and use
concavity of entropy. Countable messages follow by truncating and
using the old prediction on the tail. A public variable $U$ independent
of $X$ is allowed if the entropy is replaced by
$\operatorname{Ent}(W\mid U)$ and the comparison is made for each
fixed $U$. Any predictor using $Z,W,U$ is eligible. The second table
has exactly the same property.

## A single restriction of the observation sequence

Write $P_0$ for the following subprobability. Keep pairs with $K>0$
under $\pi$ and draw $n$ independent observations with law
$\mathcal T_{xy}$. Let $q$ be their joint density relative to
$\xi_T^n$. Keep only paths with $q\le e^H$, producing a measure $P_1$
of mass $m$. The discarded mass is at most $(nA+1)/H$ by integrating
$\log_+ q$ and using $t\log_- t\le1/e$ for $0<t\le1$.
Thus its cost for (2) is $O_C((nA+1)/H)$. Assume $m>0$ and write
$P=P_1/m$. Set $F_j=(T,J_1,\ldots,J_j)$, where $J_i$ is one observation.

Denote by $E_j$ the expected conditional divergence under $P$ of
the next observation given $X,Y,F_j$ from $\mathcal T_{xy}$. Then
$$
 m\left(I_P(X;Y\mid T)+\sum_{j=0}^{n-1}E_j\right)
 \le I_\pi(X;Y)+1/e+m\log(1/m)+m\log L. \tag{5}
$$
Indeed compare $P$ with the law drawing the pair independently from
$Q$, then its chosen index, then the original independent observations
(extend their kernel arbitrarily off $K>0$). The density ratio on the
retained set is exactly $(d\pi/dQ)/m$. Expand divergence by the chain
rule, bound the negative part of $t\log t$ by $1/e$, and use
$I_P(X;Y\mid T)\le I_P(X;Y)+\log L$. Thus changing the path law
is charged only once.

Given $F_j$, let $\bar D_j$ be the integral of the product of the
two conditional mean tilts against $\xi_T$. Comparing the actual
conditional triple with the product of its endpoint marginals times
$\xi_T h_xg_y/\bar D_j$ gives
$$
 \mathbb E_P(\log D-\log\bar D_j)
 \le I_P(X;Y\mid F_j)-I_P(X;Y\mid F_{j+1})+E_j . \tag{6}
$$
This follows by expanding relative entropy in two orders as in the
[one-observation proof](square-root-information.md#a-one-observation-information-identity).
The comparison endpoints are conditionally independent given the
observation. Expanding endpoints first adds exactly $E_j$ for the
distorted observation kernel.

Summing (6) and using (5), $\log D\gtrsim_C\min(K,10C^2)$ on the
retained pairs, and $\log\bar D_j\le\bar D_j-1$ gives
$$
 \mathbb E_\pi\min(K_+,10C^2)
 \lesssim_C S/n+(1+nA)/H+
 m\mathbb E_P\left(\|\mathbb E_P[r_X\mid F_n]\|_2^2+
                       \|\mathbb E_P[s_Y\mid F_n]\|_2^2\right). \tag{7}
$$
Here $\bar D_j-1$ is $\epsilon^2$ times the inner product of the
conditional mean residuals. Use Cauchy-Schwarz and conditional Jensen
to pass to the last history.

## Charging the average message length

On each side simulate the subprobability $P_1$ starting with the
original marginal. For example draw $X$ from $\mu$, then $Y$ from
its conditional law under $\pi$. Outside $K>0$ send failure. Otherwise
use the following public randomness, independent of the inputs.

Split the retained paths into bands indexed by integers $k\ge0$,
with $q\le1$ in band zero and $2^{k-1}<q\le2^k$ in band $k\ge1$.
Let $p_k=p_k(x,y)$ be the conditional mass in each retained band.
Choose $k$ with probability $p_k$ or send failure with the remaining
probability. Use a public list of independent proposals from $\xi_T^n$
for each index and band. Accept a proposal in the selected band
with probability $q/2^k$, otherwise reject it. Given $k$, the first
accepted index $N$ is geometric with mean $2^k/p_k$. Send $T,k,N$
on success. These data and the public lists recover the path, and
the resulting joint subprobability on success is exactly $P_1$.

The message entropy is $O(1+\log L+nA)$. In detail, the expected
band number, counted as zero on failure, is $O(1+nA)$ by the same
positive-log integral as before. By Jensen the expected $\log N$
on success, weighted by success probability, is at most
$$
 \mathbb E_\pi \sum_k p_k(k\log 2+\log(1/p_k)).
$$
The entropy term is at most the unconditional entropy of the band
including failure. This is $O(1+\mathbb E k)$ by comparison with
a geometric law. Similarly an integer index has entropy at most
$O(1)+2\mathbb E\log N$ by comparison with probabilities proportional
to $N^{-2}$. Conditioning on the public lists only decreases entropy.

On success predict by $\min(C,\mathbb E_P[a_X\mid Z,F_n])$ and on
failure keep the original prediction. The score comparison gives
$$
 m\mathbb E_P\|\min(C,\mathbb E_P[a_X\mid Z,F_n])-u_Z\|_2^2
 \lesssim_C(1+\log L+nA)/H .
$$
To remove clipping from the new mean, take the reference law on
histories to be a uniform index and the corresponding $\xi_T^n$.
For each $z$ let $f_z$ be the density of $(Z=z,F_n)$ under $P_1$
relative to this reference. Its joint density with $X$ relative
also to $\mu$ is at most $Le^H$ by construction. If $\log L\le H$
and $f_z\ge e^{-H}$, the posterior density of $X$ is at most $e^{3H}$.
Thus its mean profile exceeds $C$ only on columns of mass at most
$e^{-H/2}$. The other histories have total mass at most
$e^{H/4-H}$ after summing over $z$. The squared clipping loss
weighted by $m$ is at most $M^2(e^{-H/2}+e^{-3H/4})$.
Conditional Jensen and contraction of centering now bound the first
energy in (7). The other one follows by the same reasoning.

Take $n=\lceil\sqrt{SH/A}\rceil$ when $SA\le H$. Otherwise (2)
is immediate by bounded loss, including the case $\log L>H$.
This proves (2).

## Returning to unbounded rows

Apply (2)–(4) to $a^*,b^*$. Their rectangle and row bounds persist.
Jensen under the density proportional to $1+a$ gives
$E_a\lesssim_C 1+\alpha^{-1}\log(2B)$ and likewise for $b$.
For example, apply Jensen to the logarithm of $(2+a)^\alpha$
and use $(1+a)(2+a)^\alpha\le 4(1+a^{1+\alpha})$.

Let $\tau_a=\int (a-M)_+$ under the original product law, and
define $\tau_b$ similarly. Keeping the same predictors, replace
the truncated rows by the true rows one side at a time. Each centered
tail has mean absolute value at most twice its raw tail mean.
Under independent rows the expected absolute residual on the other
side at each column is at most $3C$ by the column bound. Thus for
each matching the expected absolute change of the product integral
under $Q$ is at most $6C(\tau_a+\tau_b)$. Under $\pi$ and the maximum
over the menu the error is at most
$$
 6C L e^R(\tau_a+\tau_b). \tag{8}
$$
This estimate also shows that the original products exist almost
surely for the stated tests. Since $\tau_a,\tau_b\le BM^{-\alpha}$,
(1) follows. More generally one can use (8) directly whenever
the tails are known. The bound applies to an integrable table
with bounded row and column means without choosing any moment
parameter, using (4) for its truncated entries.

### Two consequences at a fixed density cap

Let $R,L$ be fixed as the tables vary with $H$. A uniform bound on
$\int a\log(2+a)$ and its counterpart for $b$ suffices for the full
$O(H^{-1/2})$ rate. Indeed (4) is then bounded and (8) costs $O(1/H)$.
Even uniform integrability alone gives $o(1)$. Split $E_{a^*}$ at
any fixed height $t\ge1$. Below $t$ its contribution is bounded in
terms of $t$. Above $t$ it is at most $O(H)\int_{a>t} a$.
Hence $E_{a^*}=o(H)$ by taking $H$ large and then $t$ large, and
likewise for $b$. The tails in (8) tend to zero as well.

For an infinite-variance example take the row and column spaces to
be the unit circle with Haar probability and put
$a_x(i)=e^{-H/2}\{i-x\}^{-2/3}/3$, using fractional part and setting
the value at zero to zero. The row and column means equal $e^{-H/2}$.
Any allowed column tilt leaves each row mean at most one. The
$1+\alpha$ moment is bounded uniformly for $0<\alpha<1/2$, while
the second moment is infinite for every $H$. This component can also
be added to a bounded table with a unit of slack in the assumptions.

## A sharp obstruction for light moment assumptions

The factor $e^R$ in (8) has the right order in general for one test.
Even uniform bounds on any fixed number of logarithmic moments do
not suffice for a vanishing full loss when $R$ can grow like
$\log H$. This example keeps the row and column means exactly one
and has **mutual information tending to zero**.

Fix an integer $p\ge1$, let $H$ run through large integers, and put
$$
 \delta=H^{-p},\qquad N=\lceil e^{20H}\rceil,\qquad
 m_0=N H^{p+1}.
$$
A row is a uniform word $x\in[m_0]^N$. On a column atom of mass
$1-\delta$ the feature is one. On the remaining mass $\delta$
use uniform $(i,j)\in[N]\times[m_0]$ and put
$a_x(i,j)=m_0\mathbf 1_{\{x_i=j\}}$. Both tables are identical,
with identical column matching. Then
$\int a\log^p(2+a)=O_p(1)$, since $\delta\log^p(2+m_0)=O_p(1)$.

The diffuse rectangle condition holds with $C=2$. Given a column
density $w\le e^{H/2}$ the row average after changing columns is a
constant plus $\delta N^{-1}\sum_i w(i,x_i)$, of mean one overall
and variance at most $\delta^2 e^H/N$. A row density bounded by
$e^{10H}$ has $L^2$ norm at most $e^{5H}$. Thus the change in mean
is at most $\delta e^{11H/2}/\sqrt N=o(1)$.

For independent words let $E$ be the event of at least one matching
coordinate. Its probability $s=1-(1-1/m_0)^N$ lies between
$\delta/(2H)$ and $\delta/H$. Conditioning on $E$ preserves both
uniform marginals by symmetry. Use the coupling
$$
 \pi=(1-H^{-1})Q+H^{-1}Q(\cdot\mid E).
$$
Its maximum density is $\asymp1/\delta$, and by convexity of
divergence $I_\pi\le H^{-1}\log(1/s)=O_p(\log H/H)$.

Writing $Z_0$ for the number of matching coordinates, the inner product
of the centered raw rows is $\delta(m_0 Z_0/N-1)=HZ_0-\delta$.
Every centered raw row has $L^1$ norm at most $2\delta$. Subtracting
any two predictions bounded in absolute value by a fixed $D_0$ and
centering therefore reduces this product by at most
$4D_0\delta+4D_0^2$. On $E$ the resulting score is at least $H/2$
eventually, so its expected positive part is at least $1/2$.
This requires no restriction on the number of labels.

At the truncation height $e^{H/100}$ each tail mean is
$\delta(1-e^{H/100}/m_0)\sim\delta$. Taking the actual maximum
density as $e^R$, the product $e^R(\tau_a+\tau_b)$ is of constant
order while the truncated entropy term in (4) is bounded. Thus a
uniform $o(e^R)$ replacement in (8) would fail on this family.
The example does not imply that a power moment is necessary for a
fixed pair density cap, nor that the logarithmic cost for all bounded
heights is sharp.

## Local verification

The exact check
tests two deterministic partitions, a nonproduct coupling and a
two-observation restriction with three occupied likelihood bands.
It checks the ratio behind (5) on 124 paths and the ratio behind (6)
on 149 steps, of which nine have a changed transition. Both clipped
score gains dominate the squared changes in prediction. Priority-one
job `sparseent1216a` exited 0. The diagnostic tests the local algebra only.

# Predicting shared features under arbitrary pairings

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Original edge version](edge-information.md) · [Weighted deletion](compensated-drift.md)

Mathematical draft for independent review. All logarithms are natural.

**Further results.** The [square-root proof](square-root-information.md)
improves the rate below. The [Hilbert space formulation](hilbert-information.md)
gives deterministic partitions under a mutual information bound when
each row has bounded norm. The [sign example](feature-lower-bound.md)
matches the square-root rate for bounded features.

## What the theorem says

Consider two tables of nonnegative features. Choose a row from each
table and compare them by averaging products of corresponding entries.
A pairing may favor rows that agree. Even the matching of the two
column spaces can be chosen after seeing the predictors.

Each table can be processed **separately**. A row gets a randomized
label, and its prediction is the average feature profile of rows with
that label, clipped at a fixed height. After subtracting the predictions
and centering the rows, the expected positive part of the remaining
inner product is small for **every** pairing of bounded density.
The labels depend on the table, its reference laws and a budget.
They do not depend on which other table will be used.

The quantitative assumption concerns averages over large parts of a
table. Individual entries may grow. The conclusion is one-sided for
these sparse features. We give a two-sided version for bounded features,
a sparse example and the reduction to the Ramsey lemma below.

## Statement

A table consists of a row law $\mu$ on $X$, a column law $\lambda$
on $I$, and a measurable function $a:X\times I\to[0,M]$. Write
$a_x(i)=a(x,i)$ and $\mathcal P_\lambda f=f-\int f\,d\lambda$.
Start with finite spaces. The last section of the proof gives the
extension to probability spaces.

Fix $C\ge 2$ and a sufficiently large real $H$, with $M\ge 1$ and
$\log M\le H/100$. Assume

1. $\int a_x\,d\lambda\le C$ for almost every $x$.
2. Whenever probability laws $\mu'\le e^{10H}\mu$ and
   $\lambda'\le e^{H/2}\lambda$ are chosen independently,
   $$
   \int a\,d(\mu'\otimes\lambda')\le C. \tag{1}
   $$

For uniform laws (1) bounds averages on rectangles of relative side
sizes at least $e^{-10H}$ and $e^{-H/2}$, with fractional boundary
weights if a cutoff is nonintegral. These separate changes of measure
are important. The real pairing of the rows need not be independent.

For each such table there is a channel $P(z\mid x)$ with at most
$\lceil e^{2H}\rceil+1$ labels, and a reference probability $\rho$
such that $P(z\mid x)\le e^{H/4}\rho(z)$. Under the original row law
and this channel, form
$$
 A_z=\mathbb E[a_X\mid Z=z],\qquad
 r_{xz}=\mathcal P_\lambda(a_x-\min\{A_z,C\}). \tag{2}
$$
Zero-mass labels can be ignored. Let $\alpha(dx,dz)=\mu(dx)P(dz\mid x)$.
For a second table $(Y,\nu;J,\kappa;b)$ with the same bounds use the
same construction, with labels $W$, law $\beta$, predictions $B_w$
and residuals $s_{yw}$. A table may be paired with itself, using the
same channel on both sides.

Choose any coupling $\xi$ of $\lambda,\kappa$. Put
$$
 K(x,z,y,w)=\int r_{xz}(i)s_{yw}(j)\,d\xi(i,j).
$$
Let $\pi$ be any nonnegative measure on the two labeled row spaces with
$$
 \pi_{XZ}\le\alpha,\qquad \pi_{YW}\le\beta,\qquad
 \pi\le e^R\alpha\otimes\beta,\quad R\ge0.
$$
In particular a probability coupling with density at most $e^R$ works.
The same choice of channels works simultaneously for all $\xi,\pi$ and
$R$. When $(1+R)\log(2M)\le c_C H$ for a sufficiently small constant
$c_C>0$, we have
$$
 \boxed{\displaystyle
 \int (K)_+\,d\pi
 \ \le\ O_C\left(\left(\frac{(1+R)\log(2M)}{H}\right)^{1/3}\right).
 } \tag{3}
$$
The integral is **unnormalized** when the mass is less than one.
The positive part is taken after integrating over columns.
There is no pointwise assertion for a particular row pair.

For deterministic corrections take
$u_x=\mathbb E[\mathcal P_\lambda\min(A_Z,C)\mid X=x]$ and likewise
$v_y$ on the other side. They have mean zero in the column variable
and supremum norm at most $C$. Give any admissible unlabeled pairing
independent labels conditional on its two rows. Jensen gives (3)
for $\mathcal P_\lambda a_x-u_x$ and $\mathcal P_\kappa b_y-v_y$.
In particular no labels need to be sampled when applying this version.

## Choosing the predictor before the pairing

A posterior row law $\mu'\le e^{10H}\mu$ has mean feature at most $C$
outside a set of $\lambda$-mass at most $e^{-H/2}$. Otherwise condition
$\lambda$ on that set and contradict (1).

Give a channel the cost $l$ if it admits a reference law with
$P(z\mid x)\le e^l\rho(z)$. Its energy is
$\mathcal E(P)=\mathbb E\|A_Z\|_{L^2(\lambda)}^2$.
For cost at most $H$, labels with probability below $e^{-H}\rho(z)$
have combined mass at most $e^{-H}$. Every other posterior is dominated
by $e^{2H}\mu$. Hence
$$
 \mathcal E(P)\le C^2+1,\qquad
 \mathbb E\|A_Z-\min(A_Z,C)\|_2^2\le e^{-\Omega(H)}. \tag{4}
$$

Over all finite channels, references and costs $0\le l\le H$, choose
a near maximizer, within $1/H$, of
$$
 \mathcal E(P)-L l/H,\qquad L=16(C^2+1).
$$
The constant channel is available. Thus $l\le H/8$ eventually.
The finite alphabet reduction below allows us to increase the error
to $O_C(1/H)$ and the cost to at most $H/4$. Consequently **every**
refinement $P'$ retaining $Z$ and of cost at most $l+d\le H$ satisfies
$$
 \mathbb E\|\mathbb E[a_X\mid Z']-A_Z\|_2^2
 =\mathcal E(P')-\mathcal E(P)\le O_C((1+d)/H). \tag{5}
$$
The identity is the orthogonal projection formula for conditional
means. This single choice replaces the search for a good stage for
each particular pairing.

### Finite alphabet reduction

Sample $N=\lceil e^{2H}\rceil$ labels $z_j$ independently under $\rho$.
For each row propose masses
$t_j(x)=P(z_j\mid x)/(N\rho(z_j))$, and put $T(x)=\sum_j t_j(x)$.
Divide all the proposed masses by $\max(1,T(x))$ and assign any
remainder to a dummy label. With reference mass $1/(2N)$ per index
and $1/2$ on the dummy the cost is at most $l+\log 2$.
Also $\mathbb E T(x)=1$ and $\mathrm{Var}(T(x))\le e^l/N$.

To lower bound the new energy, score index $j$ by
$2\langle a_x,A_{z_j}\rangle-\|A_{z_j}\|_2^2$ and score the dummy
by zero. For any channel its posterior means maximize this expected
score over predictions, by completing the square. With the proposed
masses the expected score over the samples is the original energy.
Normalization loses at most $3M^2\sqrt{e^l/N}$ in expectation by
Cauchy-Schwarz. Some realization therefore loses exponentially little
energy, proving the claimed reduction. Inequality (5) still compares
with refinements of arbitrary finite size.

## Proof of the pairing bound

Restrict $\pi$ to $K>0$. This keeps the marginal and density bounds.
Let $m$ be its remaining mass. If $m<e^{-H/4}$, the bound follows
from $|K|\le 4(M+C)^2$. Otherwise write $\mathbb P_*$ for the
normalized restriction and $\mathbb E_*$ for its expectation.
In particular, $\mathbb P_*\le e^R(\alpha\otimes\beta)/m$.
We can assume $R\le H/16$ by the choice of $c_C$.

### Two estimates for the observations

Work on the common column space with law $\xi$, lifting functions
by their respective projections. Its marginals ensure that all the
one-table norm and tail estimates above still hold.

First, except on a set of $\mu\otimes\nu$ mass at most $e^{-10H}$,
$\int a_x b_y\,d\xi\le C^2+1$. Indeed, for each fixed $x$, if the
bad $y$ have mass greater than $e^{-10H}$, condition $\nu$ on them.
The resulting mean of $b_y$ is at most $C$ except on a column set
of mass at most $e^{-H/2}$. The integral against $a_x$ is then
at most $C^2+M^2 e^{-H/2}$, a contradiction. Since $r_{xz}$ differs
from $a_x$ by at most $2C$ and similarly on the other side, $K$ is
bounded in absolute value by a constant depending on $C$ except
on an exponentially small event under $\mathbb P_*$. In particular
$\mathbb E_* K^2=O_C(1)$.

Second, for every row-pair law $\gamma\le e^{4H}\mu\otimes\nu$,
$$
 \|\mathbb E_\gamma a_X b_Y\|_{L^2(\xi)}
 +\|\mathbb E_\gamma a_X\|_2+\|\mathbb E_\gamma b_Y\|_2=O_C(1). \tag{6}
$$
The marginal terms follow from (1). Rows with
$\gamma_X(x)<e^{-H}\mu(x)$ contribute at most $M^2 e^{-H}$ to the
product pointwise. For the others $\gamma(\cdot\mid x)\le e^{5H}\nu$.
Replace the conditional mean of $b_Y$ by its minimum with $C$.
The error after multiplying by $a_x$ and averaging has $L^1$ norm
at most $M^2 e^{-H/2}$ and supremum at most $M^2$. The clipped part
is bounded by $C\mathbb E_\gamma a_X$. This proves (6).

### A shared observation and its information cost

Set $\delta=((1+R)\log(2M)/H)^{1/3}$, $\epsilon=\sqrt\delta$,
$n=\lceil(1+R)/\delta^2\rceil$. On the column space let
$$
 h=1+\epsilon r_{XZ},\quad g=1+\epsilon s_{YW},\quad
 D=\int hg\,d\xi=1+\epsilon^2 K .
$$
The functions $h,g$ are positive densities since the residuals are centered
and bounded below by $-2C$ and $c_C$ is small. On the restricted law
$D\ge1$. Given the labeled pair, sample $n$ independent column pairs
with density $hg/D$ relative to $\xi$. Denote the transcript by $T$,
the two labels and first $j$ observations by $H_j$, and $H_n$ by $F$.
Put
$$
 G_X=\mathbb E_*\|\mathbb E_*[a_X\mid F]-A_Z\|_2^2,\quad
 G_Y=\mathbb E_*\|\mathbb E_*[b_Y\mid F]-B_W\|_2^2.
$$

The key identity uses only probability laws. Let $D_U$ be the
averaged divergence of the transcript law relative to $\xi^n$
given $Z,W$ and the variables in $U\subseteq\{X,Y\}$. Then
$$
 I_*(X;Y\mid F)=I_*(X;Y\mid Z,W)+D_{XY}-D_X-D_Y+D_\varnothing .
$$
In $D_{XY}$ the log likelihood is the sum of the log $h$ and log
$g$ terms minus $n\log D$. The first sum has expectation at most
$D_X$ by nonnegativity of the divergence from the product law with
one-observation density $h$. The analogous assertion holds for $g$.
Also $I_*(X;Y\mid Z,W)\le I_*(X,Z;Y,W)\le R+\log(1/m)$ by comparison
with $\alpha\otimes\beta$. Consequently
$$
 n\mathbb E_*\log D\le R+\log(1/m)+D_\varnothing . \tag{7}
$$
This remains true after restriction to positive correlations, even
though the labels need no longer be conditionally independent.

To bound $D_\varnothing$ use the chain rule. The predictive density
of observation $j+1$ is $f_j=\mathbb E_*[hg/D\mid H_j]$.
Each prefix, except with probability $e^{-H}$ or less, has posterior
row-pair density at most $e^{4H}$ relative to $\mu\otimes\nu$.
Indeed discard histories with probability less than $e^{-H}$ times
the product of the two channel reference laws and $\xi^j$. On the
remaining histories the density is at most
$$
 \exp(H+R+l_X+l_Y)\,m^{-1}(C_1 M^2)^j ,
$$
where $C_1$ depends only on $C$. Here $l_X,l_Y\le H/4$ and
$n\log(C_1M^2)=O_C(\delta H)$, so the claim follows.

On those histories (6) bounds the $L^2$ norms of the posterior
averages of $|r_{XZ}s_{YW}|$ and $hg$ by $O_C(1)$.
Expand $hg$ and use $|1/D-1|\le\epsilon^2|K|$. It follows that
$$
 \mathbb E_*\|f_j-1-\epsilon\,\mathbb E_*[r_{XZ}+s_{YW}\mid H_j]\|_2^2
 =O_C(\epsilon^4).
$$
In detail, use the preceding norm bounds on the part with bounded
$K$. For the exceptional $K$ use conditional Jensen and its
exponentially small probability. Even the square of $K h g$ is
$O_C(M^8)$ there. On the exceptional histories the squared norm of
the whole expression is $O_C(M^4)$. Both errors are exponentially small.
By (4), clipping also costs exponentially little under $\mathbb P_*$
since each marginal is bounded by the original law divided by $m$.
Conditional Jensen from $F$ to $H_j$ and contraction of centering
bound the mean squared norm of the linear prediction inside the
conditional expectation by $O(G_X+G_Y)+e^{-\Omega(H)}$.
Using $\int f\log f\le\int(f-1)^2$ for a probability density gives
$$
 D_\varnothing\le O_C(n\epsilon^2(G_X+G_Y)+n\epsilon^4).
$$
In (7) use $\log(1+x)\ge x-x^2/2$ for $x\ge0$, together with
$\mathbb E_* K^2=O_C(1)$. Thus
$$
 \mathbb E_* K\le O_C\left(
 \frac{R+\log(1/m)}{n\epsilon^2}+G_X+G_Y+\epsilon^2\right). \tag{8}
$$

### Refining the two labels

To refine the first channel, start with $(X,Z)\sim\alpha$. Accept
with probability $m\,d\mathbb P_{*,XZ}/d\alpha\le1$. Upon acceptance
draw $(Y,W)$ from the restricted conditional law and generate $T$.
Retain $Z$, the flag, and on acceptance $W,T$. The acceptance
probability is $m$ and the conditional experiment is exactly the
one in (8). Therefore (5) bounds $mG_X$ by the allowed energy gain.

For precision, use as reference the first old reference law times
a fair flag. On acceptance append the **ordinary marginal law of
$W$ under $\beta$** and $\xi^n$. Given $x,z$, before drawing the
transcript the subprobability of acceptance with label $w$ is at
most $e^R\beta_W(w)$ by the original joint density bound. The extra
cost is at most
$$
 d=\log 2+R+n\log(C_1M^2)=O_C(\delta H).
$$
It fits within the budget since $l_X\le H/4$ and $\delta$ is small.
This charges no second copy of an old label cost. Interchanging
the roles gives the same bound for $mG_Y$. Hence
$m(G_X+G_Y)=O_C(\delta)$ by (5). Multiply (8) by $m$ and use
$m\log(1/m)\le1/e$, $n\epsilon^2\ge(1+R)/\delta$. This proves (3).

### General probability spaces

The finite version suffices by approximation. Approximate the table in
$L^1(\mu\otimes\lambda)$ to error $e^{-H}$ by its conditional mean on
a finite product partition, and likewise for the other table.
Finite unions of measurable rectangles approximate measurable sets
in product measure, and conditional averaging is an $L^1$ contraction.
The hypotheses pass to the partitions by lifting changes of measure.
Choose the partitions and channels separately for each table.

Lift each channel to the original rows using the row cell. Recompute
(2) with the true conditional means. Under the original labeled row
law times the column law, the residual changes in $L^1$ by at most
$4e^{-H}$, by contraction of conditional averaging and clipping and
the $L^1$ norm bound 2 for centering. Thus the expected absolute
change in the inner product is $O_C(M e^{-H})$ for every admissible
pairing by the marginal bounds, since the columns are integrated
independently of the row pair. Push the pairing and column coupling
to their cells for the finite result. This proves the claimed version
without a disintegration assumption on the input spaces.

## Consequences

### Bounded features give a two-sided statement

If one table has entries bounded by $C$, the **same predictors**
satisfy (3) with $|K|$ in place of $(K)_+$. Suppose this is the second
table. Repeat the proof on $K<0$ with $g=1-\epsilon s_{YW}$.
This is possible because $s_{YW}$ is now bounded above as well.
The denominator becomes $1-\epsilon^2 K\ge1$, the linear term has
a minus sign on the second side, and the same norms and energy gains
apply. Add the two inequalities. Uniformly bounded signed entries can
first be shifted to nonnegative entries, increasing $C$ so clipping
is inactive. Centering removes the shift.

### Recovering the Ramsey lemma

Take both row laws and the column law equal to the vertex law $\mu$
in the [edge information lemma](edge-information.md#statement).
Use the same table $a_x(i)=A_{ix}/q$ twice, with $M=1/q$, $H=k$
and the diagonal column coupling. If the original tail constant is
$C_0$, its diffuseness assumption gives (1) with $C=C_0+1$.
Indeed the bad column set has original mass at most $e^{-k}$, so
its contribution under a tilted column law is at most $M e^{-k/2}$.
The row means are at most 2. For the row subprobability take
$$
 d\pi_0(x,y)=\frac{A_{xy}}{2q}\,d\mu(x)d\mu(y).
$$
Both marginals are dominated by $\mu$ by the degree bound.
Use $R=\log(1/(2q))$ for sufficiently small $q$. The deterministic
version, rescaled by $q$, gives $\widetilde u_x=q u_x$ and
$\widetilde R_x(i)=A_{ix}-d_x-\widetilde u_x(i)$ with
$$
 \mathbb E_{x,y\sim\mu} A_{xy}
 \left(\mathbb E_{i\sim\mu}\widetilde R_x(i)\widetilde R_y(i)\right)_+
 \ \le\ O_{C_0}\left(q^3\left(\frac{\log^2(2/q)}k\right)^{1/3}\right).
$$
Here $x,y$ are independent before multiplication by $A_{xy}$. The
predictors are bounded by $(C_0+1)q$. If the original bound $C_0q$
is desired, clip the posterior means at $C_0$ directly. The original
tail assumption gives (4) with that cutoff for every finite channel
used in the proof, and all norm estimates remain valid. For
$q\ge k^{-3}$ this improves the log factor from $\log k$ to
$(\log k)^{2/3}$. The same predictor works for any nonnegative
test density in place of $A_{xy}/(2q)$ satisfying the two marginal
bounds and the joint cap. No symmetry of such a test is required.

For the [weighted deletion argument](compensated-drift.md#the-adjusted-selection)
this gives a direct log improvement. Replace $\eta$ there by
$k^{-1/3}(\log k)^{2/3}$, with the absolute factor from
$\log(2/q)\le4\log k$ absorbed into the drift constant. At
$t\ge A_0 k^{5/3}(\log k)^{2/3}$ one has $tq^2\eta\le1/(A_0 B^2)$
and $tq^3=o(1)$, where $B=1-1/e$. The diffuseness and starting
density constants in that proof are independent of $A_0\ge1$ since
$k^2/t<k^{1/2}$. Thus a sufficiently large fixed $A_0$ makes the
total increase smaller than $.2q$, enough for the same proof. In
the transfer the threshold log power consequently changes from
$2a/(a+1)$ to $2a/(3(a+1))$ with the same polynomial exponent.

### Sparse records and the importance of the density cap

Let $H$ be a large integer. There are $N=\lceil e^{20H}\rceil$ records
in each of two groups. Rows $x=(g,l)$ are uniform over those $2N$
records. A column consists of a fair group bit $b$ and $N$ independent
flags $U_l$ of success probability $2/M$, where $M=H^2$. Set
$$
 a_{(g,l)}(b,U)=M\,\mathbf1_{b=g} U_l .
$$
Each row has mean one. For row probabilities $w_{g,l}$ under the
allowed tilt, the column profile $M\sum_l w_{b,l}U_l$ has conditional
mean at most 2 given $b$. Its conditional variance is at most
$2M\max w_{g,l}\le M e^{10H}/N$. A column tilt as in (1) has
density of squared $L^2$ norm at most $e^{H/2}$. Cauchy-Schwarz
on the deviation from that conditional mean gives (1) with $C=3$.

Pair two rows independently within a shared group and match columns
identically. The row-pair density is at most 2. For distinct indices
in that group the centered inner product is 1. Revealing the group
alone predicts $2\mathbf1_{b=g}$ and reduces this inner product to
zero. Only equal indices contribute, giving mean $(M-2)/N$ after
that correction. The general theorem guarantees a single choice
working also for the other admissible pairings.

The same example rules out replacing the joint density cap by
**bounded mutual information alone** in the sparse theorem. Pair
identical rows with probability $1/H$ and use independent rows
otherwise. The mutual information is at most $\log(2N)/H=O(1)$
by convexity of divergence. But the squared norm of each centered
row is $M-1$. Even allowing different corrections on the two sides,
each bounded in absolute value by 3, the identical-row inner product
is at least $M-1-6\sqrt{M-1}-9$. Its contribution to the positive
part alone grows like $H$. This illustrates why rare, very concentrated
matches matter when entries can be large.

## Local verification

The rational diagnostic
uses a four-by-three table and a three-by-four table with unequal row
laws and randomized binary labels depending on the row indices.
It tests three column couplings with the same marginals. The independent
coupling gives zero by centering. After restricting to positive
correlations the other two couplings retain 20 and 24 labeled pairs.
With two observations, the conditional information identity in likelihood
form passed on 720 and 1,176 outcomes. The lower bounds on the
mass-weighted slack in (7), even retaining the final conditional
information, exceeded .0077 and .0050. The two separate refinement
gains were checked exactly on both examples.
job `featureinfo1216a` exited 0. These tests do not
establish the asymptotic estimates or find the optimizing channels.

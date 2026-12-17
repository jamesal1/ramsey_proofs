# Monitoring triangle density along weighted deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Common column divisor](common-column-divisor.md) · [Remaining independence target](iterated-divisor.md) · [Terminal information](terminal-edge-information.md)

**Paper draft.** The earlier supersaturation, density and channel
arguments are inputs. This calculation modifies both the prediction
objective and the deletion process. All logs are natural.

## Result and proof flow

Write $Y_j=t/(j^{3/2}\sqrt{\log t})$, $B_j=\log Y_j$ and
$$
 P_j=\frac{B_j-\tfrac12\log B_j-C_0}{2}
$$
for a sufficiently large absolute constant $C_0$. For $k,Y_k\to\infty$,
$$
 \boxed{R(k,t)\le
 \left\lceil\binom{t+k-2}{k-1}P_k^{-(k-2)}\right\rceil.} \tag{1}
$$
Use exponent $k-1$ if $t\le k^3$ or for fixed polynomial powers.
At $t\sim k^\beta$, $\beta>3/2$, the divisor is
$(\beta-1.5)(\log k)/2-\tfrac12\log\log k+O_\beta(1)$.
The [previous estimate](common-column-divisor.md) subtracts
$\log B_j$ inside $2P_j$. For the same exponent, the ratio of
unrounded bounds is $\exp[-(1/2+o(1))k\log B_k/B_k]$.
For $t\sim k^{3/2}(\log k)^\gamma$ with $\gamma>1/2$, the divisor
is $(\gamma-.5)(\log\log k)/2-\tfrac14\log\log\log k+O_\gamma(1)$.

The largest allowable common-neighbor mass is expensive in the last
$t/P_k$ pivots. To avoid paying for it on every edge, monitor the
**mean** common-neighbor mass on edges. First bias the prediction
objective toward rows supporting many triangles. Test pairs on a
triangle, with the third vertex recorded and its survivor factor
included in the column integral. This controls the triangle update.
On the ordinary edge test the mixed overlaps of a raw and a predicted
row are close in mean to the overlap of the predictions. Thus positive
signed drift requires the predicted overlap to be small whenever the
actual triangle count is small. Use the scale-dependent normalizers
from the common column argument with a shorter transcript. Finally
keep the triangle count moderate on a positive mass of paths by
tracking the cost of trimming in both estimates.

## One trimmed state

All expectations use the current law $\mu$, independently unless
otherwise indicated. Let $A$ be looped adjacency and $T=A/q$.
Assume $d_x=\mathbb E_i A_{xi}\le2q$, $1/q,C\le j^{O(1)}$,
$C\ge2$, $Cq=o(1)$, and the [graph diffuseness condition](edge-information.md#statement)
at dimension $j$ with threshold $Cq$. In particular the normalized
kernel $T$ has mean at most $2C$ under every two independent
probability tilts bounded by $e^{3j/4}$, by averaging the exceptional
set of mass at most $e^{-j}$. Put
$$
 \tau_x=\mathbb E_{y,z}T_{xy}T_{xz}T_{yz},\qquad
 \tau=\mathbb E_x\tau_x,\qquad
 \epsilon=\sqrt{\log j/j}.
$$
Looped triangles, including repeated vertices, are counted throughout.
We have $\tau_x=O(C)$ uniformly. For fixed $x$, outside a set of
$y$ of mass at most $e^{-10j}$ the overlap
$\mathbb E_i T_{xi}T_{yi}$ is at most $2C+1$. Otherwise tilt onto
the exceptional rows and apply diffuseness to the average profile.
Use $\mathbb E_y T_{xy}\le2$ and the polynomial height to conclude.

Below $P\to\infty$, $P=O(\log j)$, $\log C=O(P)$. All constants
are uniform for the fixed polynomial envelopes in the application.

### Biasing the energy without changing posterior means

For each feature table $0\le a_x(i)\le T_{xi}$ use the
[penalized channel method](terminal-edge-information.md#proof-of-the-residual-estimate).
Round $1+\tau_x/(1+\tau)$ upwards to a dyadic value $b_x$.
Then $1\le b_x\le j^{O(1)}$ and $\mathbb E b_x\le4$.
Use the prior proportional to $b_x\mu(x)$ in optimizing the energy.
Require the label to include $b_x$ and the bin of the row mean of
$a$ to precision $e^{-j/64}$. These mandatory labels have channel
cost at most $j/32$ eventually, relative to their uniform reference.
Given the label the posterior agrees exactly with that under $\mu$.

For detail, a channel of cost $l$ has conditional probabilities
dominated by $e^l$ times a fixed reference. For $l\le j$, its
energy (expected squared norm of the posterior mean) is at most
$2C+1$, and clipping at $C$ costs $e^{-\Omega(j)}$ in squared
mean. Indeed except on labels of total probability $e^{-j}$ the
posterior density relative to $\mu$ is at most
$e^{2j}\max b_x\le e^{10j}$. Use diffuseness and the row mean cap.
Optimize energy minus $32(2C+1)l/j$ to within $1/j$ among channels
retaining the mandatory labels. Comparison with those labels alone
gives cost below $j/8$. Appending a report at extra cost $d=o(j)$
therefore gains at most $O(C(1+d)/j)$ in energy, by the squared
distance identity for conditional means.

Write $p_Z$ for the clipped posterior profile at label $Z$, and
$R=a_X-p_Z$. Clipping and the mandatory mean bin imply
$$
 \mathbb E|\mathbb E_i R(i)|+
 \mathbb E_i|\mathbb E_{X,Z}R(i)|\le e^{-\Omega(j)} \tag{2}
$$
also under the original law. We use uncentered differences.
A joint sublaw of $(X,Z)$ and a report dominated on this endpoint
by $b_x$ times its original law can use the refinement bound above,
up to a factor four. Simulate it from the biased prior, dividing
the sublaw by $\mathbb E b_x$ and assigning a failure flag to
missing mass. Conditional on the label, the prior profile is
unchanged. Whenever the conditional report subdensity relative to
a fixed reference costs at most $e^d$, this bounds the integral
on success of $\|\mathbb E[R\mid Z,\text{report}]\|_2^2$
by $O(C(1+d)/j)$, including the exponentially small clipping loss.
Explicitly, if the original sublaw has report subdensity $s$ given
the row and its label, use the success subdensity $s/b_x$ at that
row and label under the biased prior. The remaining probability
goes to failure. A fair reference flag costs $\log 2$. This uses
no bound on the ratio of the largest to the smallest row weight
in the energy loss.

### A test with a marked third vertex

Take two such tables with independently generated labels given the
rows. Use one of the following subprobability tests, with densities
relative to the original independent row laws:
$$
 \pi_e=T_{xy}/2,\qquad
 \pi_3=T_{xy}T_{xz}T_{yz}/(1+\tau).
$$
The third row $z$ is a mark, absent for $\pi_e$. Both endpoint
marginals are bounded by $b_x$ or $b_y$ times the original law.
Take any functions $0\le l_z(i)\le2$ of the mark and column,
or $l=1$ without a mark. With $R,S$ the two labeled differences,
write $K=\mathbb E_i l_z(i)R(i)S(i)$. We claim
$$
 \int K_+\,d\pi\lesssim C\sqrt P\,\epsilon. \tag{3}
$$
The integral includes both labels. This works simultaneously for
all choices of the mark functions.

Here are the details of the information calculation. Write
$H,L,N,G$ for the four overlaps under $l_z\mu$, of raw with raw,
raw with predicted, predicted with raw, and predicted with predicted.
Then $K=H-L-N+G$. Except on exponentially small mass, $H\le4C+2$
by the overlap argument above. Each other overlap is at most $4C$.
Keep $K>0$ on this good set, with mass $m\ge e^{-j/8}$, smaller
mass being negligible. Normalize to a probability law.
Start the history with both labels and the mark.
Use the [product observation construction](first-common-column.md#subsequent-observations)
with raw product $l_z(i)a_x(i)a'_y(i)$ under $\mu$ and three
additional masses $8C-L,8C-N,G$. Each mass factors on the two
unknown endpoints given the history. Their total, including the raw
product, is $16C+K$. All masses are nonnegative also on recombining
the two posterior marginals. Zeros are allowed by restriction to
positive observation outcomes in the divergence identity.

Run $n=\lceil\sqrt P/\epsilon\rceil=O(\sqrt j)$ independent
observations conditional on the labeled rows and mark. Let $F_i$
be the history and $\Delta=I(X;Y\mid F_0)-I(X;Y\mid F_n)$.
The [one-observation identity](square-root-information.md#a-one-observation-information-identity)
and conditional Jensen imply
$$
 \int K_+\,d\pi\lesssim m C\Delta_+/n+
 m\mathbb E(\|\mathbb E[R\mid F_n]\|_2^2+
             \|\mathbb E[S\mid F_n]\|_2^2)+e^{-\Omega(j)}. \tag{4}
$$
Indeed the recombined normalizer is $16C$ plus the integral of
the two conditional residual means against $l_z\mu$. This integral
is bounded above by the sum of the original squared norms since
$l_z\le2$. The actual log ratio is at least a fixed constant times
$K/C$ on the retained set.

For the initial information compare to the product row and label
laws times the mark law, tilted by $T_{xz}T_{yz}$ and normalized.
The normalizer is at most four by the degree bound, and the endpoints
are independent given $F_0$ under this reference. Omit the tilt for
the unmarked test. Divergence gives
$$
 I(X;Y\mid F_0)\le\mathbb E\log T_{xy}+\log(4/m).
$$
For the final information compare to the product of the posterior
marginals tilted by $T_{xy}$. As in the [terminal argument](first-common-column.md#terminal-law-and-summation),
the joint law with history relative to independent rows times the
history reference has density at most
$m^{-1} e^{j/4+O((1+n)\log j)}$. The mark has its original law
as reference and contributes only a polynomial density factor.
Each observation has polynomial density under the reference using
equal weights for the column law and three atoms. Except on histories
of probability at most $e^{-j/8}$, both posterior densities thus
lie below $e^{3j/4}$ relative to $\mu$. Consequently
$I(X;Y\mid F_n)\ge\mathbb E\log T_{xy}-\log(2C+o(1))$.
Thus $m\Delta_+=O(P)$.

The endpoint report consists of the partner label, mark and
observations. Given one's own row and label, the subdensity of
this report is bounded by $j^{O(1+n)}$ relative to the original
partner label marginal, original mark law and observation references.
This follows by integrating out the partner with the polynomial test
bound, before normalizing the retained sublaw. The energy refinement
therefore costs $O(C(1+n)\epsilon^2)$ for the two terms multiplied
by $m$ in (4). This proves (3).

### Shorter experiment on the ordinary edge test

For the first table $a=a'=T$, the unmarked test, and $l=1$, we
need a signed estimate:
$$
 \int K\,d\pi_e\lesssim
 \epsilon\left[C/P^6+(1+\tau+C\epsilon)P^7\right]. \tag{5}
$$
First, $\int H\,d\pi_e=\tau/2$. Also both
$|\int (L-G)d\pi_e|$ and $|\int(N-G)d\pi_e|$ are
$O(C\epsilon)$. To see the first bound, refine the first label
by reporting the partner label on the edge sublaw, at additional
cost $O(\log j)$. Its conditional law is dominated by $1/q$ times
the partner label marginal. The integral of the squared posterior
mean of $R$ is $O(C\epsilon^2)$ and the squared norm of the
partner prediction is at most $2C$. Apply Cauchy–Schwarz.
The other bound follows by interchanging endpoints.
Thus if $\int K\,d\pi_e>0$, the integral of $G$ is at most
$\tau/2+O(C\epsilon)$, and
$$
 \int (1+H+L+N+G)d\pi_e=O(1+\tau+C\epsilon).
$$

In that case keep positive $K$ and split by dyadic
$U\le1+H+L+N+G<2U$ after omitting the same exceptional overlaps.
Use the preceding argument on each part with $16C$ replaced by
$4U$ and the two $8C$ terms replaced by $2U$. The two subtractions
are nonnegative on recombined endpoints since each uses only one
unknown endpoint. Take $n=\lceil1/(P^6\epsilon)\rceil$.
Report the scale as well and apply **one** refinement on the union
of the parts, using a uniform scale reference. Its cost remains
$O(C(1+n)\epsilon^2)$. For the information term with masses $m_U$,
$$
 \sum_U U m_U \log(12C/m_U)
 \lesssim P(1+\tau+C\epsilon).
$$
Indeed for $m_U\ge C^{-3}$ use $\log C=O(P)$ and the integral
bound. For smaller masses use $m\log(12C/m)=O(C^{-3}\log C)$
and $\sum U=O(C)$. This proves (5). No small upper bound on
the signed drift is needed to start the argument, only its sign.

## One pivot of the two statistics

Use the [exact survivor series](sparse-survivors.md#exact-normalization)
with the row-averaged predictions above and $s=Cq$. Thus
$g=(1-A)\sum_{a\ge0}h_a$, $0\le h_a\le s^a$, and
$g-1=-q\sum_{a\ge0}s^a R_a$ using the row-averaged differences.
All tables are dominated by $T$. By (2) the mean errors of both
marginals are exponentially small in product $L^1$. Normalize each
row of $g$ to mean one to get $f$, changing it by exponentially
little in product $L^1$. The column masses $m_i=\mathbb E_x f_x(i)$
therefore have $\mathbb E|m_i-1|\le e^{-\Omega(j)}$.
Pointwise the row divisors are at least $1-2q$, and
$0\le f\le2$, $m_i\ge1/2$ eventually. For each row
$\mathbb E_i f_x(i)^2\le1+d_x+O(Cq^2)$, since the corrections
on allowed entries are $O(Cq)$ with mean absolute value $O(q)$
by the predictor mean cap. These pointwise bounds do not require
exponentially small errors for individual rows.

Choose $i\sim\mu$ and update to $\mu'(x)=\mu(x)f_x(i)/m_i$.
For any products of up to three factors against polynomially bounded
kernels we may omit the column normalizers and replace $f-1$ by
$g-1$ in differences, at exponentially small expected cost.
Write $p=\mathbb E T_{xy}$. With primes for the new law,
(3)–(5) give, up to exponentially small errors,
$$
 \begin{aligned}
 \mathbb E p'-p &\lesssim q^2\epsilon
 [C/P^6+(1+\tau+C\epsilon)P^7+s C\sqrt P],\\
 \mathbb E (1+\tau') &\le (1+\tau)(1+O(q^2 C\sqrt P\epsilon)).
 \end{aligned} \tag{6}
$$
For the edge use (5) only on the first pair of series terms,
then (3) on the geometric tail. For the triangle put $h_x=f_x(i)-1$
temporarily. The exact identity
$$
 f_x f_y f_z-1-h_x-h_y-h_z=h_xh_y f_z+h_xh_z+h_yh_z
$$
uses the marked test (3) with $l_z=f_z$ or $1$ after averaging
over $i$. The mark factor is a fixed function of $z,i$ at the
current law, even when constructed from the same predictors.
In both calculations the linear terms vanish by row normalization.
Independent private labels give the deterministic averaged products
by integration, and (3) bounds their positive parts by Jensen.

## Stopping and trimming

Use a row of the [common column induction](common-column-divisor.md#two-uses-of-deletion),
$t\le j^3$, $1\ll P\le P_j$, $q=Pj/t$, $n$ the tested order.
Freezing $P=P_k$ in the induction is allowed. The earlier
supersaturation and [short clique bound](dense-short-cliques.md)
with $B_j$ use only their existing, weaker deletion inputs.
Recompute the remaining target $\max(t-v,\lceil t/P\rceil)$
at pivot $v$ as in [the changing target proof](iterated-divisor.md).
We use the same size, initial degree and link caps there.
Set $u_v=Pv/t$, $w_v=P-u_v$ and
$$
 \lambda_v=n\exp[-10j-(1+.3/P)qv],\quad
 F_v=p+\lambda_v\sum_x\mu(x)^2,\quad
 H_*=1+.1/P .
$$
Initially $F_0\le1+1/(nq)+e^{-10j}$. As long as $F_v\le H_*$
the squared mass is at most $e^{(12+u_v)j}/n$ and $\lambda_v>1/q$,
using $\log n\ge j(\log(t/j)-\log P-O(1))$.
Thus the same diffuse test holds with
$$
 C=C_v=C_2(1+w_v)e^{2u_v},\qquad
 P^{1/2}e^{2P}/Y_j\le e^{-C_0}/\sqrt2.
$$
Indeed the tested law deficits are at most $u_v+\log(1+w_v)+O(1)
\le P+O(1)\le B_j$. We have $Cq=o(1/P)$ uniformly since
$q=P/(Y_j\sqrt{j\log t})$. The same bound at $v=0$ and the overlap
argument give $1+\tau_0=O(P)$.

Stop unsuccessfully at $F_v>H_*$ or $\tau>e^P$.
Stop successfully after $t$ pivots if neither failure occurs.
Otherwise trim positive atoms of degree above $(1+.2/P)q$ one
at a time until none remain, checking the stops after each trim.
This process is finite since the support decreases strictly in each
trim and cannot collapse to a singleton under the invariant.
Let $D$ be the product of retained masses $1-z$ over trims so far,
initially one. Use credit $D(H_*-F_v)_+$. At a trim of weight $z$
and degree $d$ the new potential is
$$
 F'_v=\frac{F_v-2zd/q+(1/q-\lambda_v)z^2}{(1-z)^2}.
$$
Thus $H_*-F'_v\ge(H_*-F_v)/(1-z)^2$ and the credit cannot decrease.
Also $D^3(1+\tau)$ cannot increase under trimming since the
triangle kernel is nonnegative.

At a pivot, the squared mass term in $F$ does not increase in
expectation except for an exponentially small error. Indeed the
second moment bound is at most $1+(1+.3/P)q$ and the exponential
decay pays this. Omitting $m_i^{-2}$ costs exponentially little
even after multiplying by $\lambda_{v+1}$, since
$\lambda_{v+1}\sum\mu^2\le H_*$ before the pivot and $f\le2$.
Hence (6) bounds the expected decrease of credit, using
$(H_*-F')_+\ge H_*-F'$.
There are at most $t$ such steps on any path. Trims have a
deterministic sign in both estimates, so no expectation error is
multiplied by the potentially much larger number of atoms.

For clarity $q^2\epsilon\le P^2/(tY_j)$ and
$\sum_{v<t} C_v=O(te^{2P}/P)$ by geometric summation.
Over the whole stopped process the first line of (6) therefore
costs at most
$$
 O\left(\frac{Pe^{2P}}{Y_j}
 [P^{-6}+P^7\epsilon+\sqrt P\max_v C_v q]
 +\frac{P^9(1+e^P)}{Y_j}\right)=o(1/P). \tag{7}
$$
Here $P=O(\log j)$, $\max C_v q=O(\sqrt{P/(j\log t)})$ and
$Y_j\ge\sqrt{2P}e^{2P+C_0}$. The terminal expected credit
is at least $.09/P$ eventually.

By the second line of (6) and the trim inequality, terminal
$D^3(1+\tau)$ has expectation at most
$$
 O(P)\exp[O(P^{3/2}e^{2P}/Y_j)]\le e^{P/2}
$$
for $C_0$ sufficiently large. This follows by multiplying the
deterministic growth bounds once per pivot, freezing stopped paths.
Failures at $F_v>H_*$ have zero credit. Those at $\tau>e^P$
with $D<P^{-2}$ contribute at most $H_*P^{-2}$, and for larger
$D$ their probability is at most $P^6 e^{-P/2}$ by Markov.
Thus some positive credit reaches $t$ independent pivots, a
contradiction. This argument uses the same pivot law for both
statistics.

## Transfer and checks

The [previous seed and induction](common-column-divisor.md#two-uses-of-deletion)
are unchanged since $P_j$ decreases in $j$,
$P_j\le.375\log(t/j)$ on active rows and $P_k\le.5\log t$.
The binomial link caps and degree comparison do not depend on the
triangle stop. The same argument therefore proves (1) and preserves
the [book and join products](iterated-divisor.md#product-book-and-join-versions)
with the new $P_j$ on active rows.

The triangle identity counts repeated vertices correctly because
the draws are independent with replacement. On a union of $1/q$
equal looped cliques, $p=1$ and $\tau=1/q$. This illustrates why
a bound on degrees alone would not initialize the triangle monitor.
The argument uses the diffuse hypothesis at initialization and
the separate stop later. The marginal and arithmetic checks here
are on paper. No formal or machine verification is claimed.

The leading power and threshold retain the same square root of a
logarithm. With the present triangle bound the total log growth
budget is of order $P^{3/2}e^{2P}/Y_j$ and only order $P$ is
available. Further progress could come from a smaller information
cost for the triangle test, or from bounding its overlap distribution
rather than its worst allowed overlap.

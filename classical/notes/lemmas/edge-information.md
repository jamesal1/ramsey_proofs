# Controlling the correlation on a random edge

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Application to Ramsey numbers](compensated-drift.md) · Proof flow

Mathematical draft, outside Lean. The question is how to replace the
change in density caused by deleting a whole neighborhood. The lemma
below produces small corrections indexed by the pivot and the surviving
vertex. It is local to one graph and one vertex distribution. All
probability spaces are finite. Logs and information are in nats.

The [graph-free version](feature-information.md) selects the predictor
before the row pairing is given. It also controls the positive part
and [improves the logarithmic factor](feature-information.md#recovering-the-ramsey-lemma).
The [square-root proof](square-root-information.md) further improves
the [edge estimate](square-root-ramsey.md#specializing-the-information-lemma)
to $\eta=\log(2/q)/\sqrt k$ under the hypotheses below.

## Statement

Let $\mu$ be a probability distribution on the vertices, and let
$A_{ix}=A_{xi}\in\{0,1\}$ allow diagonal entries. Let $k\to\infty$,
$k^{-3}\le q=o(1)$, $d_x=\mathbb E_{i\sim\mu} A_{ix}\le 2q$ on the
support, and $p=\mathbb E_\mu d_x$. Assume that for a fixed $C\ge2$
every law $\nu\le e^{10k}\mu$ satisfies
$$
 \mu\{i:\mathbb E_{x\sim\nu} A_{ix}>Cq\}\le e^{-k}. \tag{1}
$$
Inequalities between measures are pointwise. Set
$\eta=k^{-1/3}\log k$. There exist functions $u_x(i)$ with
$\mathbb E_{i\sim\mu}u_x(i)=0$, $|u_x(i)|\le Cq$, such that, writing
$R_x(i)=A_{ix}-d_x-u_x(i)$,
$$
 \mathbb E_{x,y,i\ {\rm iid}\ \mu} A_{xy} R_x(i) R_y(i)
       \le O_C(\eta q^3). \tag{2}
$$
No centering over $x$ is required. When $p<q^5$ take $u=0$, using
$|R_x|\le1$. Henceforth $p\ge q^5$. All constants below may depend
on $C$. Errors exponentially small in $k$ absorb any polynomial in
$1/q$ used here.

The proof refines a randomized label of one vertex. The samples
used to refine the label can depend on an auxiliary neighbor. The
actual pivot for the deletion step is drawn separately.

## Two consequences of diffuseness

Write $a_x(i)=A_{ix}/q$, and take norms and inner products over
$i\sim\mu$.

* Except on a set of $\mu\otimes\mu$ mass at most $e^{-k}$,
  $\langle a_x,a_y\rangle\le 2C+1$. Indeed if $d_x\le q^2$ the
  bound 1 holds. Otherwise apply (1) to the law of $i$ with density
  $A_{ix}/d_x$ to bound the set of exceptional $y$.
* For any joint law $\pi(x,y)\le e^{4k}\mu(x)\mu(y)$,
  $$
  \left\|\mathbb E_\pi a_x a_y\right\|_2^2=O(1),\qquad
  \left\|\mathbb E_\pi a_x\right\|_2^2+
  \left\|\mathbb E_\pi a_y\right\|_2^2=O(1). \tag{3}
  $$
  Products of functions of $i$ are pointwise. The marginal estimates
  follow from (1). Positions with $\pi_X(x)<e^{-k}\mu(x)$ cost at
  most $e^{-k}/q^2$ pointwise in the product. For the others,
  $\pi(\cdot\mid x)\le e^{5k}\mu$. By (1), the conditional expectation
  of $a_y(i)$ is at most $C$ except on an $i$-set of mass $e^{-k}$
  or less for each $x$. Thus the product mean is bounded by
  $C\mathbb E_\pi a_x$ plus a nonnegative error of $L^1$ norm at most
  $2e^{-k}/q^2$ and supremum at most $2/q^2$. This proves (3).
  The conditional argument matters since the two vertices can be
  dependent.

## Labels and energy

A channel assigns a label $Z$ to $X\sim\mu$ with probabilities
$P(z\mid x)$. For each stage we keep a reference probability law
$\rho$ with
$$
 P(z\mid x)\le e^b\rho(z),\qquad b=o(k). \tag{4}
$$
Start with a constant. For a label of positive probability let
$B_z=\mathbb E[a_X\mid Z=z]$ and let $\widehat B_z=\min(B_z,C)$.
Zero probability labels may be dropped. Put
$$
 \mathcal E=\mathbb E\|B_Z\|_2^2,\qquad
 r_{xz}=\mathcal P(a_x-\widehat B_z),\qquad
 \mathcal P f=f-\mathbb E_\mu f .
$$
We have $\mathcal E=O(1)$ and
$\mathbb E\|B_Z-\widehat B_Z\|_2^2\le e^{-\Omega(k)}$.
In fact labels of probability less than $e^{-k}\rho(z)$ have
combined probability at most $e^{-k}$. All others have posterior
density relative to $\mu$ at most $e^{k+b}$, so (1) applies.
Also $r_{xz}\ge-2-C$ and $|r_{xz}-a_x|\le 2+C$.

Sample an ordered edge with probability $\mu(x)\mu(y)A_{xy}/p$,
and draw $Z,W$ independently given $X,Y$ using the current channel.
Use $\mathbb E_E$ for this experiment and its subsequent samples.
Set
$$
 K=\langle r_{XZ},r_{YW}\rangle,\qquad
 h_{xz}=1+\epsilon r_{xz},\qquad \epsilon=\sqrt\eta.
$$
For large $k$, $h\ge1/2$, and each $h$ has mean one under $\mu$.
Since $\mathbb E_\mu a_x\le2$ and $a_x\ge0$, $K$ differs from
$\langle a_X,a_Y\rangle$ by $O(1)$. The first consequence of (1)
and $p\ge q^5$ give $\mathbb E_E K^2=O(1)$ and $K\ge-O(1)$.
In particular $D=1+\epsilon^2 K$ is at least $1/2$ eventually.

## Sampling the two endpoints together

Given the edge and labels, draw a transcript $T=(I_1,\ldots,I_s)$
of $s=\lceil\eta^{-2}\log k\rceil$ independent indices with common law
$$
 L(i\mid X,Y,Z,W)=\mu(i)\frac{h_{XZ}(i)h_{YW}(i)}{D}. \tag{5}
$$
The denominator is exact by centering. Let $H_j=(Z,W,I_1,\ldots,I_j)$
and $H=H_s$. Define
$$
 G=\mathbb E_E\|\mathbb E_E[a_X\mid H]-B_Z\|_2^2 .
$$
The expression for $Y,W$ is equal by symmetry. We prove
$$
 \mathbb E_E K\le O\left(\frac{\log(1/p)}{s\epsilon^2}
                           +G+\epsilon^2\right). \tag{6}
$$

First, the information identity conditional on $Z,W$ gives
$$
 s\mathbb E_E\log D
 \le I_E(X;Y\mid Z,W)
      +\mathbb E_E {\rm KL}(\mathcal L_E(T\mid Z,W)\Vert\mu^s). \tag{7}
$$
Here is the sign check. Write $D_U$ for the expected divergence of
the transcript from $\mu^s$ given $Z,W$ and the variables in $U$.
Then
$$
 I_E(X;Y\mid H)=I_E(X;Y\mid Z,W)+D_{XY}-D_X-D_Y+D_\varnothing .
$$
In $D_{XY}$ the log likelihood is the sum of the two log $h$ terms
minus $s\log D$. The expected first sum is at most $D_X$, by
nonnegativity of divergence from the product law with density
$\prod_j h_{XZ}(I_j)$ relative to $\mu^s$. Likewise for $Y$.
Drop the nonnegative final information. Also
$I_E(X;Y\mid Z,W)\le I_E(X,Z;Y,W)=I_E(X;Y)\le\log(1/p)$.
The last bound compares the edge law with $\mu\otimes\mu$.

We next bound the last term in (7). For every prefix $H_j$, except
with probability at most $e^{-k}$, the posterior law of $(X,Y)$
is bounded by $e^{4k}\mu\otimes\mu$. Indeed use the reference law
$\rho\otimes\rho\otimes\mu^j$ on histories and discard histories of
probability below $e^{-k}$ times reference. On the rest the posterior
density is at most
$$
 e^{k+2b}p^{-1}(C_1/q^2)^j
$$
for a fixed $C_1$, by (4) and (5). Its log is $k+o(k)$.
In particular (3) applies to these histories without requiring
the individual observed indices to have large mass.

For $j<s$, the conditional density of $I_{j+1}$ relative to $\mu$
is $f_j=\mathbb E_E[h_{XZ}h_{YW}/D\mid H_j]$. We claim that
$$
 \mathbb E_E\|f_j-1-\epsilon\mathbb E_E[r_{XZ}+r_{YW}\mid H_j]\|_2^2
       = O(\epsilon^4). \tag{8}
$$
Expand the numerator first and use $|1/D-1|\le2\epsilon^2|K|$.
The product term $\epsilon^2\mathbb E_E[r_{XZ}r_{YW}\mid H_j]$
has norm $O(\epsilon^2)$ on the good histories by (3), since the
deviations from $a_X,a_Y$ are bounded. The normalization term is
bounded in absolute value by
$2\epsilon^2\mathbb E_E[|K|h_{XZ}h_{YW}\mid H_j]$.
On $|K|\le C_2$ for a sufficiently large fixed $C_2$, (3) bounds
its norm by $O(\epsilon^2)$ as well. The remaining part has exponentially
small expected squared norm by conditional Jensen, since
$\Pr_E(|K|>C_2)\le e^{-k}/p$ and the integrands are polynomially
bounded. The exceptional histories cost exponentially little for
the same reason.

For the linear term, conditional Jensen and $H_j\subset H$ in the
sense of information give
$$
 \mathbb E_E\|\mathbb E_E[r_{XZ}\mid H_j]\|_2^2
 \le 2G+e^{-\Omega(k)} .
$$
Indeed $\mathcal P$ is a contraction, and passing from the vertex
experiment to the edge experiment weights each $x$ by $d_x/p$,
at most $2q/p$, so the clipping error stays negligible. The same
bound holds at the other endpoint. By the chain rule and
$\int f\log f\,d\mu\le\|f-1\|_2^2$ for a probability density,
$$
 D_\varnothing\le O(s\epsilon^2 G+s\epsilon^4).
$$
Finally $\mathbb E_E\log D\ge \epsilon^2\mathbb E_E K-O(\epsilon^4)$
by the second moment of $K$ and $\epsilon^2K\ge-1/2$. Substitution
in (7) proves (6).

## Refinement and the bound on the corrected drift

Refine $Z$ to $Z'$ by the following channel under the original law
$X\sim\mu$. After drawing $Z$, with probability $d_X/(2q)$ generate a
neighbor $Y$ with law $\mu(y)A_{Xy}/d_X$, then $W$ and the transcript
as above, and retain $(Z,W,T)$ with a success flag. Otherwise retain
$Z$ and a failure flag alone. At $d_X=0$ use failure. Success has
probability $p/(2q)$ and its conditional law is exactly the edge
experiment. By the squared-norm identity for conditional expectations,
$$
 \mathcal E'-\mathcal E
 =\mathbb E\|\mathbb E[a_X\mid Z']-B_Z\|_2^2
 \ge \frac{p}{2q} G . \tag{9}
$$
For (4) use the reference which gives each flag half the mass, with
$\rho$ on failure and $\rho\otimes\mathcal L(W)\otimes\mu^s$ on
success. Here $\mathcal L(W)$ is the old label law for an independent
vertex sampled from $\mu$. Given $x,z$, the mass of a success with
label $w$, before drawing $T$, is at most $\mathcal L(W=w)/(2q)$.
Thus the new $b$ increases by at most
$\log(2/q)+s\log(C_1/q^2)$. Only the first label requires the old
allowance $b$. This avoids doubling that allowance.

Perform $m=\lceil1/\eta\rceil$ refinements. The final allowance is
$O(ms\log k)=O(k/\log k)=o(k)$, justifying (4) throughout.
The energy is bounded, so some stage has increment $O(\eta)$.
At that stage (6) and (9) give
$$
 p\,\mathbb E_E K\le O(p\eta+q\eta)=O(q\eta).
$$
Use $u_x=q\,\mathbb E[\mathcal P\widehat B_Z\mid X=x]$.
It is centered and bounded by $Cq$. Independent endpoint labels
make the left side of (2) exactly $q^2p\,\mathbb E_E K$. This
finishes the proof of (2).

## Local verification

The diagnostic
uses the five- and six-cycles and the seven-cycle with one chord, all
with loops. It tests two-index transcripts and a randomized binary
starting label with uniform or unequal vertex weights. Across 440
histories and 8,600 edge, label and transcript combinations it checked
the likelihood identity preceding (7) on each outcome, and the
inequality including the final information term on each graph.
It also checked the refinement energy identity, the edge correlation
normalization and the adjusted weight expansion. The arithmetic uses
fractions and rational lower and upper bounds on logarithms. The
smallest certified information slack exceeded .015.
job `edgeinfo1216a` exited 0. The tests concern algebra
at a single refinement and selection, outside the asymptotic regime.

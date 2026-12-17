# The square-root rate is sharp for bounded features

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Two tables](feature-information.md) · [Square-root upper bound](square-root-information.md)

**Mathematical draft.** This example tests the size of the error in
the abstract prediction theorem. It makes no lower-bound claim about
Ramsey numbers or about predictors without an information budget.

See the [prior work comparison](hilbert-prior-art.md#what-remains-distinct)
for the earlier Boolean-cube lower bound on covariance loss and the
scope of the optimality claim here.

## Result

For every real $H\ge1$ take $d=\lceil256H\rceil$. A row is a uniform
sign vector $X\in\{-1,1\}^d$, the column is uniform on $[d]$, and
$a_x(i)=1+x_i$. Thus $M=C=2$ works even under arbitrary changes of
both laws. Use two copies of this table and the identical column matching.

Let the two randomized labels be chosen by any channels, possibly
different, satisfying $I(X;Z),I(Y;W)\le3H$. The likelihood bound
$P(z\mid x)\le e^{H/4}\rho(z)$ implies $I(X;Z)\le H/4$ by averaging
the divergence to $\rho$. Even the alphabet bound $\lceil e^{2H}\rceil+1$
alone suffices. The prediction is the conditional mean as in the
two-table theorem. Clipping at 2 does nothing.

For every $0\le R\le H$ there exists a **probability coupling** of the
two uniform row laws, of density at most $e^R$ relative to independent
rows, such that
$$
 \boxed{\displaystyle
 \mathbb E(K)_+\ \ge\ c\sqrt{\frac{1+R}{H}}}
$$
for an absolute $c>0$. Here $K$ is the inner product of the centered
residuals using the uniform column law. The assertion holds both for
the deterministic averaged corrections and for independent randomized
labels conditional on the coupled rows. The coupling below is independent
of the two channels. In particular, already $R=0$ rules out a better
power of $H$. For bounded $M$ this matches the [square-root bound](square-root-information.md#statement)
up to constants in its stated range.

## What a label can explain

Write $P$ for orthogonal projection off the all-ones vector in
$\mathbb R^d$ and use ordinary Euclidean norms. Put
$$
 m_Z=\mathbb E[X\mid Z],\qquad
 f(x)=P(x-\mathbb E[m_Z\mid X=x])
$$
and define $g$ from $Y,W$ likewise. We prove the bound for
$K=f(X)\cdot g(Y)/d$. The labeled version follows by Jensen, since
the labels are drawn independently given the row pair.

For a sign of mean $u$, divergence from a fair sign is at least
$u^2/2$ (the divergence has second derivative $1/(1-u^2)$ and
vanishes to first order at zero). The entropy of a vector is at
most the sum of its coordinate entropies. Consequently
$$
 \mathbb E\|m_Z\|^2\le 2I(X;Z)\le6H,\qquad
 \mathbb E\|f(X)-PX\|^2\le6H. \tag{1}
$$
Both $f,g$ have mean zero, norm at most $2\sqrt d$ and covariance
matrix at most the identity. Indeed for $U=v\cdot PX$ set
$V=\mathbb E[U\mid Z]$. Then
$$
 \mathbb E(v\cdot f(X))^2
 =\mathbb E U^2-2\mathbb E V^2+\mathbb E(\mathbb E[V\mid X])^2
 \le\|v\|^2.
$$

## A useful family of couplings

Use subscript 0 for independent uniform rows. For $0\le\theta\le1$
let the row-pair density be
$$
 L_\theta(x,y)=\prod_{i=1}^d (1+\theta x_i y_i).
$$
This gives two uniform marginals. Given $X$, the coordinates of $Y$
are independent with means $\theta X_i$. On any nonempty subset
$S$ the sign monomial $\prod_{i\in S}Y_i$ thus has conditional mean
$\theta^{|S|}\prod_{i\in S} X_i$. These monomials together with the
constant are an orthonormal basis by independence and dimension.
Hence conditional averaging has norm at most $\theta$ on mean-zero
functions, also for vector-valued functions by summing squares.

Write $\mathbb E_\theta$ for this coupling. Since
$\mathbb E_\theta PX\cdot PY=\theta(d-1)$, replace $PX$ by $f(X)$
and then $PY$ by $g(Y)$. By (1), the operator bound and the
covariance bounds each replacement costs at most $\theta\sqrt{6Hd}$.
It follows that
$$
 \mathbb E_\theta K\ge
 \theta(1-1/d-2\sqrt{6H/d})\ge\theta/2. \tag{2}
$$

## Independent rows already force a positive error

Differentiate the finite product in (2) at zero from the right.
Since $\mathbb E_0K=0$, this gives
$\mathbb E_0[K(X\cdot Y)]\ge1/2$. By Cauchy-Schwarz and the
covariance bounds,
$$
 1/(4d)\le\mathbb E_0 K^2\le1/d .
$$
For the upper bound condition on $X$ and use
$\mathbb E\|f(X)\|^2\le d$. Also
$\mathbb E(v\cdot g(Y))^4\le 48\|v\|^4$ for each fixed vector $v$.
Indeed $(a-b)^4\le8(a^4+b^4)$, both conditional averages contract
the fourth moment, and expanding independent signs gives
$\mathbb E(v\cdot PY)^4\le3\|v\|^4$. Taking $v=f(X)$ gives
$\mathbb E_0 K^4\le768/d^2$. Hölder now yields
$$
 \mathbb E_0(K)_+=\tfrac12\mathbb E_0|K|
 \ge\frac{(\mathbb E_0 K^2)^{3/2}}{2(\mathbb E_0 K^4)^{1/2}}
 \ge\frac{1}{16\sqrt{768d}} .
$$
This proves the result for $0\le R\le8$.

## Matching the dependence on the density bound

For $8\le R\le H$ choose $\theta=\sqrt{R/(12d)}$.
Put $B=\{L_\theta>e^R/2\}$ and $b=\mathbb E_0 L_\theta\mathbf1_B$.
Use the density
$$
 L'=L_\theta\mathbf1_{B^c}+b.
$$
Every row and every column loses the same mass $b$ because the law
of $(X_iY_i)_{i\le d}$ under independence is uniform even conditional
on either endpoint. Thus $L'$ preserves both marginals and is at most
$e^R$. Since $\mathbb E_0 K=0$, the constant replacement term does
not change the signed expectation. The loss on the removed part is
at most
$$
 \sqrt{\mathbb E_0 K^2\,\mathbb E_0[L_\theta^2\mathbf1_B]}
 \le \sqrt{\frac{2e^{-R}}{d}(1+3\theta^2)^d}
 \le \sqrt{2/d}\, e^{-3R/8}\le\theta/4.
$$
Here $\mathbb E_0 L_\theta^3=(1+3\theta^2)^d$ by independence.
By (2) the new signed expectation is at least $\theta/4$, and the
positive part is at least as large. This completes the proof.

The construction uses only bounded features. It leaves open whether
the factor $\sqrt{\log(2M)}$ is necessary when $M$ grows, and whether
additional structural hypotheses in a particular application can
give a smaller error.

## Sharpness for a menu of tests

The $\log L$ cost in the [Hilbert space result](hilbert-information.md#choosing-a-test-after-seeing-both-samples)
is necessary even for independent rows. Use $X/\sqrt d,Y/\sqrt d$
and write $F=X-\mathbb E[m_Z\mid X]$ and $G=Y-\mathbb E[m_W\mid Y]$
without projecting off constants. Set
$$
 a_i=\mathbb E[X_iF_i]=1-\mathbb E[(m_Z)_i^2],\qquad
 b_i=\mathbb E[Y_iG_i]=1-\mathbb E[(m_W)_i^2].
$$
These numbers belong to $[0,1]$ and (1) implies
$\sum_i a_i b_i\ge d-12H$.

For $L\ge2$ partition the coordinates into
$q=\min(d,\lfloor\log_2 L\rfloor)$ blocks of nearly equal sizes.
Choose independent fair signs $D_i$ once. Use the $2^q$ bilinear
forms obtained by multiplying coordinates by $D_i$, then by one
additional sign per block, and taking the inner product. All have
norm one. For each pair choose each block sign as the sign of
$\sum_{i\text{ in block}}D_i X_iY_i$ with positive tie breaking.
Averaging over the initial signs conditional on the rows, the final
multiplier of coordinate $i$ in a block of size $s$ has expectation
$$
 X_iY_i\cdot\frac{\mathbb E|\epsilon_1+\dots+\epsilon_s|}{s}
 \ \text{ for independent fair signs }\epsilon_j .
$$
This follows by symmetry of the $s$ products. The factor multiplying
$X_iY_i$ is at least $1/\sqrt{3s}$ by the second and fourth moments
of a sign sum and Hölder. By independence of the rows the expected
signed test on the residuals is therefore at least
$$
 \frac{\sum_i a_i b_i}{d\sqrt{3\lceil d/q\rceil}}
 \ge c'\sqrt{q/d}.
$$
Some fixed choice of the $D_i$ achieves at least this much expected
maximum absolute test value. For $L=1$ use the independent example
above. Taking the larger of this obstruction and the single-test
coupling obstruction proves sharpness up to constants for every
$R,L$ under the mutual information budget $R$.

## Local checks

The rational check
uses two different noisy sign channels on 1,024 pairs of five-dimensional
rows. It verifies the slope $18/25$, the second and fourth moment
inequalities and preservation of both marginals after replacing mass
$81/128$. This small instance tests identities only. At $H=12$, $d=3072$,
$R=9$ the exact binomial sum verifies the cubic identity and the tail
bound even with the smaller cap $(8/3)^9$. job
`featurelower1216a` exited successfully.

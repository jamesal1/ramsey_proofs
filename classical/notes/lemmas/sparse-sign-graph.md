# A sparse graph obstruction for prediction by labels

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Survivor bounds](sparse-survivors.md) · [Sign vectors](feature-lower-bound.md)

Mathematical draft. We make the row pairing **the edges of the same
sparse graph** that supplies both feature rows. The lower bound is for
the signed average used in deletion. It survives centering, regularity,
and the diffuse density bound. On exactly these graphs a correction
using the edge probabilities achieves exponentially smaller error.
This distinguishes a restriction on predictors from a restriction
on possible survivor weights.

## Result

Fix constants $B,L\ge1$. Let $q=o(1)$ with $kq\to\infty$, for instance
$q=k^{-1/3}$. For every sufficiently large $k$ there is a looped
regular undirected graph with uniform vertex law $\mu$, degree fraction
$p=(1+o(1))q$ and the [diffuseness bound](edge-information.md#statement)
with $C=2$. It can have order at least $\exp(k\log k)$.
Write $T=A/q$ for normalized adjacency. Use the usual integral
operator convention, so $J$ with all entries one projects onto constants.

For any channel $Z$ from a vertex $X$ with $I(X;Z)\le Lk$, take any
functions $b_z(i)$ bounded in absolute value by $B$, and put
$U_x(i)=\mathbb E[b_Z(i)\mid X=x]$. With $P=I-J$ and
$F=(T-U)P$ we have
$$
 \boxed{\displaystyle
 \mathbb E_{x,y}(T_{xy}-p/q)\langle F_x,F_y\rangle
 \ \ge\ c_{B,L}/\sqrt k .} \tag{1}
$$
The same lower bound applies if $F$ is changed by any $o(1)$ in
Hilbert-Schmidt norm. Adding back $p/q$ can only increase the left
side. This class includes the clipped averaged predictors of the
[square-root theorem](square-root-information.md) since their
likelihood budget bounds mutual information. It even allows arbitrary
bounded predictions from those labels.

For $F=(1-f)/q$ with row means of $f$ equal to one, multiplying (1)
by $q^3$ gives the lower bound on
$$
 \mathbb E_i\big[m_i^2(p(\mu_i)-p)\big],\qquad
 m_i=\mathbb E_x f_x(i),\quad \mu_i(x)=\mu(x)f_x(i)/m_i .
$$
Indeed the two linear terms vanish upon averaging. The conclusion
applies to the [original adjusted selection](compensated-drift.md#the-adjusted-selection),
whose mask correction after division by $q$ is $O_B(A_{xi}+q)$
and hence $O_B(\sqrt q)$ in Hilbert-Schmidt norm. It also applies
to [exact normalization](sparse-survivors.md#exact-normalization),
since the terms after the first have total norm $O_C(q/\sqrt q)$
and $m_x^{-1}=1+O_C(q)$ there. This concerns the averaged proof.
It does not bound the best individual pivot from below.

## Construction

Choose $d=\lceil D k\rceil$ with $D$ large depending on $B,L$.
Take the group of $m$ independent signs with coordinatewise product,
$m\ge d$, $m\ge 400 k$ and $m\ge 2 k\log k$. Its size is $n=2^m$.
Write $x_j$ for the first $d$ coordinates of a vertex $x$. Define
$$
 W_{xy}=1+\tfrac12\sin\left(d^{-1/2}\sum_{j=1}^d x_j y_j\right).
$$
For each group element $z$ other than the identity, independently
sample a bit of mean $qW_{1z}$. Set the identity bit to one.
Put $A_{xy}$ equal to the bit at $z=xy$. This gives a symmetric
regular looped graph.

There is a realization for which
$$
 \|T-W\|_{\rm op}\le e^{-30k},\qquad
 \left\|\frac{T-W}{1-qW}\right\|_{\rm op}\le e^{-30k}, \tag{2}
$$
with entrywise division. Indeed the sign monomials on the $m$
coordinates are an orthonormal basis. For each kernel depending on
$xy$ its eigenvalue on a monomial $\chi$ is the average of the
kernel at $(1,z)$ times $\chi(z)$. For either error kernel this is an
average of independent centered variables bounded by $2/q$, apart
from the identity term of size at most $2/(nq)$ after averaging.
The fourth moment of the centered average is at most $64/(n^2q^4)$
by expansion, since a nonzero term has each index at least twice.
A union bound over $2n$ eigenvalues with threshold $e^{-30k}/2$
has failure probability $O(e^{120k}/(n q^4))=o(1)$.

The constant eigenvalue gives $|p/q-1|\le e^{-30k}$. For any row
density $r\le e^{10k}$ of mean one, $\|r\|_2\le e^{5k}$ and
$Wr\le3/2$. Hence $\mu\{Tr>2\}\le4e^{-50k}$. This proves the
required diffuse estimate. The second bound in (2) gives
$O(e^{-30k}/q)$ normalized absolute error using the
[direct model weights](sparse-survivors.md#a-graph-model-that-bypasses-the-label-budget).
Here the columns of those weights also have mean one by symmetry,
so the same estimate holds after subtracting the baseline density.

## The signed lower bound

Let $\Pi$ project onto the $d$ coordinates $x_j$, and set
$H(x,i)=\sum_{j\le d}x_j i_j/\sqrt d$. This kernel is $\Pi/\sqrt d$
and $\|H\|_{\rm HS}=1$. For $\theta=1/\sqrt d$, write the complex
exponential of the phase in $W$ as
$\prod_{j\le d}(\cos\theta+\mathrm i x_j y_j\sin\theta)$.
Taking imaginary parts shows that the linear eigenvalue is
$$
 \lambda=\tfrac12\sin\theta(\cos\theta)^{d-1},\qquad
 \sqrt d\lambda\longrightarrow\tfrac12 e^{-1/2}>1/4 .
$$
All remaining nonconstant eigenvalues have absolute value at most
$d^{-3/2}$, because the next odd degree is three. Therefore
$$
 T-(p/q)J=\lambda\Pi+E,\qquad
 \|E\|_{\rm op}\le d^{-3/2}+2e^{-30k}.
$$

The label cannot reconstruct the linear part. Put
$v_j(Z)=\mathbb E[X_j\mid Z]$. Independence of the original signs,
subadditivity of conditional entropy, and divergence from a fair sign
being at least half the squared mean give
$\sum_{j\le d}\mathbb E v_j^2\le2 I(X;Z)\le2Lk$.
Thus by Cauchy-Schwarz and orthogonality of the column signs,
$$
 |\langle H,U\rangle_{\rm HS}|
 = \left|\mathbb E_{Z,i} b_Z(i)\sum_{j\le d}v_j(Z)i_j/\sqrt d\right|
 \le B\sqrt{2Lk/d}\le1/16
$$
by the choice of $D$. Since $HP=H$,
$\langle H,T\rangle_{\rm HS}=\sqrt d\lambda+O(\sqrt d e^{-30k})$.
It follows that $\|\Pi F\|_{\rm HS}\ge1/8$ eventually, even after
an $o(1)$ perturbation. Also $\|F\|_{\rm HS}^2=O_B(1/q)$. The
left side of (1) is consequently at least
$$
 \lambda\|\Pi F\|_{\rm HS}^2-\|E\|_{\rm op}\|F\|_{\rm HS}^2
 \ge \lambda/64-O_B((d^{-3/2}+e^{-30k})/q).
$$
Since $dq\to\infty$ this proves (1).

The construction imposes neither the clique nor the independence
restrictions of a Ramsey counterexample. It shows precisely why the
local degree cap, diffuse rectangle control, symmetry and signed
averaging alone cannot improve the power for these predictors.

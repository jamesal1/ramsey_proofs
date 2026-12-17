# A large positive spectral mass below the three-halves power

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four priorities · [Gaussian pivot](../lemmas/gaussian-pivot.md) · [Spectral blocks](../lemmas/spectral-blocks.md) · [Short cliques](../lemmas/short-clique-density.md)

**Mathematical draft, outside Lean.** This gives a necessary
condition for failure of a growing divisor. The unconditional
Ramsey bound in this range is still open.

**Proof flow.** Freeze the divisor through the rows and take the
first failure. On each remaining support minimize density plus an
entropy penalty. Test the positive rank by exact balancing. Next use
a Gaussian report to bound the fraction of squared norm lost by
*every* vector in the leading space on one deleted neighborhood.
Invert this loss before imposing nonnegativity. The remaining costs
are a cubic spectral tail, leakage from masking the correction,
and clipping an excessive negative correction. This tests all laws
at once without enumerating graphs.

## Statement

Fix $0<\varepsilon\le 1/6$, let $k^{4/3+\varepsilon}\le t\le k^{3/2}$
and let $P\to\infty$ with $P\le c_\varepsilon\log k$ for a
sufficiently small positive constant. Put $Q(j,t)=\binom{t+j-2}{j-1}$.
If
$$
 R(k,t)>\left\lceil Q(k,t)P^{-(k-1)}\right\rceil ,
$$
there is a first failing row $t^{1/3}<j\le k$ and a residual
probability law $\mu$ on an avoiding graph at that row. Let $A$
be adjacency with loops added, $q=Pj/t$, $T=A/q$ on $L^2(\mu)$,
$\Pi_0$ projection off constants and $T_c=\Pi_0 T\Pi_0$.
Write $\lambda_a$ for decreasing positive eigenvalues of $T_c$,
padded by zeros, and put
$$
 J=Pj,\quad R=\log(1/q),\quad \theta=10^{-6}/J,\qquad
 D=\lfloor c tR/P^2\rfloor,\qquad
 B=\left(\frac{D}{t^2q^4}\right)^{1/3}
 \asymp \left(\frac{t^3 R}{P^6 j^4}\right)^{1/3}
$$
for a sufficiently small absolute $c>0$. At the **same law**,

1. $T_c\ge-\theta I$, all degrees are at most $2q$, and
   $\max_x\mu_x\le e^{4\cdot10^6 J}/n$ for initial order
   $n=\lceil Q(j,t)P^{-(j-1)}\rceil$.
2. $\lambda_{D+1}>\theta$. This improves the growing-divisor
   rank test by a factor of order $P$ in this range.
3. For an absolute $c_*>0$ one has
   $$
   \boxed{\displaystyle
   \sum_{a\le D}\lambda_a^2\ge c_* B
   \quad\text{or}\quad
   \sum_{a>D,\ \lambda_a>\theta}\lambda_a^3
          \ge \frac{c_*}{tq^2}.}                              \tag{1}
   $$
   In either case $\sum_{\lambda_a>\theta}\lambda_a^2\gtrsim B$.
   Indeed, in the second case if the first fails,
   $\lambda_{D+1}\le\sqrt{c_* B/D}$, so division of the cubic
   lower bound by this upper bound gives the claim using
   $B^{3/2}=\sqrt D/(tq^2)$.

At $t\sim k^{7/5}$ the last conclusion forces at least
$\Omega(k^{1/15}(\log k)^{1/3}/P^2)$ positive squared mass above
the cutoff. In particular even for $P=c_\varepsilon\log k$ it
diverges as $k^{1/15-o(1)}$ or faster (take any
$\varepsilon<1/15$). The count alone would imply only
$D\theta^2$, which for $j=k$ tends to zero. By min-max the
positive conclusions also hold for $T$.

## The law and rank test

Use [the row seed and induction](../lemmas/short-clique-divisor.md#seed-and-induction)
up to the first failure. In particular the initial open degree
cap is $qn$, and the binomial tangent supplies the hypotheses
of [the short clique bound](../lemmas/short-clique-density.md#probability-laws-and-information)
with $\log(M/n)\le j\log P+o(j)$. After each independent prefix,
minimize on the remaining common nonneighbors
$$
 F(\mu)=\sum_{x,y}\mu_x T_{xy}\mu_y+
       \theta\sum_x\mu_x\log(1+n\mu_x).
$$
At the initial uniform law $F\le1+o(1)$. While $F\le1.5$, its
constant first derivative on the positive support is at most
$2F+\theta$, proving the atom and degree bounds. The penalty
integrand before multiplication by $\theta$ has second derivative
at most $1/\mu_x$, giving the claimed spectral floor by the
second variation on mean-zero directions.

For any two probability laws bounded by $e^{10J}\mu$, each
squared mass is at most $\exp((4\cdot10^6+10)J)/n$.
Consequently the short clique estimate, including the negligible
loop contribution, gives a cross density at most $Cq$ for
$C=\exp(10^8P)$. Take $c_\varepsilon$ small enough that
$C\le k^{\varepsilon/10}$ and $C\le q^{-1/20}$. These choices
also ensure the loop estimate by $\log n\ge j\log(t/j)-j\log P-o(j)$.
In particular for any law $\xi\le e^{10J}\mu$,
$$
 \mu\{i:\textstyle\int A_{xi}\,d\xi(x)>Cq\}\le e^{-J}.           \tag{2}
$$
Otherwise condition $\mu$ on the exceptional pivots.
We have $q$ between fixed negative powers of $J$.

For any adjustment $h$ on this support with $h\ge-1$ and
$m=\int h\,d\mu>-1$, the new law $\mu'=(1+h)\mu/(1+m)$ satisfies
$$
 F(\mu')-F(\mu)\le
 \frac{\langle h,T_c h\rangle+\theta\|h\|_2^2}{(1+m)^2}.        \tag{3}
$$
Indeed stationarity cancels the linear terms. Compare the penalty
with $x\log x$ by second derivatives and use
$(1+u)\log(1+u)-u\le u^2$ for $u\ge-1$ at
$u=(h-m)/(1+m)$. This proof permits zeros in the new law.

If the rank test fails, apply the
[local extension lemma](../lemmas/gaussian-pivot.md#a-local-extension-lemma)
to the span of all modes above $\theta$ with $\nu=\mu$, $M_0=10$
and $\zeta=.01$. Its dimension budget is a constant times
$JR/(q\log^2(2C))\asymp tR/P^2$. The height bound on this
space follows by writing $v=T_c u$ with
$\|u\|_2\le\|v\|_2/\theta$, using $|T_c(x,y)|=O(1/q)$
and then $\|v\|_2^2\le\|v\|_1\|v\|_\infty$. Thus a pivot exists
with $h=-1$ on its closed neighborhood, $h\perp V$ for that span
and $\|h\|_2^2\le3q$. Equation (3) costs at most $8\theta q$.
The larger report budget $J=Pj$ is the reason for the rank gain.
This part uses the earlier local extension lemma as an input.

## A uniform squared-norm estimate on the deleted set

For a $D$-dimensional subspace $V$ of the modes above $\theta$,
let $M_i$ be multiplication by $A_{xi}$ and $\Pi$ projection
onto $V$. Under (2), for all but pivot mass $1/10$,
$$
 \|\Pi M_i\Pi\|_{\rm op}\le1/4.                                \tag{4}
$$
Here $c$ in $D$ may be decreased. Pointwise leverage need not be
uniform. Write an orthonormal basis in a vector $b_x$ and put
$L_x^2=1+\|b_x\|^2/D$. Then $\int L^2=2$ and
$\int A_i L^2\le100q$ except on mass $4/100$, by the degree cap.
All heights are polynomial in $J$ by the preceding argument.

At each pivot pick a worst unit vector $v=\langle b,y\rangle$
for (4), with $\|y\|=1$. Report $y$ with independent centered
Gaussian noise of covariance $16I/J$. The likelihood second moment
relative to zero input is $e^{J/16}$. The decoded function $v/L$
has noise variance at most $16D/J$. Pad each coordinate by a
multiple of one extra independent Gaussian to achieve variance
$$
 \sigma^2=\gamma^2 R/(q\log^2(2C))
$$
with a small absolute $\gamma>0$, choosing $c$ afterwards.
Write $w=v/L$, $\widehat w=w+\sigma G_x$ with standard normal
marginals, $l=\sqrt{R/2}$, $p=\Pr(G>l)$,
$\psi(z)=(|z|-\sigma l)_+^2$ and $g(z)=\mathbb E\psi(z+\sigma G)$.

Under the reference report independent of the pivot, (2) applied
to the law proportional to $L^2\psi(\widehat w)\mu$ gives
$$
 \int A_i L^2\psi(\widehat w)\le
 Cq\int L^2\psi(\widehat w)+e^{-J}
$$
outside probability $e^{-J}$ plus a superexponentially small
error. Indeed restrict the Gaussian norms to $J^{10}$, so the
heights are polynomial, and normalize only for integral at least
$e^{-J}$. Cauchy-Schwarz transfers failure to $e^{-\Omega(J)}$
under the true joint law. By Markov, outside $e^{-\Omega(J)}$
pivot mass the conditional failure probability is exponentially
small. All displayed integrals have polynomial conditional second
moments, so at those good pivots
$$
 \int A_i L^2 g(w)\le Cq\int L^2 g(w)+e^{-\Omega(J)}
       \lesssim Cq(1+\sigma^2p/R)+e^{-\Omega(J)}.             \tag{5}
$$
Here $g(z)\le2g(0)+2z^2$, $\int L^2w^2=1$ and
$g(0)\lesssim\sigma^2p/l^2$ by integrating
$\Pr(G>l+s)\le p e^{-ls}$.

Take $b=1/(100\sqrt q)$. On $|z|\ge b$,
$$
 g(z)\ge \tfrac14 z^2\Pr(G>l-b/(2\sigma))
       \ge \tfrac14 z^2 p(2C)^2 .
$$
The ratio of tails is at least
$\exp(l\min(l,b/(2\sigma))/2)$ by shifting the defining integral.
This suffices for small $\gamma$, since $l^2/2=R/4$ and
$C\le q^{-1/20}$. Thus (5) bounds the large-value contribution
to $\int A_i v^2$ by
$O(q/(Cp)+q\sigma^2/(CR))+o(1)=o(1)+O(\gamma^2)$, since
$p\asymp q^{1/4}/\sqrt R$. Small values contribute at most
$100qb^2=.01$. This proves (4).

## Invert the loss before clipping

Suppose $\lambda_{D+1}>\theta$ and both alternatives in (1)
fail. Use $V$ the first $D$ modes and put
$S=\sum_{a\le D}\lambda_a^2$, $s=\lambda_{D+1}$.
Let $U$ be the positive part on the modes beyond $D$ still
above $\theta$, extended by zero elsewhere. For the column
$A_i=A(\cdot,i)$,
$$
 \begin{aligned}
 \mathbb E_i\|\Pi A_i\|_2^2
   &\le q^2(S+4),\\
 \mathbb E_i\langle A_i,U A_i\rangle
   &\le q^2\left(\sum_{a>D,\ \lambda_a>\theta}\lambda_a^3+4s\right).
 \end{aligned}                                               \tag{6}
$$
Indeed, for each normalized mode $\phi$ of $T_c$ of eigenvalue
$\lambda>0$, $T\phi=\lambda\phi+\langle\phi,T1\rangle 1$.
Consequently the mean squared coefficient of $A_i$ is
$q^2(\lambda^2+\langle\phi,T1\rangle^2)$, and
$\|T1\|_2\le2$. Pick a pivot satisfying (4) and both bounds
(6) with factor ten by Markov.

On $V$ solve
$$
 z=(I-\Pi M_i\Pi)^{-1}\Pi A_i,\qquad
 h_0=-A_i+(1-A_i)z.
$$
Then $\Pi h_0=0$ exactly, and
$\|z\|_2^2\le20q^2(S+4)=o(q)$ by $qB=O(R^{1/3}/(P j^{1/3}))$.
In particular $\|h_0\|_2^2\le3q$. Only the masked piece $-M_i z$
of the correction can contribute to $U$ because $Uz=0$. Therefore
$$
 \begin{aligned}
 \langle h_0,(T_c+\theta I)h_0\rangle
 &\le 2\theta\|h_0\|_2^2+
    2\langle A_i,U A_i\rangle+2s\|M_i z\|_2^2\\
 &\le 6\theta q + O\left(c_*/t+q^2s(S+4)\right).
 \end{aligned}                                               \tag{7}
$$
Since $B\to\infty$, $s\le\sqrt{S/D}$ and $S<c_*B$,
the last product is at most $2c_*^{3/2}/t$ eventually.

Clip only the negative excess. Set
$e=(1-A_i)(-1-z)_+$ and $h=h_0+e$.
Then $h=-1$ on the closed neighborhood, $h\ge-1$ everywhere,
$\|h\|_2^2\le3q$, $\|e\|_2^2\le\|z\|_2^2$ and
$\int e\le\|z\|_2^2$. The correction has polynomial height
because $z\in V$. Thus
$$
 \langle e,(T_c+\theta I)e\rangle
 \le (C+2)\|z\|_2^4+\theta\|z\|_2^2+e^{-\Omega(J)}=o(1/t).
$$
For the first inequality use the independent two-law estimate on
$e\mu/\int e$ when $\int e\ge e^{-J}$ and the trivial entry
bound otherwise. Centering adds at most $2(\int e)^2$ since
$e,T1\ge0$. For the last equality the required comparison is
$$
 t C q^4 B^2\lesssim C R^{2/3}(j^4/t^3)^{1/3}
     \le k^{\varepsilon/10-\varepsilon} O((\log k)^{2/3})=o(1).
$$

By the spectral floor $T_c+\theta I$ is positive semidefinite,
so the numerator in (3) is at most twice (7) plus twice the
clipping cost. Since $|m|\le\sqrt{3q}$, the increase is below
$1/(10t)$ for small enough $c_*$. Reminimizing can only help.
If no law passed all three tests, the rank step or this step
would therefore select $t$ independent vertices with
$F\le1.5$ throughout, a contradiction.

## What survives

One may omit the very first modes from the squared-mass requirement.
In fact the [block net](../lemmas/spectral-blocks.md#a-block-of-linear-size)
at dimension $\lfloor J/100\rfloor$ gives
$\int A_i |v|\le2Cq\|v\|_1$ simultaneously on each such block
except for exponentially few pivots. Apply it with $v$ the
projection of $T_i$ on that block of centered modes. Then
$\|v\|_2^2=\langle T_i,v\rangle\le2C\|v\|_2$. The exceptional
pivots cost exponentially little by $\|T_i\|_2^2\le2/q$.
The identity behind (6) now bounds the block squared spectral
mass by $O(C^2)$. As $B\gtrsim k^\varepsilon/(\log k)^2\gg C^2$,
even after deleting the first $\lfloor c' JB/C^2\rfloor$ positive
modes for small enough absolute $c'$, mass $\Omega(B)$ must remain
above $\theta$.

In particular this law has **no** approximation
$T=W+E$ with $\|E\|_{\rm op}\le\theta/2$ and
$\|W\|_{\rm HS}=o(\sqrt B)$. Each positive unit eigenfunction
$\phi$ of $T_c$ above the cutoff would have
$\langle\phi,W\phi\rangle\ge\lambda_\phi/2$, so summing squares
contradicts the mass requirement. This also rules out the
[entrywise quotient](../lemmas/sparse-survivors.md#a-graph-model-that-bypasses-the-label-budget)
$S=(T-W)/(1-qW)$ of operator norm at most $\theta/2$ for any
$\|W\|_\infty=o(\sqrt B)$. Indeed $qB=o(1)$, hence
$\|S\|_{\rm HS}=O(1/\sqrt q)$ and the entrywise product
$qWS$ has Hilbert-Schmidt norm $o(1)$. Use the additive
decomposition $T=(W-qWS)+S$.

The elementary ceiling $\|T\|_{\rm HS}^2\le2/q$ still exceeds
this requirement. A useful next test would control the part of
the spectrum where the squared mass is much larger than that of
a bounded kernel, while the entire negative spectrum stays above
$-\theta$. No exclusion of this family is proved here.

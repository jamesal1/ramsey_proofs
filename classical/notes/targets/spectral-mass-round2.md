# Correcting only the error of a spectral approximation

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[First mass test](growing-divisor-rank.md) · [Gaussian pivot](../lemmas/gaussian-pivot.md) · Four targets

**Mathematical draft, outside Lean.** The conclusion here is a
necessary condition for failure of a growing divisor. All the
kernels below are normalized by the edge rate. At $t\sim k^{7/5}$
we exclude all nonnegative additive approximations of height
$k^{1/5-\delta}$ for any fixed $\delta>0$, with operator error
at most the cutoff below. The test also works at every fixed
power above $6/5$ through $3/2$.

**Proof flow.** As in the first mass test, take a first failing
row, minimize entropy-penalized density, and apply the rank and
restricted-norm tests. Start the adjustment with *all* modes of
a proposed model. Measure the error on the closed neighborhood
and at entries that could give a negative probability after the
adjustment. Invert the restriction on the leading space for
this error alone. The residual cost then depends on how much
of the model lies on actual edges or far below zero. This tests
all additive models at the same law, with no enumeration.

## Statement

Fix $0<\varepsilon\le3/10$,
$k^{6/5+\varepsilon}\le t\le k^{3/2}$ and
$1\ll P\le c_\varepsilon\log k$ with $P\to\infty$ and sufficiently
small $c_\varepsilon>0$. Suppose
$$
 R(k,t)>\left\lceil\binom{t+k-2}{k-1}P^{-(k-1)}\right\rceil .
$$
Use the first failing row $t^{1/3}<j\le k$ and the notation of
[the first round](growing-divisor-rank.md#statement), in particular
$$
 q=Pj/t,\quad J=Pj,\quad R=\log(1/q),\quad
 \theta=10^{-6}/J,\quad C=e^{10^8P},\quad
 D=\lfloor c tR/P^2\rfloor .
$$
There is a residual minimizing law $\mu$ satisfying the degree,
atom, spectral floor and rank conclusions there. When the range
of that mass test applies, we can require (1) there as well.
Let $T=A/q$ for the closed adjacency $A$, $T_c=\Pi_0T\Pi_0$ with
$\Pi_0$ projection off constants and $s=\lambda_{D+1}(T_c)>\theta$.
All integrals use $\mu$ on each variable. Then

* Every nonnegative kernel $W$ with
  $\|T-W\|_{\rm op}\le\theta$ has
  $$
    \|W\|_\infty\gtrsim U,\qquad
    U=\left(\frac{\sqrt D}{tq^3}\right)^{2/5}
      \asymp\frac{tR^{1/5}}{P^{8/5}j^{6/5}}.                   \tag{1}
  $$
  No symmetry is required. This concerns an **additive** error
  before applying the mask, independent of the earlier
  [quotient model](../lemmas/sparse-survivors.md#a-graph-model-that-bypasses-the-label-budget).
* The canonical signed kernel
  $$
  H=T-T_c+\sum_{\lambda_a(T_c)>\theta}\lambda_a\phi_a\otimes\phi_a
  $$
  with orthonormal eigenfunctions satisfies
  $$
    \boxed{\displaystyle
    \iint A H^2+\iint(1-A)(-H-1/(2q))_+^2
            \ \gtrsim\ q U^2 .}                              \tag{2}
  $$
  Squares inside integrals are pointwise. Thus either very negative
  entries carry the stated squared mass on nonedges, or the root
  mean square on closed edges is $\gtrsim U$, since $\iint A\le2q$.
  For the latter interpretation edges have their conditional
  product law. Loops contribute negligibly by the atom bound and
  the polynomial height of $H$.
* More generally there is the following simultaneous test. For
  **every** real kernel $W$ with
  $\|T-W\|_{\rm op}\le\theta$, $\|T-W\|_{\rm HS}^2\le4/q$,
  and every choice $0\le b_i\le2$, set
  $$
  M=\iint A_{xi}\left(\frac{1-b_i}{q}+b_i W_{xi}\right)^2+
      \iint(1-A_{xi})(-b_i W_{xi}-1/(2q))_+^2 .
  $$
  Then
  $$
    M\gtrsim \min\left\{\frac1{tq^2s},
                          \frac1{\sqrt{t C}\,q^2}\right\}.   \tag{3}
  $$
  For example, if the mean of $W_{xi}$ conditional on $A_{xi}=1$
  at a pivot $i$ is $a_i\le1/(2q)$, take $b_i=(1-qa_i)^{-1}$.
  The first term then measures the squared deviations from $a_i$
  multiplied by $b_i^2$ on that neighborhood. Large constant
  values there can be discounted. The choice is independent at
  each pivot.

For $t\sim k^{7/5}$, (1) is at least a constant times
$k^{1/5}(\log k)^{1/5}/P^{8/5}$. At $P=c_\varepsilon\log k$
this is $k^{1/5}/(\log k)^{7/5}$ up to constants.

## Inputs from the first round

The [seed and first failure](../lemmas/short-clique-divisor.md#seed-and-induction)
use only $P\le .5\log t$ through this range. At each independent
prefix minimize
$$
 F(\mu)=\langle 1,T1\rangle+
      \theta\sum_x\mu_x\log(1+n\mu_x)
$$
on the common nonneighbors, where $n$ is the initial row order.
The [first variation and diffuse estimates](growing-divisor-rank.md#the-law-and-rank-test)
and the [squared-norm estimate](growing-divisor-rank.md#a-uniform-squared-norm-estimate-on-the-deleted-set)
still apply. Indeed $t/j\ge k^{1/5+\varepsilon}$ and $t<j^3$,
so $q$ is between fixed negative powers of $J$, $R\asymp\log k$
and we may ensure $C\le\min(q^{-1/20},k^{\varepsilon/10})$.
Those proofs do not use $t\ge k^{4/3+\varepsilon}$ until the
clipping comparison for the *first* mass test.

In particular, while $F\le1.5$ we have
$G=T_c+\theta I\succeq0$, degree cap $2q$, the independent
density bound $Cq$ on laws at most $e^{10J}\mu$, and the change
in $F$ at normalized law $(1+h)\mu/(1+\int h)$ is at most
$$
   \langle h,Gh\rangle/(1+\textstyle\int h)^2.               \tag{4}
$$
If the rank condition fails, the first rank argument supplies a
pivot costing at most $8\theta q$. Otherwise let $\Pi$ project
onto the first $D$ positive modes of $T_c$. For $L_i$ multiplication
by $A_{xi}$, at all but pivot mass $1/10$ we have
$\|\Pi L_i\Pi\|_{\rm op}\le1/4$.

## Proof of the simultaneous test

Assume (3) fails with a sufficiently small absolute constant
$d>0$ in place of $\gtrsim$. In particular
$qM\le d/(tqs)\le10^6d$ since $s>\theta$.
For $E=W-T$ start at the unmasked adjustment
$h_{0,i}=q b_i E(\cdot,i)$. Its expected squared norm is at
most $16q$. Its expected energy is at most $28\theta q$.
Indeed positivity of $G$, cyclicity of trace and Cauchy-Schwarz
give
$$
 \begin{aligned}
 \mathbb E_i\langle h_{0,i},Gh_{0,i}\rangle
 &\le4q^2\operatorname{tr}(GEE^*)\\
 &\le4q^2\left(\|T_c\|_{\rm HS}\|E\|_{\rm op}\|E\|_{\rm HS}
                      +\theta\|E\|_{\rm HS}^2\right)
 \le28\theta q ,
 \end{aligned}
$$
using $\|T\|_{\rm HS}^2\le2/q$.

For each pivot add $e_i$ to $h_{0,i}$ to give exactly $-1$ on
its closed neighborhood, and on the complement to raise any
value below $-1/2$ to $-1/2$. By definition
$\mathbb E_i\|e_i\|_2^2=q^2M$. Choose a pivot satisfying the
restricted-norm test and all three average bounds with factor
ten by Markov. Suppress its index except on $L_i$. Solve on
$\operatorname{im}\Pi$
$$
 z=-(I-\Pi L_i\Pi)^{-1}\Pi e,\qquad
 u=e+(I-L_i)z.
$$
Then $\Pi u=0$, $\|z\|_2\le(4/3)\|e\|_2$ and
$\|u\|_2\le3\|e\|_2$. Consequently
$$
 \langle u,Gu\rangle\le(s+\theta)\|u\|_2^2
 \le180s q^2 M\le180d/t.                                    \tag{5}
$$
This is where inverting only the error saves the term
$s q^2\sum_{a\le D}\lambda_a^2$ from the previous argument.

On the allowed set put $w=(-1-h_0-u)_+$, and take $w=0$ on
the closed neighborhood. Because of the margin $1/2$ left
before adding $z$, one has $0\le w\le |z|$ and $w\le2z^2$.
Thus $\int w\le 40q^2M$ and $\|w\|_2^2\le20 q^2 M$.
The height of $w$ is polynomial since $z$ lies in the top
space, regardless of the height of the proposed $W$.
By the independent density test applied to $w\mu/\int w$ if
$\int w\ge e^{-J}$ and the trivial entry bound otherwise,
$$
 \langle w,Gw\rangle
 \le(C+2)(40q^2M)^2+20\theta q^2M+e^{-\Omega(J)}
 \lesssim (d^2+d)/t+e^{-\Omega(J)}.                         \tag{6}
$$
The $2$ comes from centering and uses $w,T1\ge0$.

Finally $h=h_0+u+w$ is at least $-1$ and equals $-1$ on the
closed neighborhood. It has norm $O(\sqrt q)$.
By positivity its energy is at most three times the sum of
the three individual energies. Since $280\theta q=0.00028/t$,
(4) costs at most $1/(10t)$ for sufficiently small $d$.
Minimize again on the new common nonneighbors. The initial
uniform law costs $1+o(1)$, so if every law failed a required
test we could select $t$ independent pivots. This proves (3).
When the [earlier mass test](growing-divisor-rank.md#invert-the-loss-before-clipping)
applies, also use that pivot whenever its dichotomy fails, for
the same budget. Thus the conditions are simultaneous.

## Extracting the scale

The identities and comparisons used below are
$$
 U^{5/2}=\sqrt D/(tq^3),\qquad
 qU\asymp R^{1/5}/(P^{3/5}j^{1/5})=o(1),\qquad
 \frac{1}{\sqrt{t C}\,q^3 U^2}
 \asymp\frac{\sqrt t P^{1/5}}{\sqrt C R^{2/5}j^{3/5}}\to\infty .
$$
The last uses $\sqrt{t}/j^{3/5}\ge k^{\varepsilon/2}$ and
$C\le k^{\varepsilon/10}$. Thus $M$ of order $qU^2$ is always
below the second threshold of (3) by a vanishing factor.

For (2) use $W=H$, $b_i=1$. The residual consists of the
remaining centered modes, so has operator norm at most $\theta$
by the spectral floor, and squared Hilbert-Schmidt norm at most
$2/q$. Write $S=\sum_{\lambda_a>\theta}\lambda_a^2$.
Orthogonality of the centered and discarded constant components
gives
$$
 D s^2\le S\le \iint T H
     \le \sqrt{2M/q}.
$$
Indeed $H$ is a Hilbert-Schmidt orthogonal projection of $T$
onto the sum of the constant-row or constant-column component
and the retained modes. If $M<\delta q U^2$, then
$s\le(2\delta)^{1/4}\sqrt{U/D}$, so
$tq^2sM\le2^{1/4}\delta^{5/4}$. This contradicts (3) for
small enough absolute $\delta>0$.

For (1) suppose $W$ is nonnegative with $\|W\|_\infty\le\delta U$
and $\|T-W\|_{\rm op}\le\theta$. Then
$\iint W\le2+\theta$, hence $\|W\|_{\rm HS}^2\le3\delta U$.
As $qU=o(1)$ the required residual squared norm is at most
$4/q$. Restricting $W$ to the leading modes of $T_c$ gives
$D(s-\theta)^2\le3\delta U$ by testing the $D$ orthogonal
diagonal entries. Taking $b_i=1$ gives $M\le2q\delta^2 U^2$.
Consequently
$$
 tq^2sM\le 2\sqrt3\,\delta^{5/2}
            +2\delta^2 t q^3\theta U^2
          =2\sqrt3\,\delta^{5/2}+o(1),
$$
again contradicting (3).

**Remaining family.** A canonical model can still put substantial
squared weight on the edges and have large variance within
neighborhoods, or dip below $-1/(2q)$ on nonedges. The spectral
floor and rank estimates do not yet exclude these possibilities.
In particular $qU=o(1)$ leaves room below the actual entry height
$1/q$. No unconditional improvement to $R(k,t)$ follows here.

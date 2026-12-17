# Hilbert prediction as a consequence of subgaussian covariance loss

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Transcript proof](hilbert-information.md) · [Lower bounds](feature-lower-bound.md) · [Sparse theorem](square-root-information.md)

**Assessment.** The bounded-vector upper bound follows from Theorem 4.1
of Boedihardjo, Strohmer and Vershynin (BSV) by a short argument. The
reduction below gives a root-mean-square bound and permits a randomly
selected test. I found no exact statement of the full minimax result
in the sources checked. The upper bound should be presented as a
corollary of BSV. Priority for the other parts remains unresolved.

## The earlier theorem

For a Euclidean random vector $A$ of norm at most one, BSV give a
partition with at most $2^r$ cells. Write $\widehat A$ for the
conditional mean and use primes for independent copies. Their
[Theorem 4.1](https://arxiv.org/pdf/2301.02705#page=5) gives
$$
 \|\langle A,A'\rangle-\langle\widehat A,\widehat A'\rangle\|_{\psi_2}
 \le C/\sqrt r,\qquad
 \|Z\|_{\psi_2}=\inf\{t>0:\mathbb E e^{Z^2/t^2}\le 2\}.
$$
We need a deterministic partition of the vector itself. For a unit
vector the chosen hyperplanes in the proof give exactly this, after
fixing their realization. For the unit ball we use the deterministic
lift $x\mapsto (x,\sqrt{1-\|x\|^2})$ and a projection below. This
avoids introducing an auxiliary random coordinate into the label.

The [optimal Frobenius covariance-loss bound of Jain, Sah and
Sawhney](https://arxiv.org/pdf/2205.01773#page=1) already controls
the independent, single-test case via second moments. BSV's
subgaussian estimate is the important additional input for changes
of law.

## Reduction

Take $r=\lfloor H/\log 2\rfloor$ for $H\ge1$. Work first with
finite-dimensional vectors. Choose the BSV partition separately on
each lifted marginal. The following steps require no information
about the eventual partner or test.

**1. Center in both variables.** For the first lifted marginal let
$U=A-\widehat A$. On the independent product space let $P_1$ average
the first argument given its cell, keeping the second argument fixed.
Define $P_2$ symmetrically. The operators commute. Applying
$(1-P_1)(1-P_2)$ to the error in BSV gives $\langle U,U'\rangle$.
Each conditional average is a contraction by Jensen, so
$$
 \|\langle U,U'\rangle\|_{\psi_2}\le 4C/\sqrt r .
$$
The same holds for the second lifted residual $V$.

**2. Pass to arbitrary bilinear forms.** Under the product law $Q$
of the two marginals, write the tested quantity as
$Z=\langle U,TV\rangle$, where $\|T\|\le1$. This includes the
projections dropping the added coordinates on both sides. Thus
$Z=B(X-\widehat X,Y-\widehat Y)$ for the desired form on the
original spaces. For every even integer $p\ge2$,
$$
\begin{aligned}
 \mathbb E_Q Z^p
 &=\langle \mathbb E U^{\otimes p},T^{\otimes p}\mathbb E V^{\otimes p}\rangle\\
 &\le\left(\mathbb E\langle U,U'\rangle^p\right)^{1/2}
       \left(\mathbb E\langle V,V'\rangle^p\right)^{1/2}.
\end{aligned}
$$
Indeed the squared tensor norms are the indicated moments by
independence. Apply the arithmetic-geometric mean inequality and
sum the exponential series. There is an absolute $c>0$ such that
$\mathbb E_Q\exp(cH Z^2)\le 2$ for **every** contraction. No union
bound over operators or dimension factor is needed.

**3. Change the law.** Allow an index $J$ to select a bilinear form
$B_J$ from a fixed finite family. The index may be chosen after
observing the pair. Let $P$ be the actual law of $(X,Y,J)$. Relative
to $Q\otimes P_J$ its divergence is $I(X;Y)+I(J;X,Y)$. Under the
reference law the exponential moment remains at most two by averaging
over $J$. The entropy variational inequality gives
$$
 \boxed{\displaystyle
 \mathbb E_P |B_J(X-\widehat X,Y-\widehat Y)|^2
 \le\frac{\log 2+I(X;Y)+I(J;X,Y)}{cH}.}
$$
For completeness, Jensen applied under $P$ to
$\exp(cH Z_J^2)/(dP/d(Q\otimes P_J))$ proves the inequality whenever
the divergence is finite. This is the change-of-measure method behind
[Xu and Raginsky, Lemma 1 and Appendix A](https://arxiv.org/pdf/1705.07809#page=3)
and the adaptive selection bounds of
[Russo and Zou](https://proceedings.mlr.press/v51/russo16.html).

For a single test the index is constant. For the maximum over $L$
tests choose the first maximizing index, so $I(J;X,Y)\le\log L$.
Taking square roots bounds the original expected absolute error as
well. The trivial bound on the absolute error is four.

**4. Separable Hilbert spaces.** In each marginal choose a finite-rank
orthogonal projection with root-mean-square error at most $H^{-1/2}$.
Lift the resulting cell partition to the original vectors and recompute
the conditional means. Each residual changes by at most $H^{-1/2}$
in root mean square, since subtracting its conditional expectation is
an orthogonal projection in $L^2$. Each pointwise residual norm is at
most two. Thus the tested quantity changes by at most $4/\sqrt H$ in
root mean square, uniformly in the selected form. Information cannot
increase under the projections. This proves the claimed rate up to
absolute constants in general.

## What remains distinct

- **Lower bounds.** BSV's earlier [Proposition 3.14](https://www.math.ucdavis.edu/~strohmer/papers/2021/covariance-loss.pdf#page=17)
  uses a separated subset of the Boolean cube for a Frobenius loss.
  That result alone gives neither the first absolute moment lower bound
  nor the dependence on the coupling budget and the number of tests.
  Our [sign construction](feature-lower-bound.md) gives both, with a
  density cap on the coupling and allowance for two different randomized
  conditional-mean predictors. The construction also lower bounds the
  root-mean-square error. Related [correlation estimation work](https://arxiv.org/abs/1901.09100)
  studies estimating an unknown correlation by communication, a different
  objective. No priority claim follows from this search.
- **Proof method.** BSV use fixed random hyperplanes and concentration.
  Our [alternative argument](hilbert-information.md) uses a partition
  maximizing penalized prediction energy, conditional information and
  a short shared message. Both use Gaussian signs. The short deduction
  above gives a stronger bounded-vector estimate.
- **Sparse features.** For $0\le a\le M$ and row mean at most $C$,
  the row norm can be as large as $\sqrt{CM}$. Normalizing both tables
  and applying the Hilbert result gives a factor $CM$ in the absolute
  error. Under additional diffuse-density assumptions and a pair
  density cap, the [sparse result](square-root-information.md) pays
  only $O_C(\sqrt{\log(2M)})$ in its one-sided estimate. The bounded
  theorem does not give that dependence by rescaling. A separate
  literature review of sparse regularity would be needed to assess
  that claim fully.

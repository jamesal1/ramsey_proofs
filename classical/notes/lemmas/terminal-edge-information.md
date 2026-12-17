# How much pair information survives the observations?

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Proof flow · [Observation identity](square-root-information.md#a-one-observation-information-identity) · [Ramsey consequences](terminal-edge-ramsey.md)

**Mathematical draft.** A sparse edge reveals about $\log(1/q)$
nats about its two endpoints. Most of that information is still
present at the end of the experiment. Only the difference enters
the residual estimate. The same argument works for nonuniform
tests by using their density as a likelihood ratio.

## A general information inequality

Take finite row laws $\mu,\nu$, private channels $Z|X,W|Y$,
and the corresponding labeled laws $\alpha,\beta$. Suppose a
subprobability of mass $m>0$ on labeled pairs is dominated by
$T(x,y)\,\alpha\otimes\beta$ for a nonnegative function $T$.
Normalize it to $P$. For any further observation let $F$ consist
of both labels and that observation. If $P^X_F,P^Y_F$ denote the
posterior marginals, then
$$
 \boxed{I_P(X;Y\mid Z,W)-I_P(X;Y\mid F)
 \le \log(1/m)+
 \mathbb E_P\log\int T\,d(P^X_F\otimes P^Y_F).} \tag{1}
$$
Indeed the initial term is at most
$I_P((X,Z);(Y,W))\le {\rm KL}(P\Vert\alpha\otimes\beta)
\le \log(1/m)+\mathbb E_P\log T$ by the chain rule.
At each final history compare the joint posterior to the product
of its marginals tilted by $T$ and normalized. Nonnegative
divergence bounds the final term below by the expected log of $T$
minus the expected log normalizer. Subtraction proves (1).
The observation can depend jointly on both rows and both labels.
In particular it need not preserve conditional independence.

## Sparse tables and diffuse tests

Take two finite tables as in the [square-root proof](square-root-information.md#statement)
with $H=j\to\infty$, row means at most 2, entries in $[0,M]$,
$C\ge2$, $M,C\le j^b$ for fixed $b\ge1$. Require the column
exception bound there with threshold $C$ and mass $e^{-j/2}$
after any row-law tilt by at most $e^{10j}$. Choose the predictors
separately for each table as below. Take any coupling $\xi$ of the
columns. Test with any subprobability $\pi$ on labeled pairs with
marginals dominated by $\alpha,\beta$ and
$\pi\le T(x,y)\,\alpha\otimes\beta$ where $0\le T\le j^b$.
Write $\rho=\|\pi\|_1$. Let $D\ge1$ bound
$$
 \int T\,d(\mu'\otimes\nu')\le D
 \quad\text{for every }\mu'\le e^j\mu,\quad\nu'\le e^j\nu
 \quad\text{of mass one}. \tag{2}
$$
One can always use $D=j^b$. Let $K$ be the inner product under
$\xi$ of the two centered residuals from clipped predictions.
For $1\le S\le 1+b\log j$ the same predictors satisfy
$$
 \int K_+\,d\pi
 \lesssim_b C\sqrt{\frac{\log j}{j}}
 \left(\sqrt S+\frac{1+\rho\log D}{\sqrt S}\right). \tag{3}
$$
In particular take $S=1+\rho\log D$ with $D$ capped at $j^b$.
The bound also holds for unlabeled tests using the deterministic
averages of the predictions, by drawing the labels independently
given the rows and applying Jensen.

For looped adjacency $A$ with degrees at most $2q$ and the
[diffuse bound](edge-information.md#statement), take both tables
between zero and $A/q$, with identical column matching, and
$T=A/(2q)$. For (2) the exceptional mass in that hypothesis
is $e^{-j}$, so use the stronger posterior bound $e^{3j/4}$
in place of $e^j$ **on both sides** of (2). The proof below
requires only this smaller range. Then $D=C$ works since the
exceptional integral is at most $e^{-j/4}/(2q)$ for polynomial
$1/q$. Thus for the full edge test the new rate is
$$
 O\left(C\sqrt{\frac{(1+\log C)\log j}{j}}\right), \tag{4}
$$
with an absolute constant for $1/q,C\le j^4$.
For fixed $C$ this saves $\sqrt{\log j}$ in the polynomially
sparse regime compared with the earlier estimate.

## Proof of the residual estimate

Use the [channel construction](square-root-information.md#preparing-each-predictor)
with the [growing-constant adjustment](growing-divisor.md#paying-only-for-large-observations).
Specifically, charge a channel cost $l$ when its conditional law
is at most $e^l$ times a fixed reference probability. Its energy
is the squared $L^2$ norm of the posterior mean profile averaged
over labels. For $l\le j$ the energy is at most $2C+1$ by the
diffuse bound, the mean bound and exponentially small exceptional
labels. The squared clipping error above $C$ is exponentially
small as well. Optimize energy minus $16(2C+1)l/j$ up to $1/j$.
Then each chosen cost is at most $j/8$. A refinement retaining
the label at additional cost $d$ gains at most $O(C(1+d)/j)$
in energy whenever $l+d\le j$.

Keep labeled pairs with $K>0$ and raw row inner product
$\langle a_x,b_y\rangle_\xi\le 2C+1$. The omitted positive
contribution is exponentially small. For fixed $x$, if the raw
threshold failed on a set of $y$ of mass at least $e^{-10j}$,
the diffuse hypothesis on the second table would bound the
conditional average by $2C+M^2 e^{-j/2}$. Use $T\le j^b$ to
discard this exception. On the retained set $K\le 10C^2$ by
the row mean bound and the $2C$ pointwise error between a centered
residual and its raw row. Write $m\le\rho$ for the retained mass,
assume $m\ge e^{-j/8}$ (otherwise trivial), and normalize to $P$.

Let $r,s$ be the centered residuals, $\epsilon=1/(4C)$,
$h=1+\epsilon r$, $g=1+\epsilon s$. Draw
$$
 n=\lceil C N\rceil,\qquad N=\sqrt{jS/\log j}
$$
conditionally independent observations of column pairs with
density $hg/(1+\epsilon^2K)$ relative to $\xi$. Write $F$ for
the labels and the full transcript. Keep the last information
term in the [telescoping calculation](square-root-information.md#the-pairing-argument).
With $\Delta=I_P(X;Y|Z,W)-I_P(X;Y|F)$ it gives
$$
 m\,\mathbb E_P K
 \le 32 C^2 m\Delta/n+O(mG_X+mG_Y+e^{-\Omega(j)}), \tag{5}
$$
where $G_X=\mathbb E_P\|\mathbb E_P[a_X|F]-\mathbb E_\alpha[a_X|Z]\|_2^2$
and $G_Y$ is analogous. Indeed $\log(1+\epsilon^2 K)\ge
\epsilon^2 K/2$. At each history the log normalizer of the
predicted product is at most $\epsilon^2$ times half the sum
of squared predicted residual norms. Jensen up to $F$ and the
clipping bound give the stated gains. No sign assumption on
$\Delta$ is needed.

### Likelihood of the final history

Mark a component of each observation as light using density
$(1-\epsilon r_-)(1-\epsilon s_-)/(1+\epsilon^2K)$,
where the negative parts are nonnegative. This subdensity is
at most one. The complementary subdensity is polynomially bounded
and has mass at most $4/C$ by $r_+\le a_x+2$, $s_+\le b_y+2$
and the raw inner product bound. Use independent component draws
conditional on the pair. The probability of more than
$\lceil 20N\rceil$ non-light components is $e^{-\Omega(N)}$ by
a binomial tail bound. Call the remaining event $G$.
Uniformly at each labeled pair the subprobability of transcripts
on $G$ is bounded by
$$
 \sum_{u\le\lceil20N\rceil}\binom nu j^{O_b(u)}
 \le e^{O_b(N\log j)}=e^{o(j)}
$$
times $\xi^n$, taking zero terms for $u>n$.

Use reference law $\gamma$ on histories given by the two channel
references times $\xi^n$. The joint sublaw of $(X,Y,F)$ on $G$
under $P$ has density at most
$$
 m^{-1}j^b e^{j/4+o(j)}\le e^{3j/8+o(j)}
$$
relative to $\mu\otimes\nu\otimes\gamma$. Histories where the
$G$-subdensity of $F$ relative to $\gamma$ is below $e^{-j/8}$
have $G$-mass at most $e^{-j/8}$. Elsewhere both posterior
marginals conditional on $F,G$ are dominated by their original
laws times $e^{j/2+o(j)}\le e^{3j/4}$.

In the expectation of the product integral in (1), the term
using two draws conditional on $G$ therefore costs at most $D$
plus $j^b e^{-j/8}$. Indeed its weight given $F$ is the square
of $\Pr(G|F)$, bounded by $\Pr(G|F)$. The other terms cost
at most $2j^b\Pr(G^c)=o(1)$. Jensen in (1) now yields
$$
 m\Delta\le m\log(1/m)+m\log(D+o(1))
 \le 1+\rho\log D . \tag{6}
$$
This uses the actual full posterior. No information identity
is applied to an experiment conditioned on passing a cutoff.

### Cost of refinement

As in the [earlier refinement](square-root-information.md#the-pairing-argument),
given the first labeled row simulate the retained subprobability
of partner and transcript, with a failure flag for the missing
mass. Report the other label and transcript only on success
and $G$. The additional cost is $O_b(N\log j)$ by the subdensity
bound, the factor $j^b$ for the partner label relative to its
marginal, and a fair reference flag. Before omitting the bad branch,
revealing the flag $G$ can only increase the squared gain by Jensen.
Omitting it loses at most $4M^2e^{-\Omega(N)}$ in the unnormalized
gain. Thus $m(G_X+G_Y)\lesssim_b C N\log j/j$ by optimality
of the channels. Substitution and (6) in (5) prove (3).

The remaining logarithm in (4) comes from the cost of recording
a sparse observation. The [sparse sign example](sparse-sign-graph.md)
still rules out a general power above $1/2$ for bounded predictions
at linear information cost. The proof here is consistent with
an eventual log-free estimate.

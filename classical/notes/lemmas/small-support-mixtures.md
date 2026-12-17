# Small support mixtures for random lifts

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · [Batching criterion](slow-nonincident-pieces.md#filtering-mixtures-of-small-supports).
Logs are natural. Write $D=(d+1)\log q$, $D\le 2(\log q)^2$ and
$K\ge 1+\log\log q$. This note rules out a class of random
counterexamples to the weaker decomposition. It does not prove
the decomposition for every sparse pair.

## Random block dichotomy

In $\mathrm{PG}(d,q)$ let $P=n^{-1}\sum_{i=1}^n P_i$, where the
$P_i$ are independent random point laws. They need not be identically
distributed. Write $\pi=\mathbb E P$. A short proposal means a
probability law specified in $O(D^2)$ nats by a fixed decoder.
Assume the following.

* Every realized $P_i$ is dominated by $e^{O(K)}$ times a short
  proposal. Its description may depend on the realization.
* The mean $\pi$ is dominated by $e^{O(K)}$ times a mixture of
  at most $qD^2$ short proposals.

For any fixed $a,b$ with $|\log(ab)-D|\le10K$, with probability
at least $1-e^{-\Omega(D^2)}$ the following implication holds
simultaneously for every dual law $R$ chosen after observing $P$.
Suppose $P,R$ have at most $.01$ mass each on atoms larger than
$e^K/a,e^K/b$, respectively, and their product incidence is at most
$10^{-4}/q$. Then $P$ satisfies (2) of the batching criterion.
In particular, choosing a sparse opposite side adaptively cannot
typically defeat that criterion. Only the first proposal assumption
is needed for $n\le qD^2$ and only the second for larger $n$.

**Few blocks.** Suppose $n\le qD^2$. Restrict each $P_i$ to the
light atoms of $P$ and omit blocks retaining less than half their
mass. The total omitted block weight is at most $.02$, so the
resulting sublaw has mass at least $.97$. Normalize this sublaw
and its components. Its atom cap is at most $2e^K/a$ and the
component caps are at most $2ne^K/a$ since $P_i\le nP$.
This is allowed because $D^2=e^{O(K)}$. Component proposals
lose at most a factor two under restriction. This argument is
deterministic and also works for dependent blocks.

**Transfer from a mixture.** Suppose a sublaw $P_0\le P$ of mass
at least $.6$ on light atoms satisfies
$P_0\le e^{O(K)}\sum_{j=1}^m w_j\nu_j$ for $m\le qD^2$, with
short proposals $\nu_j$ and probability weights $w_j$. Split
$P_0$ pointwise in proportion to $w_j\nu_j$, obtaining sublaws
$S_j\le e^{O(K)}w_j\nu_j$. Drop every $j$ with
$\|S_j\|_1<.04/m$ or $\|S_j\|_1<.04 w_j$. This removes at most
$.08$ mass. Normalize the rest as above. Each retained component
is dominated by $e^{O(K)}\nu_j$ and has atom cap at most
$25m e^K/a$. This proves the batching criterion without having
to encode the weights or the entire mixture.

**Many blocks.** Suppose $n>qD^2$. Set
$$
 L=\{x:\pi(x)\le e^{-20K}/a\},\qquad \tau=\pi(L).
$$
If $\tau<1/4$, then except with probability $e^{-\Omega(n)}$
we have $P(L)\le1/3$ by concentration of independent variables
$P_i(L)\in[0,1]$. Restrict $P$ to its light atoms outside $L$.
Its mass exceeds $.6$ and it is dominated by $e^{21K}\pi$.
Apply the transfer argument.

If $\tau\ge1/4$, use the normalized restriction $\pi_L$.
The incidence variance bound gives at most
$$
 O(q^{d+1}\|\pi_L\|_\infty)
 \le O(e^{D-20K}/a)\le O(be^{-10K})
$$
forms with $\pi_L(y^\perp)<1/(2q)$. For each other form the
independent variables $P_i(y^\perp)\in[0,1]$ have mean sum
at least $n/(8q)$. The multiplicative lower tail gives
$$
 \Pr\{P(y^\perp)<1/(16q)\}\le e^{-n/(64q)}.
$$
Here the usual Bernoulli tail applies to bounded variables by
convexity of the exponential on $[0,1]$. Union bounding over
fewer than $e^D$ forms costs at most $\exp(D-D^2/64)$.
Outside this failure event any admissible $R$ assigns at most
$.01+O(e^{-9K})$ mass to the exceptional forms. Product incidence
is then at least $(.99-o(1))/(16q)$, a contradiction.

## Nested lifts and the scope of the argument

One application starts with a fixed distribution on a collection of
affine fibers or binary subspaces. Each independent block selects
a member and puts a law of density at most $e^{O(K)}$ relative
to its uniform measure there. Sampling a vector uniformly and
projecting to its projective point gives a short proposal, with a
fixed default label for zero. The mean hypothesis holds, for
example, when the expected law is uniform on a specified affine
chart. Within a block the points may be arbitrarily dependent.

For a nested random lift, condition on the outer choices and cut
the construction into conditionally independent blocks of equal
weight at any one level. When there are more than $qD^2$ blocks
it suffices for the **conditional mean of their average** to be
dominated up to $e^{O(K)}$ by a mixture of at most $qD^2$ short
proposals. The internal blocks can be arbitrarily complex.
The failure bound is uniform in the outer choices, so averaging
removes the conditioning. When there are at most $qD^2$ blocks,
only the realized block proposals matter.

In particular, take a rooted tree with fixed branching number per
level, equal leaf weights and conditionally independent child
subtrees after revealing each parent level. Suppose the conditional
mean leaf law below each revealed parent has a short proposal up
to $e^{O(K)}$, and so does each realized leaf law. Use the first
level with more than $qD^2$ nodes. Conditional on the preceding
level there are at most $qD^2$ parents, so their mean proposals
give exactly the required mixture. If no level crosses the threshold,
use the leaves directly. No factor depending on tree depth enters
the proof.

Choosing the cut using already exposed
outer choices is valid if the stated conditional independence
persists. A uniform choice without replacement from a finite
population of fixed blocks also works for the many-block argument.
Indeed for a scalar test $f\in[0,1]$, the exponential moment of
the sum is the mean product of $n$ distinct entries of the list
$e^{\lambda f}$, at most the $n$th power of their arithmetic
mean. Pairwise averaging the two most unequal entries increases
the elementary symmetric sum and converges to the constant list,
proving this inequality for either sign of $\lambda$.

The remaining case includes correlated constructions whose
conditional mean at every sufficiently large cut itself has no
short proposal. The probability estimate is absolute, with no
claim after conditioning on an arbitrarily rare sparse-pair event.

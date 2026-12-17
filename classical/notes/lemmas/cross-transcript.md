# Crossed projections and a public edge transcript

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Information identity](square-root-information.md#a-one-observation-information-identity) · [Common projections](intermediate-refresh.md) · [Two-minor compression](ratio-exponent.md) · [Selection](../targets/cubic-selection.md)

**Mathematical draft.** Here is an obstruction to reducing the
signed information cost using posterior atom bounds and product
normalization alone. It uses two independent private addresses and
a common alphabet. The projection read on each side depends on
the **other** address. The same example has negligible loss for
the specific fixed-column adjacency experiment. This distinction
is important for the open polynomial threshold.

## Local claim and proof flow

Let $L=\log t$, $u=t^{7/15}$,
$k=2\lceil t^{8/15}/2\rceil$, $p=1/k$, $Q=p(1+t^{-4})$.
There exist simple graphs of order $n=\exp(u+o(1))$ with
uniform measure $\mu$ and open adjacency $A$ such that

* every closed degree is at most $Qn$, and every set of
  $1\le s\le t^{.08}$ distinct vertices has
  $(1\pm t^{-10})np^s$ common neighbors,
* for **every** probability law $\nu$ with largest atom at most
  $e^{-.6u}$ one has
  $$
   \left|\int A(x,y)\,d\nu(x)-p\right|\le t^{-8}p             \tag{1}
  $$
  except on $\mu$-mass at most $t^{-40}$ of $y$.

Let $(X,Y)$ be uniform on ordered edges. Send private labels
$Z=Z(X)$ and $W=W(Y)$ of cost $O(u^{1/4})$ each in log
likelihood. There are $\lceil L\rceil$ independent observations
conditional on the pair and its labels, each with density
$h_{X,W}g_{Y,Z}$ on a fixed probability space. Both factors are
between $1/2$ and $1/p$, each has integral one, and the product
normalizer equals one for **every** pair. Nevertheless with
$F$ the labels and observations,
$$
 \begin{aligned}
 I(X;Y\mid Z,W)&=\log(1/p)+o(1),&
 I(X;Y\mid F)&=o(1),\\
 \mathbb E\!\iint A\,d\mu_{X|F}\,d\mu_{Y|F}&=1-o(1).
 \end{aligned}                                               \tag{2}
$$
Every posterior endpoint atom is at most $e^{-.8u}$ even on
the least likely histories. The edge density under recombination
is $1-o(1)$ despite the uniform one-law estimate (1).

For the same labels, use instead the prescribed pair experiment
with fixed adjacency features and the uniform column law. Its
information loss through $\lceil u^{2/3}\rceil$ observations is
$o(1)$, as shown below. Thus (2) rules out a terminal estimate
based just on the displayed coarse hypotheses, including
separate factorization given both labels. It does not rule out
a stronger estimate using the specific fixed features or Ramsey
avoidance. We verify the local tests first, then compare the two
transcripts using the order in which each projection is exposed.

## A finite family of arrays

Put $M=\lceil\exp(u^{1/4})\rceil$, $N=\lfloor e^u/M\rfloor$,
and take $N$ vertices at each address $i\in[M]$. Give each
vertex an independent uniform array $a\in[k]^M$. Distinct
vertices $(i,a),(j,b)$ are adjacent when
$$
                          a_j=b_i .
$$
The identification uses the vertex indices even if arrays repeat.
We record three simultaneous properties of a realization.

1. On the list at each address, every assignment to at most
   $2\lceil u^{2/3}\rceil+3$ distinct coordinates has frequency
   within relative $t^{-20}$ of its uniform product probability.
   Indeed every expected count is $\exp(u-o(u))$, and the log
   number of tests is $O(u^{2/3}\log(Mk))=o(u)$. Multiplicative
   binomial concentration and a union bound suffice.

2. For any $s$ named distinct vertices, group them by their $d$
   distinct addresses. At a fresh column $j$ require that the
   values $a_j$ within each group coincide. The number of columns
   passing has mean $M p^{s-d}$ and is binomial, since the arrays
   are independent over coordinates. For $s\le t^{.08}$ this mean
   is $\exp((1-o(1))u^{1/4})$, since $.08<(7/15)/4$. Thus relative
   error $t^{-20}$ holds simultaneously for all choices, whose
   log count is $O(t^{.08}u)$. At each passing column the first
   property gives the fraction matching the $d$ required values
   within relative error $t^{-20}$ of $p^d$. Remove the at most
   $s$ named vertices to obtain the claimed common-neighbor bound.
   In particular the closed-degree slack holds.

3. For every address $i$, set of columns $S$ of size at least
   $Mt^{-60}$, and prescribed symbols $a_j^*$ for $j\in S$,
   fewer than $\lceil e^{.4u}\rceil$ arrays in list $i$ have match
   fraction differing from $p$ by more than $t^{-12}p$ on $S$.
   For fixed choices the bad probability in one array is at most
   $2\exp(-c t^{-24} p |S|)$ by binomial concentration. Even
   after choosing the bad array indices the probability of the
   stated number of failures is at most
   $\exp(-c' e^{.4u} t^{-84} p M)$ for large $t$. This pays for
   all choices of $i,S$ and symbols, of log count
   $O(M\log(k+1))$.

To see (1), condition $\nu$ on its address. Ignore addresses with
weight below $e^{-.01u}$, totaling at most $M e^{-.01u}$.
Each other conditional law has atoms at most $e^{-.59u}$.
For each such address, outside at most $2Mt^{-60}$ columns $j$,
all symbols have conditional probability within $2t^{-12}p$
of $p$ in coordinate $j$. Otherwise select a violating symbol
per column and a common direction of violation. Property 3
contradicts the resulting average over that set of columns since
the exceptional arrays have negligible conditional mass.
Averaging over addresses, use threshold $t^{-15}$ for
the exceptional address weight at $j$. Then at most $2t^{-45}$ of
the columns are exceptional, and $t^{-15}=o(t^{-8}p)$.
At every other $j$ this controls all opposite arrays $b$
simultaneously by substituting $a_j^*=b_i$ separately for
each $i$. Removing the self entry costs at most $e^{-.6u}$.

The example can also have $\alpha>t$. Use the first
$\lfloor1.2u\rfloor$ addresses and require each array to take
values in the first half of the alphabet toward later chosen
addresses, in the other half toward earlier ones. For each own
address request one array per distinct diagonal symbol. The
expected number per request is
$N p\,2^{1-\lfloor1.2u\rfloor}=\exp(\Omega(u))$,
so all requests hold simultaneously with probability tending
to one. These vertices are independent by construction and
their count exceeds $t$. This explicitly separates the local
obstruction from a Ramsey counterexample.

## Reading the opposite projection after the labels

Reveal the two addresses $Z=i,W=j$. Their costs relative to
uniform addresses are $\log M$. On an edge let $C=a_j=b_i$.
For $i\ne j$, conditional on these addresses and $C$, the two
vertices are independent uniform choices from their respective
symbol classes. The common symbol has probabilities
$(1\pm O(t^{-20}))p$ by property 1, so the conditional mutual
information at these addresses is its entropy $\log k+o(1)$.
For equal addresses the two vertices in one symbol class are
chosen without replacement, adding conditional information at
most $O(1/(Np))$, and the same entropy estimate holds.

Use outcomes $(s,s')$ uniform on $[k]^2$ as reference, and factors
$$
 h_{X,W}(s,s')=\tfrac12+\frac{\mathbf1_{s=a_j}}{2p},
 \qquad
 g_{Y,Z}(s,s')=\tfrac12+\frac{\mathbf1_{s'=b_i}}{2p}.
$$
The two coordinates separate even on recombined endpoints.
On an actual edge each coordinate returns the common symbol
with probability at least $1/2$. Conditional on it the outcomes
reveal no further information. With $2\lceil L\rceil$ draws,
the chance of seeing the common symbol fewer than twice is
$O(L2^{-2L})$, and the chance of any repeated incorrect symbol
is $O(L^2/k)$. Decoding a repeated symbol therefore has error
$d=o(1/L)$. The remaining conditional entropy of $C$ is at most
the binary entropy of $d$ plus $d\log k=o(1)$. This proves the
information part of (2). Two independent posterior draws have
the correct estimated symbol except with probability at most
$2d$ in expectation. Within a symbol class each marginal remains
uniform on at least $(1-o(1))Np$ vertices, proving the posterior
atom estimate and accounting for self coincidences in (2).

## Keeping the column law and the probes fixed

Let $T=A/Q$, $d_x=\int T_x\,d\mu$, and use the factor
$h_x=1+(T_x-d_x)/8$ and the analogous factor on the right.
Use the sampling rule with density
$h_x h_y/\int h_xh_y$ relative to $\mu$. The normalizer is
$1+O(t^{-10})$ on all distinct pairs by the degree and
codegree bounds. The same comparison holds if we also subtract
the centered own-label posterior prediction in each factor.
Indeed, by property 1 its value before centering differs
uniformly from $p/Q$ by $O(t^{-20}+1/(NQ))$. Here labels
mean the two addresses applied to independently drawn rows,
as in the private-label construction.

Consider $n_*=\lceil u^{2/3}\rceil$ observations. Given an edge
with addresses $i,j$, the probability that any observed column
vertex has address $i$ or $j$ is $O(n_*/(M Q^2))=o(1/L)$,
since the one-draw density is $O(Q^{-2})$. Consider histories
avoiding these addresses. Replace the factors by
$1+(A(x,z)-p)/(8Q)$ for column vertex $z$ and similarly on the
other side, and omit product normalizers in the likelihood.
This changes every likelihood on an edge by relative
$O(n_*t^{-10})$, since the factors are bounded below by $1/2$.
For fixed addresses and observed column vertices, the resulting
likelihood is a function of the entries of each array at
at most $n_*$ column addresses disjoint from $i,j$.
For $i\ne j$, property 1 implies its conditional expectation
given the common symbol is independent of that symbol up to
relative $O(t^{-20})$. This holds for every nonnegative
function of these tested coordinates by summing the pointwise
comparisons and using independence of the two symbol classes.
Therefore the posterior common symbol still has entropy
$\log k-o(1)$ on every such history. Address equality has
probability $O(1/M)$ under the edge law by the same frequency
estimates. Since the common symbol is a function of either
endpoint given the addresses, the final conditional mutual
information is at least $\log k-o(1)$ on average.

For an upper bound when $i\ne j$, conditional on the symbol
the modified likelihood factors and leaves the endpoints
independent. The original posterior of the two endpoints
conditional on that symbol has log density ratio
$O(n_*t^{-10})$ against this product law. Thus its conditional
mutual information is $O(n_*t^{-10})$ by divergence comparison.
On the excluded histories use the trivial $\log n$ bound, which
is harmless since $u(n_*/(M Q^2)+1/M)=o(1)$. Hence the signed
change in information is $o(1)$.

**Scope.** A proof using only separate positive factors given
the public labels, the atom cutoffs, one-law caps and the
normalizer cannot conclude that little information is lost.
In fact the public factors have identically unit normalizer,
so this obstruction to an information-loss estimate alone
does not force positive signed drift. Any attempt to exploit
the contrast must use the way the fixed adjacency columns
couple the two unknown rows. The fixed-column estimate covers
$\lceil\sqrt{u/e}\rceil$ draws whenever $e\ge u^{-1/3}$, since
the argument works for every shorter transcript as well.
The [recombination bound](cross-recombination.md) gives a different
sufficient hypothesis for small loss even with crossed probes.

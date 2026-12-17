# Weighted clique counts with a decreasing independence budget

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Sparse threshold](sparse-threshold.md) · [Earlier weighted test](clique-crossing.md#a-weighted-clique-test)

Paper lemma. The purpose is to control the blue density on large
subsets using the available bounds for every clique link. All
neighborhoods below are open. Let $C_r(W)$ be the sum over ordered
$r$-cliques in $W$ of the products of their vertex weights. Use the
original weights at every restriction, with maximum atom $\delta$ and
total weight on $W$ denoted by $m(W)$.

## A lower bound

For integers $r\ge1$, $t\ge0$, put
$$
 D_r(t)=3^{r-1}\binom{t+r}{r-1},\qquad
 c_r(t)=\prod_{i=1}^{r-1}\left(\frac{i}{3(t+r)}\right)^i .
$$
If $\alpha(W)\le t$ and the weights are nonnegative, then
$$
 C_r(W)\ge c_r(t)(m(W)-D_r(t)\delta)_+^r. \tag{1}
$$
The exponent of the basic density in $c_r$ is $\binom r2$.
It comes from reducing the remaining independence budget every time
we remove a low-degree vertex together with its neighbors.

Induct on $t+r$, the cases $t=0$ and $r=1$ being immediate. Write
$m=m(W)$, $D=D_r(t)$ and $z=(r-1)/(3(t+r))$. Assume $m>D\delta$.

* If a vertex has neighborhood weight below $zm$, remove its closed
  neighborhood. The remaining set $W'$ has independence number at most
  $t-1$. Since $D_r(t-1)=(1-3z)D$ and $zD=D_{r-1}(t)\ge1$,
  $m(W')-D_r(t-1)\delta\ge(1-z)(m-D\delta)$.
  Also $c_r(t-1)(1-z)^r\ge c_r(t)$, since
  $$
  -\log(1-z)\le\frac z{1-z}
  \le\frac{r-1}{2(t+r)}
  \le\frac{r-1}{2}\log\frac{t+r}{t+r-1}.
  $$
* Otherwise each neighborhood has mass at least $zm$ and independence
  number at most $t$. Apply (1) at $r-1$ in each of them. Summing
  with the weights of the first vertex gives at least
  $m c_{r-1}(t)z^{r-1}(m-D\delta)^{r-1}$ since $zD=D_{r-1}(t)$.
  This implies (1) by the product formula.

## Sampling centers

Take a probability law on the whole graph with $\alpha\le t$ and let
$A$ be a nonempty set. Suppose every $r$-clique has at most $H_r$
common neighbors in $A$. Write $C_r$ for its whole-graph count with
these weights, and let $p$ be the mean neighborhood mass over $A$.
For each positive integer $l$,
$$
 c_r(t)(p^l-D_r(t)\delta)_+^r\le C_r(H_r/|A|)^l. \tag{2}
$$
Draw $l$ independent uniform centers in $A$ and take their common
neighborhood $W$. Jensen gives $\mathbb E m(W)\ge p^l$. Apply (1)
and Jensen once more. For the upper bound each clique survives with
probability at most $(H_r/|A|)^l$. In particular the count on the
right can retain the savings from all earlier link caps.

## Application at the sparse scale

Suppose a graph of order $n$ has $\alpha\le t$, and for each
$1\le i\le r$ with $r$ chosen below all $i$-cliques have at most $n q^i$ common neighbors.
Assume $t/k\to\infty$, $q\asymp k/t$, $\log n\ge (k/2)\log(1/q)$.
For $1\le\Delta=o(k)$ any two sets of size at least $n e^{-\Delta}$
have ordered blue density at most
$$
 q \exp\left[O\left(\sqrt{\frac{\Delta}{k}
                      \log\frac{e k}{\Delta}}\right)\right]. \tag{3}
$$
Overlaps are allowed. This applies, for example, to a first failure of
(3) in the [threshold proof](sparse-threshold.md#transfer-proof) below
its starting boundary, with $k=o(t)$ and $q=k/(B(t+20k))$. Indeed the
ratio of successive envelopes for rows from $k$ down to $k/2$ is at
most $q$ as long as the discount increases. In this application use
only ranks $i=o(k)$, for which the cap on the discount stays inactive
uniformly because $t<S(k)$ and $S(k)/S(k-i)=1+o(1)$. The argument
below needs only these ranks. The smaller row applied to the common
neighborhood of a blue clique supplies the corresponding cap.

To prove (3), take one set as centers $A$, use the uniform law on the
other, and write $\delta\le e^\Delta/n$. It suffices to consider
$p\ge q$. Take $l=\lfloor k/4\rfloor$ and
$r=\lceil\sqrt{k\Delta/\log(e k/\Delta)}\rceil=o(k)$.
Then $\log D_r(t)=O(r\log(et/r))=o(k\log(1/q))$,
so $D_r(t)\delta\le p^l/2$. By exposing one vertex at a time
$C_r\le e^{(r-1)\Delta}q^{\binom r2}$. Also
$$
 \log\frac{q^{\binom r2}}{c_r(t)}
 =\sum_{i<r}i\log\frac{3q(t+r)}{i}
 \le O(r^2\log(e k/r)),
$$
using $\sum_{i<r}i\log(r/i)\le r^2$. With $H_r\le n q^r$, (2) gives
$$
 \log(p/q)\le \frac{\log 2}{l}+\frac{\Delta}{r}
              +\frac{\Delta}{l}+O\left(\frac r l\log(e k/r)\right).
$$
This proves (3). For instance $\Delta=k/\log k$ still gives relative
error $o(1)$. Dropping the count on the right of (2) would leave a
term of order $(r/l)\log(t/k)$ in the estimate.

## Remaining loss

At $\Delta=O(\log k)$ the relative error in (3) is $O(\log k/\sqrt k)$.
For a first failure with $t$ near $k^{1.88}$ this would be small enough
to pay a triangle error weighted by $tq^2$ on the initial graph.
For instance every neighborhood of size at least $n k^{-4}$ has
internal density at most $q(1+O(\log k/\sqrt k))$ and smaller
neighborhoods contribute at most $n^3 k^{-8}$ ordered triangles in
total. But a selection process with $t$ steps shrinking by $1-q$
per step reaches $\Delta\asymp tq\asymp k$. The error bound here
then loses its decay. Applying (3) afresh to the residual graph would
require link caps relative to its new order. Those caps are the
unresolved part of this route to the stronger starting estimate.

## Local checks

The rational diagnostic
caught a failed red-step inequality with denominator $2(t+r)$ in
the first trial. With $3(t+r)$ the scalar tests passed for all 126
sampled parameter pairs. job `sparsemoment1216b` also
checked (1) and (2) with nonzero lower bounds for ranks 2 through 5
and one to three samples on clique blow-ups of the five-cycle, the
eight-cycle with opposite pairs joined and the Paley graph of order
17. These checks are separate from the induction.

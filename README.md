# Ramsey proofs

This repository contains two Lean projects with separate build instructions.

- [Ramsey multiplicity of seven-cliques](c89d/README.md) · [Proof](c89d/PROOF.md) · [Lean statement](c89d/lean/Statement.lean)
- [Off-diagonal Ramsey numbers](#factorial-upper-bounds-for-off-diagonal-ramsey-numbers) · [Lean statements](Discard.lean) · [Build instructions](#checking-the-proofs)

## Ramsey multiplicity of seven-cliques

In a red-blue colouring of a complete graph, what fraction of seven-vertex sets must be monochromatic? Write $c_7$ for the limit of the minimum fraction as the number of vertices tends to infinity. The theorem `RamseySeven.lower_bound` gives

$$
c_7 \ge \frac{2231}{100000000000} = 2.231 \times 10^{-8}.
$$

The proof compares three ways to count clique extensions using the same labelled monochromatic seven-clique. At a minimum over vertex weights, a uniformly chosen member of that clique has the original vertex distribution. This lets us relate ordinary edge statistics to the patterns of edges between the clique and four additional vertices.

The [argument](c89d/PROOF.md) uses certificates by Lluís Eriksson and Ricardo Pinho. The [Lean proof](c89d/lean/README.md) checks the inputs and uses `native_decide` for finite computations. A [separate exact replay](c89d/README.md#reproduce-the-finite-checks) uses Python and C++. Independent review is pending. OpenAI Codex assisted with the argument, search, code, formalization and exposition.

## Factorial upper bounds for off-diagonal Ramsey numbers

Let $R(k,t)$ be the least number of vertices that forces a graph to contain a
$k$-clique or an independent set of size $t$. Write $m=k-2$ and $L=\log t$,
with natural logarithms. For every fixed $k\ge 3$, my Lean formalization proves

$$
R(k,t)\le (1+o(1))\,\frac{t^{m+1}}{m!\,L^m}
\qquad (t\to\infty).
$$

The upper coefficients at $k=4,5,6$ are $1/2$, $1/6$ and $1/24$. My second
proof gives the same bound with relative error $o(1)$ even when
**$m=o(L/\log L)$**. For $m=\lfloor t^\beta\rfloor$ with any fixed
$0<\beta<1/2$, a sharper estimate saves a factor of
$\exp((4/5+o(1))m/L)$ over my earlier uniform product bound.

### Priority and independent discovery

I credit **Jie Ma and Fulin Yang** with the first discovery of the fixed-$k$
factorial bound. Their preprint
[*Improved upper bounds on off-diagonal Ramsey numbers*](https://arxiv.org/abs/2612.22250v1)
was the first paper to establish it. I discovered the bound independently
using a different argument. Their [factorial proof](https://arxiv.org/pdf/2612.22250v1#page=8)
optimizes a weighted sum of clique counts to find a vertex whose closed
neighborhood can be deleted at small cost.

Ma and Yang submitted their paper to arXiv on **14 December 2026 at 13:31 UTC**.
My [first commit](https://github.com/jamesal1/ramsey_proofs/commit/b4330bd4078724fbb7938376d7c6d3b69b31b56f)
already contained the complete Lean proof by clique thinning. I pushed it at
**15:08 UTC** that day, after their submission and before the
[scheduled public announcement](https://info.arxiv.org/help/availability.html#announcement-schedule)
at **01:00 UTC on 15 December**.

### Two proofs by random deletion

Both arguments start with an $n$-vertex $K_k$-free graph with no independent
$t$-set. Each vertex neighborhood is $K_{k-1}$-free, so an upper bound $D$
on $R(k-1,t)$ bounds every degree. The goal is to find at least
$(1-o(1))n\log D/D$ independent vertices. This forces $n$ below
$(1+o(1))tD/\log D$. At the fixed-$k$ scale, $\log D\sim(k-2)L$, so each
step contributes a divisor $k-2$ to the coefficient. Multiplying those
divisors gives the factorial.

**1. Thinning the common neighborhoods of cliques.** I build an independent
set by repeatedly choosing a vertex and removing it together with its
neighbors. I also discard some vertices without selecting them to keep the
remaining degrees under control. The difficulty is that two adjacent vertices
can share many neighbors, so a single choice can remove both endpoints of
many edges at once. To track this overlap, I follow the common neighbors of
each original clique, even after the clique itself disappears. A vertex's
degree inside one such set is the size of the common neighborhood of a clique
one vertex larger. This gives a hierarchy ending in independent sets. By
bounding high moments of the surviving sizes, I show that all these sets
shrink together with high probability. Once each edge has few enough common
neighbors, I restart the deletion argument on the remaining graph and combine
the independent sets from the two stages.

**2. The two-hit and $j$-hit argument.** I ask how much of a single edge's
common neighborhood one move can remove. A hit is the part of that set
removed by a possible deletion. I sample two moves independently from the
same graph, giving more weight to moves that remove more of the set. If a typical
sample removes a large fraction, the two samples must overlap substantially
on average. Yet an edge is unlikely to lie in both samples because its
one-sample probability is squared. A large overlap with so few edges would
contain an independent set of size $t$. This bounds the fluctuations in a
single deletion. Using $j$ samples raises the edge probabilities to the
$j$th power, with a tradeoff in how small a set the argument can control.
For the widest range of $k$, I combine this approach with sampling through
a shared vertex and an entropy estimate that controls many common
neighborhoods at once.

### Growing cliques and the exponential saving

When $k$ grows, the small losses at each induction step accumulate. My first
uniform estimate keeps track of them in the product

$$
P_m(t)=\frac{t^{m+1}}
{m!\displaystyle\prod_{i=1}^{m}\left(L-(1+5/i)\log(iL)\right)}.
$$

For every fixed $0<\beta<1/2$ and all sufficiently large $t$, the following
holds **simultaneously for every integer $1\le m\le t^\beta$**.

$$
R(m+2,t)\le
\left\lceil P_m(t)\exp\left(-\frac{4\max\{m-100L^2,0\}}{5L}\right)\right\rceil.
$$

For example, taking $m=\lfloor t^{1/3}\rfloor$ reduces the product before
rounding by a factor of $\exp((4/5+o(1))t^{1/3}/\log t)$. This extra
saving begins at $m>100L^2$, so it leaves the fixed-$k$ coefficient unchanged.

There is also a direct comparison with the classical binomial bound.
For $1\le i\le m\le t^\beta$, the loss $(1+5/i)\log(iL)$ is at most
$\beta L+6\log L+5/e$. Each divisor therefore exceeds $c_\beta L$ for
large $t$, where $c_\beta=(1-\beta)/2$. Using
$\binom{t+m}{m+1}\ge t^{m+1}/(m+1)!$ gives

$$
\frac{P_m(t)}{\binom{t+m}{m+1}}\le \frac{m+1}{(c_\beta L)^m}.
$$

### Further results

- **A more precise recurrence.** Set $b_0=L$ and
  $b_{i+1}=b_i+L-\log b_i$. For any fixed $0<a\le\beta<1/2$ and integer
  $r\ge 0$, uniformly over $t^a\le m\le t^\beta$, I obtain
  $R(m+2,t)\le\lceil\exp(b_m+o(m/L^r))\rceil$. For $m\le t^\beta$ with
  $\beta<1/3$, the bound is within a polynomial factor of $\exp(b_m)$.
- **An explicit error at five.** For $t\ge\exp(\exp(5000))$,
  $R(5,t)\le \frac{t^4}{6L^3}\left(1+\frac{(13/3)\log L+1000}{L}\right)$.
  The threshold simplifies the proof and is far beyond practical values.
- **Independent sets without a forbidden clique.** Suppose an $n$-vertex
  graph has average degree at most $d$, every adjacent pair has at most
  $d^2/n$ common neighbors, and $d(\log d)^{11}\le n\le d^{5/3}/\log d$.
  For $d\ge\exp(\exp(5000))$, the graph contains an independent set of
  size at least $(n/d)(\log d-5\log\log d-1010)$.

### Guide to the Lean proofs

The [root module](Discard.lean) imports both proofs and states the main
graph results using Mathlib predicates. The [release ZIP](ramsey_proofs.zip)
contains the off-diagonal project. The seven-clique project is in [c89d](c89d/README.md). The [first release](https://github.com/jamesal1/ramsey_proofs/tree/b4330bd4078724fbb7938376d7c6d3b69b31b56f)
preserves the original clique-thinning proof.

| Result | Where to look |
| --- | --- |
| Fixed clique size | [`ramsey_factorial`](Discard/Factorial.lean), [clique thinning](Discard/TowerThinning.lean) |
| Two-hit and general $j$-hit estimates | [`independence`](Discard/HitBound.lean), [`many_hit_root`](Discard/ManyHit.lean) |
| Uniform factorial bound and explicit error at five | [`ramsey_growing`](Discard/HitGrowing.lean), [`ramsey_five_quantitative`](Discard/HitFive.lean) |
| Exponential saving | [`ramsey_half_eventually`](Discard/HalfBound.lean) |
| Recurrence for growing cliques | [`ramsey_adaptive`](Discard/AdaptiveBound.lean), [`ramsey_ideal_all_orders` and `ramsey_ideal_polynomial`](Discard/IdealBound.lean) |
| Independent sets | [`codegree_independent_set` and `local_independent_set`](Discard.lean) |

The [extension to exponents below $4/9$](Discard/CenteredRows.lean) for the
polynomial-factor comparison is **conditional**. The theorem
`polynomial_of_hierarchy` assumes a family of local estimates
(`RankEstimate`). The unconditional polynomial-factor comparison above
holds for every fixed $\beta<1/3$.

### Checking the proofs

The project pins Lean and Mathlib to v4.36.0. With
[Elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root.

~~~sh
lake exe cache get
lake build Discard
lake env lean Discard.lean
~~~

The last command prints the axioms used by the main declarations.
For the fixed-clique theorem, `Discard.ramsey_factorial` bounds the Ramsey
number directly and `ramsey_factorial_graph` gives the equivalent graph
statement.

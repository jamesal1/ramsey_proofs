# Many cliques from a small independence number

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Elementary count](sparse-clique-moment.md) · [Deletion estimate](growing-divisor.md#paying-only-for-large-observations)

**Mathematical draft.** Let $r\to\infty$, $t\le r^4$,
$A_r=\log(t/(r^{3/2}\log t))\to\infty$. For a graph $G$ with
$\alpha(G)<t$ write $C_r(G)$ for the probability that $r$ iid
uniform vertices form an ordered clique. For an absolute $c>0$,
$$
 |G|\ge (t/r)^{4r}\quad\Longrightarrow\quad
 C_r(G)\ge \left(c\,\frac{r A_r}{t}\right)^{\binom r2}. \tag{1}
$$
This gains a factor of order $A_r$ in the effective density of
the elementary clique count. The order condition is stronger.
The proof uses only the earlier deletion estimates and elementary
weighted clique lower bound. It precedes the new short-clique
application logically.

## A rectangle test using two cliques

Fix $r,t$ and put $P=A_r/100$. For $\lceil r/\log r\rceil\le i\le r$
write $h=i/t$, $L=\log(1/h)$, $q=Ph$, $N_i=\exp(4iL)$.
In this range $t\le i^5$, $P\le L/100$,
$\log t=O(\log i)$ and $X_i=t/(i^{3/2}\log t)\ge e^{100P}$.
Suppose $\alpha(G)<t$, $n=|G|\ge N_i$ and
$$
 C_i(G)\le q^{\binom i2}.
$$
For any $U,V$ of sizes at least $n\exp(-2Pi)$ we claim the
open density $p=p(U,V)$ is at most $h\exp(12P)$. They may overlap.

Suppose $p\ge h$. Write $s=\lfloor i/2\rfloor$, $l=i-s$.
Take $s$ independent points in $V$ and $l$ independent points
in $U$. Let $Z$ be the probability of a clique on the first side
and all cross edges. The [elementary moment](sparse-clique-moment.md#sampling-centers)
before estimating common links above gives
$$
 Z\ge c_s(t)(p^l/2)^s.
$$
Indeed $\log D_s(t)\le sL+O(i)$ and
$\log c_s(t)=-\binom s2 L+O(i^2)$ by the product there, with
the same bounds at $l$. The order condition pays for the atom term
$D_s(t)/|V|$ even at $p=h$.

Now expose the $s$ points first. On the event they form a clique,
let $b$ be their common neighbor fraction in $U$. Thus
$Z=\mathbb E[\mathbf1_{\rm clique} b^l]$. If $b\ge 2D_l(t)/|U|$,
the elementary moment inside this common neighborhood shows that
the probability of completing to an $i$-clique is at least
$c_l(t)(b/2)^l$ over the $l$ draws. The discarded contribution
to $Z$ is at most
$$
 (2D_l(t)/|U|)^l\le
 \exp[-l((4i-l)L-2Pi-O(i))]=o(c_s(t)(h^l/2)^s).
$$
Indeed the leading loss on the left is at least $1.6i^2L$
eventually versus $(3/8+o(1))i^2L$ on the right.
Counting completed cliques under the original law yields
$$
 q^{\binom i2}\ge C_i(G)
 \ge e^{-2Pi^2}\,2^{-i-1}c_s(t)c_l(t)p^{sl}.
$$
The restrictions to the specified sides cost at most $2Pi^2$
in the logarithm. Hence
$$
 \log(p/h)\le\frac{2Pi^2+\binom i2\log P+O(i^2)}{sl}
 \le 12P
$$
eventually. No pointwise cap on a clique link has been imposed.

## What the test forces

Under the same small-count assumption the open density of $G$
must exceed $q$. Otherwise use the [sparse deletion proof](growing-divisor.md#selection-and-closure)
in dimension $i$, with $C=e^{13P}$, on the uniform law.
Here are the hypotheses needed for this invocation.

* Initial looped density is at most $q+1/n$. The potential uses
  coefficient $n\exp(-10i-1.004qv)$ at pivot $v\le t$, above one
  since $\log n\ge4iL$. Under the invariant $F\le1.001q$,
  trim at $1.002q$ as in that proof.
* Two tested laws each bounded by $e^{10i}$ times the current law
  have squared mass at most $e^{(32+1.004P)i}/n$. Discard atoms
  above $e^{(40+1.004P)i}/n$ at loss $e^{-8i}$ per law. The
  renormalized laws are mixtures of uniforms on sets of size at
  least $ne^{-2Pi}$ by the capped simplex argument. The rectangle
  test and the negligible diagonal give density below $Cq$.
* $1/q,C$ are polynomial in $i$, $Cq=o(1)$, and
  $P^2 C/X_i=o(1)$. These suffice for the [large-observation proof](growing-divisor.md#paying-only-for-large-observations).
  Specifically $q\ge i^{-4}$ here still gives log density costs
  $O(\log i)$, and polynomial factors times $e^{-\Omega(\sqrt i)}$
  are negligible. The total drift relative to $q$ over $t$ steps
  is $O(tq^2 C\log i/\sqrt i)=O(P^2 C/X_i)=o(1)$.
  All bounds are uniform in the indicated rows.

This would produce $t$ independent vertices. Thus either the
clique count already exceeds $q^{\binom i2}$ or the average
degree exceeds $qn$.

## Iteration in neighborhoods

Put $i_0=\lceil r/\log r\rceil$. Use
$B_{i_0}=2^{-i_0} c_{i_0}(t)$ and define
$$
 B_i=B_{i-1}\left(\frac{iP}{2t}\right)^{i-1}.
$$
We claim $C_i(G)\ge B_i$ on every graph of order at least $N_i$
with independence number less than $t$. The base follows from
the elementary count since $D_{i_0}(t)/N_{i_0}=o(1)$.
Throughout, $B_i\le (Pi/t)^{\binom i2}$ by its product formula.
Consequently if the small-count assumption fails the claim holds.

Otherwise the average degree exceeds $qn$. Write $d_x$ for the
degree of $x$. In the neighborhoods with $d_x\ge N_{i-1}$ the
inductive claim applies. Therefore Jensen gives
$$
 C_i(G)\ \ge\
 B_{i-1}\mathbb E_x\left((d_x-N_{i-1})_+/n\right)^{i-1}
 \ \ge\ B_{i-1}(q/2)^{i-1}.
$$
Here $N_{i-1}/N_i\le e^4(i/t)^4=o(q)$ by the derivative of
$4x\log(t/x)$. This proves the iteration.
Finally $\sum_{i\le r}i\log(r/i)=O(r^2)$ and
$i_0^2\log P=o(r^2)$. Hence
$\log B_r\ge\binom r2\log(rP/t)-O(r^2)$, proving (1).

As a boundary check the disjoint union of $t-1$ equally sized
cliques with large components has $C_r\sim(t-1)^{1-r}$ if the
component size is much greater than $r^2$. This exceeds (1)
throughout the range. The exact local check
passed in job `cliqcomp1216a` on nine examples with
overlapping, identical and disjoint sides in a blow-up of a seven-cycle.
It checks the two-step count, completion threshold and recurrence
inequalities. The graph proof is conditional on the linked estimates
and has not been formally verified.

## Extension to weights

Let $\mu$ be any vertex probability law with
$\sum\mu^2\le 1/(8N)$, $N=\lceil(t/r)^{4r}\rceil$.
Then (1) holds for iid draws from $\mu$ after decreasing the
absolute $c$. Indeed among $2N$ independent samples the expected
number of colliding pairs is less than $N/4$. With probability
at least $3/4$ there are at least $N$ distinct vertices. Use
one representative per distinct vertex and apply (1) on any $N$
of those representatives. Counting ordered clique tuples of
sample indices in expectation yields the extra factor
$(3/4)N^r/(2N)^r$ or better, since the upper count is at most
$(2N)^r$ times the desired clique probability. This factor is
absorbed into $c$.

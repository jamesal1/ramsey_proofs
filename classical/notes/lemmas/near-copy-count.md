# Counting pairs of vertices with nearly identical neighborhoods

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Use in the last interval](terminal-books.md) · [Squared codegree estimate](book-signed.md#results)

**Mathematical draft outside Lean.** Let $L=\log t$, $t^{-1}\le p\le
t^{-.49}$, $D=pn$, $t^{1.4}\le D\le t^{11}$, and suppose a graph
on $n$ vertices satisfies, for a fixed $C$,

* every degree is at most $D$,
* every adjacent pair has at most $Dt^{-.1}$ common neighbors,
* there are at most $CnpD^2$ triangles and $\alpha\le CL/p$.

Write $c_{zw}$ for open codegrees on **all** distinct pairs.
For each fixed $\gamma>0$,
$$
 \boxed{\sum_{z\ne w:\ c_{zw}\ge D/L^2}
 \exp[-\gamma L(1-c_{zw}/D)]\ll_{C,\gamma} n/p.}             \tag{1}
$$
The independence bound alone would allow $O(L/p)$ near copies
per vertex. The factor of $L$ matters when two pages in a book
can survive together.

## A tail estimate

For fixed $z$ and $L^{-2}\le h\le 1$ there are at most
$O(h^{-400}L/p)$ vertices $w$ with $c_{zw}\ge hD$.
If the set is nonempty, take 400 independent uniform samples
in $N(z)$, with replacement. Each candidate covers all samples
with probability at least $h^{400}$. For adjacent candidates
the joint probability is at most $(t^{-.1}/h)^{400}$ since
$|N(z)|\ge hD$. The expected number of edges retained is $o(1)$
using $n\le t^{12}$. Delete one endpoint per edge and use the
independence bound.

For $1/L\le\delta\le .01$ let $V_\delta$ consist of vertices
with at least $s=\lfloor p^{-1/3}\rfloor$ partners of codegree
at least $(1-\delta)D$. We claim
$$
 |V_\delta|\ll_C \delta n.                                  \tag{2}
$$
Choose a maximal collection of disjoint sets consisting of such
a center and all its partners. Every other center is within
$4\delta D$ of some chosen center in symmetric difference of
open neighborhoods, by a common member. Assign uncovered centers
to those sets. Now each set has size at least $s$, and its
members are pairwise within $8\delta D$. Each has degree at
least $(1-\delta)D$, so every set is independent by the edge
codegree cap. Split each into groups of size exactly $s$, losing
at most half of the total mass. Write $fn$ for the number
retained. We need only prove $f=O_C(\delta)$, so assume $f\ge\delta$.

## Sampling the groups

Let $d_{ij}$ be the density between two groups, including zeros
on the diagonal. Then
$$
 \sum_{i,j}s^2d_{ij}(1-d_{ij})\le8\delta Dfn.
$$
Compare two independent entries of each block. Their disagreement
probability is $2d_{ij}(1-d_{ij})$. Resample one endpoint at a
time. For each resampling, summing disagreement over the opposite
vertex costs at most $8\delta D$ by construction.

Select each group independently with probability $\pi=c s/D$
for a small absolute $c>0$. The expected number is $M=cf/p$.
There are at most $2D/s$ partners of density above $1/2$ per
group, so the expected number of selected dense pairs is at
most $2cM$. On all other pairs the expected total selected edge
count is $O(\pi^2\delta Dfn)=O(\delta s^2 M)$ by the last display.
Every triangle uses three groups, so the expected triangle count
is at most $C\pi^3npD^2=O_C(s^3)$, which is $o(sM)$ since
$f\ge1/L$. By concentration of group count and Markov's inequality
we can retain at least $M/4$ groups after deleting one group per
dense pair, then remove one vertex per remaining triangle.
This leaves a triangle-free graph of order $\Omega(sM)$ and mean
degree at most $O_C(\delta s)$. By the triangle-free case of
[(2) of the signed estimate](book-signed.md#results), or the
[triangle-free estimate used in the factorial proof](two-hit.md),
it has independence number at least
$\Omega_C(sM L/(\delta s))$ since $\log(\delta s)\gg L$.
Comparing to $CL/p$ proves (2).

Finally the number of ordered pairs with $c_{zw}\ge(1-\delta)D$
is at most $ns+O_C(\delta n L/p)$ by (2) and the fixed-center
bound at $h=.99$. Group deficits $1-c_{zw}/D$ in intervals of
length $1/L$ up to $.009$. The sum in (1) over these intervals
is at most
$$
 O_C(n/p)\sum_{j\ge0}(1+j)e^{-\gamma j}.
$$
For larger deficits use the fixed-center bound at $h=L^{-2}$
and exponential decay. This proves (1).

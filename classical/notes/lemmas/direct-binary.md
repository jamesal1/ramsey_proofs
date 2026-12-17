# A growing correction to the binary Ramsey multiplier

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Regime comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. All logs here are natural unless marked.

Take the [binary ordered graph](binary-ratio-prefactor.md) in dimension
$m=k-1$, with independent uniform labels $(x,y)$ subject to $x\cdot y=1$.
Write $P_t$ for its exact probability of independence on prescribed
positions and $T=((t-1)!/P_t)^{1/(t-1)}$. For $k\le t=O(k)$,
$$
 \boxed{R(k,t)-1\ge T\left(1+\frac{\ln\ln\ln t-o(1)}{t}\right).}
$$
This improves the [priority estimate](binary-linear-window.md#an-alteration-gain-at-order-1t)
for the same $T$. It concerns the order after deletion. The key is to
shorten each witness at both ends before testing hypergraph cycles.
An overlap connecting two shortened edges then has rank slack even at
rational ties. Labels outside the shortened edges still affect the
probabilities and must be tracked separately.

## Overlaps at the larger sample size

It suffices by taking subsequences to work with $m/t\to p\in(0,1]$.
Put $d=t^{1/5}$, $B=\lceil t^{1/10}\rceil$,
$N=\lfloor T d^{1/(t-1)}\rfloor$.
The exact count gives $\log_2 N=(1-p/2)m+o(m)$.
Call each independent $t$-set a witness, its set of positions its
support, and the middle $t-2B$ positions its core.
Make a hypergraph with one edge per retained witness on its core,
allowing parallel edges. Every vertex has expected degree at most
$d$, even given its own label, by transitivity of the linear group
and $\binom{N-1}{t-1}P_t\le d$. This holds for every invariant
retention test below. The expected total number of witnesses before
testing is at most $Nd/t$.

Use tests 1–3 of [short selections](binary-linear-window.md#controlling-short-selections)
with the displayed $B$ and also with $\lfloor B/9\rfloor$,
and the full path and simultaneous thinned
matrix tests there. These tests
fail conditionally on a witness with probability $o(1/d)$.
Here are the quantitative details justifying the changing parameters,
including $p=1$.

* The end rank deficit exceeds $\ln^2 t$ with probability
  $\exp(-\Omega(\ln^4 t))$ by the summand ratio
  $O(1)m^j 2^{-j(j+1)/2}$ for deficit $j$. Otherwise the rank path
  after the first step samples increases without replacement at
  rate $p+o(1)$. The lower bounds at indices $i\ge p\sqrt B/32$
  there fail with probability $O(\exp(-c\sqrt B))$ by summing
  the exponential tails. For the full path deviations from $mi/t$
  of size $2t^{3/4}$ the corresponding error is
  $O(t\exp(-c\sqrt t))$.
* Given these paths the short-sum bounds sum to
  $O(\exp(-c\sqrt B))$ over $i\ge\sqrt B$, and the selection
  bound sums to $O(\exp(-cB))$ over $s\ge\sqrt B$.
  Use reversal for forms. The matrix test has error
  $2^{-\Omega(t^{3/2})}$ by the union bounds in the linked proof.
  All these estimates use only the specified positive lower rate
  and the path bounds.

Hit failed witnesses individually at expected cost $o(N/t)$.
Process the retained hypergraph on the original positions and take
the union of all deletion sets at the end. We need two estimates
uniform in prescribed labels, for some $c>0$.

1. Given the labels of one retained witness, the conditional expected
   number of other retained witnesses meeting its support in at least
   two positions, with at least one such position in the new core,
   is at most $\exp(-ct)$.
2. Given labels on any set of at most $t^2$ positions, the conditional
   expected number of retained witnesses meeting this set in
   $2\le\ell\le\tau t$ positions, with at least one such position
   in the new core, is at most $\exp(-ct)$.

To prove 2, consider the point and form ranks $u,v$ on the overlap.
For $2\le\ell<\sqrt B$ let $a$ and $b'$ be the numbers of overlapping
positions among the first and last $B$ positions of the new support.
By test 3, $u\ge\ell-a+\mathbf1_{a>0}$ and
$v\ge\ell-b'+\mathbf1_{b'>0}$. As $a+b'\le\ell-1$,
$u+v\ge\ell+2$. More importantly, if one end has many positions
its rank can be smaller than $p/2$ times their number. To address this
we also hit all subsets of size $2\le s<\sqrt B$ anywhere in the
list of point or form rank $j<1+(s-1)p_t/2-1/4$, with $p_t=m/t$.
Their expected total
number is bounded by summing
$$
 N^s 2^{-m(s-j)+O(s^2)}
$$
over such $s,j$. Since $\log_2 N=(1-p_t/2)m+O(\log t)$ the total
is $N2^{-\Omega(t)}$. Add the corresponding rank tests to retention,
requiring the inequalities on all such subsets of a witness.
Failure of these added tests is covered by the global deletions.

Thus in the preceding two rank bounds we may replace each nonzero
indicator by $1+(s-1)p_t/2-1/4$ for its side size $s$.
Writing $w=\ell-a-b'\ge1$ and $j'$ for the number of occupied ends,
this gives
$$
 u+v\ge\ell+1+(\ell-1)p_t/2
       +(w-1)(1-p_t/2)+j'(3/4-p_t/2).
$$
The extra terms sum to at least $1/4$. For
$\sqrt B\le\ell\le\tau t$, the first-half and second-half split
in the [overlap proof](binary-linear-window.md#cost-of-an-overlap)
gives full rank on the opposite sides by test 1. On the tested
sides apply test 2 when the part has size at least $\sqrt B$,
and the new cutoff otherwise. To ensure linear slack throughout,
apply test 2 with $\lfloor B/9\rfloor$ as well. Thus at least
one part has rank at least $3p/4$ times its size and size at least
$\ell/2$, giving
$u+v\ge\ell+(p_t/2+p/16)\ell$ for large $t$.

The orbit estimate $O(P_t)2^{m(2\ell-u-v)+uv}$ times
$\binom Nt(t^3/N)^\ell$ is now exponentially small in $t$ for
$\ell<\sqrt B$, and exponentially small in $t\ell$ thereafter
by taking $\tau<p^2/32$. This proves 2.
For 1, larger overlaps with one support use the intermediate and
nearly full overlap estimates there. They give $2^{-\Omega(t^2)}$
and $2^{-\Omega(th)}$ after counting choices, respectively, where
$h=t-\ell\ge1$, since the former's quadratic slack absorbs the factor
$Nd/t$. These estimates require only the matrix and path tests.

## Local trees and a degree cap

Hit pairs of edges sharing two or more core vertices at expected
cost at most $(Nd/t)\exp(-ct)$ by 1. Also hit all loose cycles of
lengths $3$ through $4J+4$ where $J=\lceil\sqrt t\rceil$.
In a loose cycle consecutive cores meet in single distinct vertices
and there are no other core intersections. To count one, start with
an edge and expose each successive witness including its whole
support. The overlap with the preceding union of supports is at most
$2+(4J+5)2B<\tau t$ since each support adds just $2B$ positions
outside its core. If the overlap is a single position the expected
branching factor is at most $td$ by the one-label bound. Otherwise
it is at most $\exp(-ct)$ by 2, since the overlap includes a new
core vertex. Closing the cycle always costs at most $\exp(-ct)$
by 2. The total expected cost is $o(N/t)$ since
$(td+1)^{4J+4}=\exp(o(t))$. After these vertex deletions the incidence
graph has girth greater than $2(4J+4)$, since a shortest cycle
corresponds to one of the indicated configurations. Keep deleted
vertices as isolated placeholders.

For a fixed vertex its original retained degree has variance at
most $d+dt\exp(-ct)$, since two sets sharing only that vertex
are independent by transitivity, and property 1 bounds the other
off-diagonal contributions. Put $\xi=d^{-1/4}$ and
$\Delta=\lceil(1+\xi)d\rceil$. Mark vertices of original retained
degree above $\Delta$. Their expected number is $O(N/\sqrt d)$.
Delete each marked vertex independently with probability
$3\ln d/(\xi t)$. This costs $o(N/t)$ in expectation. Hit the
remaining edges having at least $\xi t$ marked vertices individually,
at expected cost at most $(Nd/t)d^{-3}=o(N/t)$.
In every other edge retain just $b+1=\lfloor(1-\xi)t-2B\rfloor$
unmarked vertices, arbitrarily. Hitting these shortened edges suffices.
The new hypergraph has maximum degree $\Delta$ or less and no shorter
cycles.

## Greedy selection on the trees

Give each vertex independent uniform arrival time in $[0,1]$.
Accept in increasing order unless acceptance completes an edge.
For analysis and execution, first fill missing degrees up to
$\Delta$ with fresh edges, each using $b$ new children, continuing
on these children to depth $2J+2$ in edges. Restrict the result to
the original vertices. Every original vertex now sees a regular
hypertree to depth $J$, by the girth estimate.

In a branch with the parent edge removed, the probability of
acceptance by time $x$ on the regular tree has recursion
$$
 (Ff)(x)=\int_0^x (1-f(s)^b)^{\Delta-1}\,ds .
$$
Indeed before the parent arrives its child branches are independent
on a tree and a blocking edge needs all $b$ children accepted.
For the actual graph truncate at distance $J$. Bounds follow
by declaring every boundary child unavailable, or available from
its arrival time, and alternating the two bounds inward. This
sandwich holds pointwise since a decision only depends on earlier
arrivals, which cannot be blocked through a later parent.
The two extremal computations use disjoint branches. At the root
use power $\Delta$ instead. Each application bounds the difference
by $\Delta\int_0^x b s^{b-1}|f(s)-g(s)|\,ds$ since both inputs
are at most $s$. The total uncertainty is thus at most
$\Delta^J/J!=o(1/t)$.

The fixed point $f$ is specified by
$\int_0^{f(x)}(1-u^b)^{1-\Delta}\,du=x$.
It lies between the same iterates. With the root power the
acceptance probability at time one is therefore
$$
 f(1)-f(1)^{b+1}/(b+1)+o(1/t).
$$
Let $y=\ln\ln d-2\ln\ln\ln d$ and $z=(y/\Delta)^{1/b}$.
At $z$ the defining integral is at most
$z+O(y e^y/b)$, using
$(1-u^b)^{1-\Delta}\le\exp(\Delta u^b/(1-y/\Delta))$
and $e^v-1\le ve^v$. This is less than one because
$ye^y=o(\ln d)$ and $1-z\sim(\ln d)/b$.
Hence $f(1)\ge z$ and the increasing root expression is at least
$z-o(1/t)$ since $z^b=o(1)$. On multiplying by $N$, we have
$$
 Nz=T\left(1+\frac{\ln\ln\ln d+o(1)}t\right)
$$
by $(\xi+B/t)\ln d=o(1)$. Since $d=t^{1/5}$,
$\ln\ln\ln d=\ln\ln\ln t+o(1)$. Subtract the $o(N/t)$ total expected deletions.
Every surviving graph is clique-free at size $k$ by triangularity
and has no independent $t$-set, proving the claim.

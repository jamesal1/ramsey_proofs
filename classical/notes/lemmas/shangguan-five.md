# Can the hexagon argument reach five?

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft · [Comparison](../../README.md) · [Hexagon parameters](constructions-to-factorial-gap.md#where-the-logarithms-went)

**The positive constant for five remains open here.** There is a
geometric obstruction substantially stronger than a mismatch of
parameters. In the promising orientation of the Ree–Tits octagon the
distance-six graph has the right density and spectral cutoff. But the
independent midpoint cuts almost surely leave so many five-cliques
that even after the proposed vertex sample, every induced $K_5$-free
subgraph has vanishing relative order.

The uncut graph and independent fair signs per endpoint and
midpoint actually attain the required independent-set estimate.
They fail at the clique test on the very same graph. The proof
below uses spectral estimates and hypergraph containers. Only the
small example has been checked computationally. Nothing here is
formalized in Lean.

## Proof flow and target

Write $L=\log q$ and $k=\lceil A qL\rceil$. Seek a $K_5$-free graph
of order $n=q^{O(1)}$ with at most $(CM/k)^k$ independent $k$-sets
for $M=n/q^3\gg k$. A Bernoulli sample with probability $k/(2CM)$
has expected independent-set count at most $2^{-k}$ and typically
order $\Theta(kq^3)$. If the allowed $q$ form an unbounded increasing
sequence with bounded successive ratio, choose the largest one with
$k\le t$. Then $q=\Theta(t/\log t)$ and this would give
$R(5,t)=\Omega(t^4/\log^3 t)$ for all sufficiently large $t$.
Without a gap estimate this calculation alone only works along a
subsequence.

1. Check the clique obstruction and the scale $M$ on the same graph.
   In particular, adapting the counting argument cannot by itself
   change $n/M$.
2. In the octagon, cancel the large negative eigenvalue using an
   entrywise lower bound. Apply this to both sparse sets and
   common neighborhoods of small cliques.
3. Bound the number and codegrees of five-cliques with distinct
   centers. Test the cuts and sample together, allowing arbitrary
   vertex deletions afterwards.

### What transfers from four

In [Shangguan, §§1–3 and 6](https://arxiv.org/pdf/2612.25127),
$q=2^{2h+1}$, the incidence graph has girth 12 and each
distance-four pair has a unique central point. The absence of a
Kantor configuration forces a triangle in any putative four-clique
to use one common center. Two signs at that center kill the
triangle. See also [Han, Ihringer and Van Maldeghem, §4](https://arxiv.org/pdf/2609.32461).
Regularity uses paired signs. The independent-set bound uses
both a small-eigenvalue estimate and a separate description of
low-degree remainders. Here $n\sim q^5$, density $\sim1/(2q)$,
spectral error $O(q^2)$ and the remainder scale is $q^3$.
The output order is $\Theta(k q^2)$. Merely permitting one more
clique vertex in this same host cannot suffice. In fact the
$K_4$-free upper bound already precludes the requested sample.

For comparison the ordered incident flags in projective dimension
four have order $\asymp q^7$ before sampling. The triangular argument
excludes $K_5$. But any ordered stream of length $\asymp q^4\log q$
has independence number $\Omega(q\log q\log\log q)$ by
[Davis and Codex, flag obstruction](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/flag-obstruction/).
This applies to every induced sample in inherited order. In
particular the desired count with $M\asymp q^4$ is impossible there,
by the sampling argument above. The [five-clique paper](https://github.com/openai/math/tree/main/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026)
and [the portfolio's common quotient](intermediate-refresh.md) use
different allowances for the stream length and independence number.
For the latter the fixed-five divisor is
$(\log t)^3(\log\log t)^3$ up to constants.

## A random cut of the octagon still has many five-cliques

Use the [Ree–Tits octagon](https://arxiv.org/pdf/2607.18560#page=22) of order $(s,u)=(q,q^2)$, with $q=2^{2h+1}$.
There are $s+1$ points per line and $u+1$ lines per point. Join
points at incidence distance six in the graph $D$. The unique
six-step path has a central **line**. For each line independently
choose a random subset of its centered edges to retain. Allow
arbitrary dependence within a line, subject only to a fixed
positive lower bound on the inclusion probability of each edge.
This includes independent fair signs at the endpoints for each
center and random balanced bipartitions of the branches at each
center. A branch is determined by the point on the central line
closest to an endpoint. The two branches of an edge are distinct.

**Claim.** With probability tending to one over these cuts and
an independent uniform sample of $m=\Theta(q^4\log q)$ vertices,
every induced $K_5$-free subgraph of the sample has order at most
$O_\gamma(m q^{-\gamma})$ for each fixed $0<\gamma<1/5$.
The conclusion holds also for independent vertex sampling with
this expected order. In particular one cannot obtain the target
by keeping a positive fraction after vertex alteration. This
does not rule out general coordinated cuts between centers,
deliberately chosen rare samples, or deleting individual edges.

### Scale check

Let $A_i$ be the matrices for point-graph distance $i$ (incidence
distance $2i$), $A_0=I$, $A=A_3$. Counting outward by girth 16 and
diameter 8 gives
$$
 n=(s+1)(1+su+(su)^2+(su)^3)\sim q^{10},\qquad
 d=s(u+1)(su)^2\sim q^9,\qquad p=d/n\sim1/q .
$$
There are $n(u+1)/(s+1)\sim q^{11}$ lines. The spectral error on
$\mathbf1^\perp$ is $O(q^6)$, calculated below, so the corresponding
cutoff is $q^7\sim n/q^3$. The dual orientation $(q^2,q)$ gives
$n\sim q^{11},\,p\sim q^{-2}$. Its spectral cutoff is of order
$q^7$ (error of order $q^5$), giving only
$n/M\asymp q^4$ instead of $(q^2)^3$. This comparison concerns
the spectral route alone.

### Cancelling the large negative eigenvalue

Put $H=A_1$, $v=su$, $k_1=s(u+1)$. The distance recurrences are
$$
\begin{aligned}
 H^2&=k_1I+(s-1)H+A_2,\\
 HA_2&=vH+(s-1)A_2+A,\\
 HA&=vA_2+(s-1)A+(u+1)A_4,\\
 HA_4&=vA+(s-1)(u+1)A_4 .
\end{aligned} \tag{1}
$$
Indeed at distance one through three there is a unique line
toward the root, and at distance four every line has a unique
point closer. Substitution gives the nontrivial eigenvalues
of $H$ among $-u-1$ and $s-1+w$ for $w=0,\pm\sqrt{2v}$.
For the latter, $A$ has eigenvalue
$(w^2-v)(s-1+w)-k_1w=O(q^{9/2})$. On the $-u-1$ eigenspace
its eigenvalue is $-u^2(u+1)$. Thus with $P_-$ the orthogonal
projection onto this last space and $\mathbf J$ the all-ones
matrix,
$$
 A=p\mathbf J-u^2(u+1)P_-+E,\qquad
 \|E\|=O(q^{9/2}),\qquad\|A-p\mathbf J\|=O(q^6).           \tag{2}
$$
For $i=0,1,2,3,4$ the corresponding bounds for $\|A_i\|$ on
$\mathbf1^\perp$ are $O(1),O(q^2),O(q^4),O(q^6),O(q^6)$,
using $\sum A_i=\mathbf J$ for the last.

The key observation is that $A-u^2 H$ is an entrywise minorant
of $A$, and on the exceptional eigenspace it is **zero**.
On the other nonprincipal spaces its norm is $O(q^{11/2})$.
The principal eigenvalue is $d-u^2 k_1=d(1-1/s^2)$. Consequently
$$
   2e_D(S)\ \ge\ p(1-1/s^2)|S|^2-O(q^{11/2}|S|). \tag{3}
$$
In particular the density is at least $c/q$ for all
$|S|\ge C q^{13/2}$. Counting the negative entries as a
penalty is permissible for indicators of vertex sets.

### Two conclusions for the same graph

The lower density estimate holds also with high probability for
the following cut. For each pair $(x,\ell)$ of point and line
at incidence distance three take an independent fair sign, and
keep an edge when its two signs at its midpoint differ. Let $U$
be this signed incidence matrix, zero elsewhere, and let $V$
split each column by the closest point on the central line.
Then the cut adjacency matrix is
$$
    A'=(A-UU^\top+VV^\top)/2 .
$$
Indeed pairs from distinct branches have a simple six-step path
and hence the unique geodesic by girth. The two products cancel
on same-branch pairs and on the diagonal. Each row has $O(q^5)$
signs and each column $O(q^4)$. Within either matrix entries are
independent. The symmetric dilation estimate of
[Bandeira and van Handel, Corollary 3.12](https://arxiv.org/pdf/1408.6185),
as in [Shangguan, §3.1](https://arxiv.org/pdf/2612.25127#page=8),
gives both norms $O(q^{5/2})$ with high probability. This also
works for the paired-sign version. In each branch of each line
pair its $su=q^3$ endpoints arbitrarily and give the two points
of each pair opposite signs with independent random orientations.
Split both matrices by position in a pair and apply the same
bound to the four matrices separately. Each vertex then retains
exactly half its degree. Thus (3) holds with the main term
halved and unchanged error order. The
same conclusions below apply to any subgraph whose adjacency is
$c_1A+E'$ with $c_1>0$ fixed and $\|E'\|=O(q^{11/2})$.

First, for $k=\lceil A_0 q L\rceil$ and a large enough constant
$A_0$, the number of independent $k$-sets is at most
$(C' q^7/k)^k$. Use the maximum-degree scan of
[Shangguan, §6](https://arxiv.org/pdf/2612.25127#page=18).
Fix tie breaks, delete a maximum-degree vertex, and if it is
in the independent set record it and delete its neighbors too.
Stop below $R=C q^{13/2}$. Each recording shrinks the current
set by a factor at most $1-c/q$, so at most $BqL$ positions
are recorded. The unordered recorded set determines the scan.
For $f$ recordings the bound is
$$
    \frac{n^f R^{k-f}}{f!(k-f)!}
    \le \binom{k}{f}\frac{O(1)^k(q^7)^k}{k!}
           q^{3f-(k-f)/2}.
$$
Take $A_0>7B$ and sum. Here the half power of slack pays for
the entire fingerprint. The delicate sparse-remainder cover in
the hexagon is unnecessary.

Second, the very same density bound forces at least
$c_j |S|^j q^{-\binom j2}$ ordered $j$-cliques whenever
$|S|\ge C_j q^{13/2+j-2}$, for $2\le j\le5$. Induct from (3).
For the next step keep vertices whose degrees within $S$ are
at least $c|S|/(2q)$, choosing $C_j$ to ensure the preceding
size threshold. These vertices contribute at least half the
degree sum. Sum the preceding bound on their neighborhoods
and apply convexity of the $(j-1)$-st power over at most $|S|$
terms. In particular every set of order at least $C_5 q^{19/2}$
has many five-cliques.

This also gives a necessary condition for arbitrary coordinated
signs to work. For every $S$ with $|S|\ge C_* q^{19/2}$,
write $U_S$ for the restriction to rows in $S$. If the signed
graph on $S$ is $K_5$-free, then
$$
                \|U_S\|^2 \ge c_* |S|/q^4 .
$$
Indeed the nonnegative quadratic form $VV^\top$ may be dropped
in the lower bound. Within $S$ this leaves a density floor of
$c/q$ down to size $C(q^{13/2}+q\|U_S\|^2)$. The induction for
five applies if $|S|$ is at least a sufficiently large constant
times $q^3$ times this last size. In particular a coordinated
signing of the full host must have $\|U\|=\Omega(q^3)$.

### Codegrees and independent midpoint cuts

All upper estimates here use the uncut graph. For an edge
$xy$ write $W=N(x)\cap N(y)$. Its order is $O(q^8)$. Indeed
$A^2$ is in the span of the five distance matrices by the
recurrences, and the average over edges is
$\operatorname{tr}(A^3)/(nd)\le d^2/n+O(q^6)$ by (2).
Hence $e_D(W)=O(q^{15})$ by mixing. In $W$ the sum of squared
degrees is $O(p^2|W|^3+q^{12}|W|)=O(q^{22})$ by (2). Summing
the upper bound $2e_D(Z)\le p|Z|^2+O(q^6|Z|)$ over neighborhoods
$Z$ within $W$ gives $O(q^{21})$ triangles in $W$. Thus the
maximum counts of five-cliques through prescribed $j$ vertices
for $j=2,3,4,5$ respectively are
$$
         O(q^{21}),\quad O(q^{15}),\quad O(q^8),\quad 1.       \tag{4}
$$
For $j=3$ count edges of $W$, and for $j=4$ count its vertices.
The global count is $O(nd q^{21})=O(q^{40})$.

If any two edges of a five-clique share a midpoint line, three
of its vertices have all their mutual geodesics centered on that
line. In fact every pair among the endpoints is at distance
six, forcing the path via the center to be a geodesic. Each
center has $O(q^4)$ possible endpoints. Hence at most
$O(q^{11}q^{12}q^{15})=O(q^{38})$ five-cliques have a repeated
midpoint, by (4). Call the others good.

Fix $\delta=q^{-\gamma}$ with $0<\gamma<1/5$. In every
$|S|\ge\delta n$ the number $X_S$ of good copies is
$\Omega(\delta^5 q^{40})$ by the preceding clique lower bound
in the uncut graph. Under any independent midpoint cuts as in
the claim each survives with probability bounded below by a
positive constant. The number $b_\ell$ of these copies using
one line is at most $O(q^8 q^{21})$ by counting centered edges,
and $\sum b_\ell=10X_S$. Bounded differences gives failure
probability at most
$$
   \exp(-\Omega(X_S^2/\sum b_\ell^2))
       \le \exp(-\Omega(\delta^5 q^{11})).
$$
This beats $2^n$. Simultaneously every such $S$ retains
$\Omega(\delta^5 q^{40})$ copies and $V$ retains
$\Omega(q^{40})$ by the same estimate for $V$. These two
conclusions also hold deterministically for the small norm
perturbations above by their own clique lower bound.

On this event make a 5-uniform hypergraph of retained good copies.
Its average degree is $\Theta(q^{30})$. With $\xi=q^{-7}$, the
ratios of (4) to $q^{30}\xi^{j-1}$ are all $O(q^{-1})$.
[Saxton and Thomason, Corollary 3.6](https://arxiv.org/pdf/1204.6595#page=14)
applies with parameter $\xi$ and edge fraction
$\epsilon=c_0\delta^5$ for a sufficiently small constant $c_0>0$.
Every independent set lies in one of
$\exp(O(q^3\log^2 q))$ containers, each of size below $\delta n$.
Every induced $K_5$-free vertex set is independent in this
hypergraph. A Chernoff or hypergeometric tail bounds the chance
that any fixed container meets the sample in at least $2\delta m$
points by $\exp(-\Omega(\delta m))$. This beats the container
count and proves the claim.

### A small example independent of the counting proof

Call five pairwise distance-six points transverse if, at each one,
the paths to the other four start on four different lines.
All ten midpoint lines are then distinct. Indeed if two pairs
use the same center, any two of their distinct endpoints have
distance at most six through it. Equality forces this path to
be the unique geodesic, which repeats a first line.

Here are ten paths in the order $(2,4)$ octagon, in point-graph
steps. The points are numbered as in the
[ATLAS 1755-point action](https://brauer.maths.qmul.ac.uk/Atlas/v3/permrep/TF42d2G1-p1755B0).

| Start | First internal point | Second internal point | End |
|---:|---:|---:|---:|
|1|1112|151|4|
|1|281|200|12|
|1|698|59|133|
|1|73|633|581|
|4|1399|311|12|
|4|692|505|133|
|4|192|309|581|
|12|947|1094|133|
|12|995|19|581|
|133|492|273|581|

For reproducibility, take the two MeatAxe permutation columns
after the header, indexed starting at one. Form the orbit of the
unordered pair $\{1,73\}$ under both generators, as in
[Sage's GeneralisedOctagonGraph](https://github.com/sagemath/sage/blob/develop/src/sage/graphs/generators/distance_regular.pyx#L1509-L1513).
Use this orbit as the point-graph edges. For an edge $ab$ its
line is $\{a,b\}\cup(N(a)\cap N(b))$. From each start follow
three steps, each time avoiding the previous point and the
previous line. The resulting 640 distinct ends are precisely
the distance-three shell by girth. The table was obtained in a
short diagnostic, checking the four initial lines also when
paths are read backwards. This is an existence check independent
of any SAT solver.

## A transfer criterion for a different host

The preceding density argument explains why a uniform improvement
on the cutoff is dangerous. In any $K_5$-free graph with
$M=n/q^3$, a lower density $c/q$ on **all** sets of size
$o(M)$ and above would force a five-clique by that same
three-step induction. A prospective host has to accommodate
sparse sets at the natural scale. Here is a version of
[Shangguan's fingerprint argument](https://arxiv.org/pdf/2612.25127#page=18)
that allows distributions on sets instead of explicit lists.

Assume $n=q^{O(1)}$, $M\gg qL$, and fixed $0<\eta<c$. Run the
maximum-degree scan, stopping when $r=|R|<M q^{-a}$ for some
fixed $a>0$ or when $\Delta(G[R])\le\eta r/q$. Require the
following for remainders that occur.

* $r\le C M$. For each $r\ge M q^{-a}$ put
  $b=\max(0,\log(M/r))$, $D=C(1+b)$. There is a distribution
  on sets $W$, depending only on $r$ and the graph, such that for
  each such $R$, with probability at least $e^{-DqL}$,
  $|W|\le M e^D$ and $|W\cap R|\ge r e^{-D}$.
* On these successful outcomes require that for $H=W\cap R$,
  at most $M e^{C'D}$ vertices have fewer than $c|H|/q$
  neighbors in $H$. For example this follows, with adjusted
  constants, from the bound $O(M^2/|H|)$ on those exceptions.

Then $i_k(G)\le (C'' M/k)^k$ at $k=\lceil A_0qL\rceil$ for
large enough constant $A_0$. Indeed at most $BqL$ vertices are
recorded. Given $W$, draw $KqL$ points independently from it
with replacement, rounding up and treating an empty $W$ as a
failure. For any fixed fingerprint $F$ yielding $R$, the chance
of the successful event and all draws lying in $H$ is at least
$e^{-O(DqL)}$. Conditional on this event and $W$, the draws are
uniform in $H$. All vertices missing the draws in their
neighborhood form a set $Z$ containing $F$, since recorded
vertices have no edges to $R$. With conditional probability
at least $1/2$, $|Z|\le M e^{C'D}$ by a union bound for
sufficiently large $K$. Crucially the unconditioned experiment
does not depend on $F$. Counting $f$-subsets of $Z$ on the
small-size event shows the number of possible fingerprints is
at most
$$
                e^{O((1+b)qL)} M^f/f! .
$$
This bound holds also below $M q^{-a}$ via $n^f/f!$ since then
$b\ge aL$. The remaining choices cost at most
$(CM e^{-b})^{k-f}/(k-f)!$. Choose $A_0$ large enough that
$(k-f)b$ pays the term proportional to $b$ in the exponent.
Summing over $f,r$ proves the assertion.

The open step is to build a $K_5$-free host meeting this
remainder criterion, or another independent-set bound at the
same scale. A construction using this octagon would have to
change the midpoint mechanism or the selection law substantially.
None of the results here improves the general fixed-five
Ramsey lower bound.

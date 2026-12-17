# Independent sets from several low-rank matrices

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Single projective test](growing-flag-obstruction.md) · [Threshold at prescribed order](../targets/lower-extend.md) · [Independent layers](../targets/growing-flags.md)

**Mathematical draft outside Lean.** For a fixed number of finite-field
matrices, an edge may be certified by any one matrix, and each column
can choose its own set of accepted entries. No distribution of the
factors, label multiplicity bound or clique bound is assumed.

## Statement

Fix $m\ge1$. Let $n,q\to\infty$, $\sigma=\log q$, and take $m$ fields
with sizes $q\le q_j\le q^2$ and rank budgets $n\le n_j\le2n$.
Consider a graph on $1,\ldots,N$. For each $j$ let $B_j$ be an
$N$ by $N$ matrix of rank at most $n_j$ over its field. In each
column $v$ specify a set $S_{jv}$ of at most $a$ field elements
for an integer $a$,
$1\le a\le q/(100m)$, with $B_j(v,v)\notin S_{jv}$. Require only
$$
 u<v,\quad uv\in E(G)\quad\Longrightarrow\quad
 B_j(u,v)\in S_{jv}\ \text{for some }j.                         \tag{1}
$$
Put
$$
 D_j=n_j\log q_j,\quad D=\sum_j D_j,\quad H=(D-\log N)_+,\qquad
 Y=\min\left\{\frac{n}{a+H/\sigma},\frac qa\right\}.
$$
Allow arbitrary characteristics, even with $a>1$. If $H\le .4n\sigma$,
then
$$
 \boxed{\displaystyle
 \alpha(G)\gg_m
 \max\left\{\frac qa D(1+\log(1+Y)),\
              N e^{-D}\prod_{j=1}^m\frac{q_j}{a}\right\}.}        \tag{2}
$$

For one matrix with $n$ polynomially related to $q$ and
$N\ge q^n e^{-O(n)}$, this gives $\Omega((q/a)n\log q\log\log q)$
for $a\le n/\log q$ and $a\le q/\log q$, with the implicit constant
allowed to depend on the polynomial comparison. For example the test
may use several prescribed dot products, changing from column to
column. Applying a polynomial to replace the accepted set by one
zero test would generally change the rank budget from $n$ to as much
as $\binom{n+a}a$. Here the order threshold still uses $n$.

For another example take a squarefree modulus $P$ with a fixed number
of prime factors in $[q,2q]$. Suppose an $N$ by $N$ matrix modulo $P$
factors through $n$ coordinates, its diagonal consists of units and
every edge above the diagonal has a nonunit entry. Reducing at each
prime gives (1) with $a=1$. At $N\ge P^n e^{-O(n)}$ this forces
$\alpha(G)\gg_m qn\log q(1+\log\min(n,\log q))$.
The order in (2) is compared to the **product** of the row spaces.
For two independent rank-$n$ tests over one field at $N=q^n$ the
hypothesis fails, consistently with the independent-layer examples.

## Proof flow

Use simultaneous repeated row and column labels to control the
concentration of each marginal. An exact second moment works for
arbitrary column tests, including after adaptive restrictions. This
gives the first term without the logarithmic multiplier. To gain the
multiplier, restrict each row space along its own nested sequence
and group by all restricted column tests simultaneously. Fix
all but one layer on the entire current subspace to extract
independent groups by a single rank bound. A reverse selection pays only one
test per layer against every earlier pool. A separate random line
in each space gives the second term at every order.

## Factoring and counting exceptions

Write $B_j(u,v)=x_{ju}\cdot y_{jv}$ in $n_j$ coordinates. Positions
with identical joint row vectors form an independent set by the
diagonal condition. Positions with identical joint column vectors
and identical tuples of diagonal values also form an independent
set, even when their accepted sets differ. We may assume
$\alpha(G)<qD(1+\log(1+n))$, since otherwise the first term of
(2) is proved. Thus for each $j$ the multiplicity of a single
row vector or a single column vector in this layer is at most
$$
 M_j=qD(1+\log(1+n))\,e^{D-D_j}\prod_l q_l
     =\exp(D-D_j+o(n\sigma)).
$$

Fix a layer and temporarily write $Q=q_j$, $b=n_j$, $M=M_j$.
For any pool of $W$ positions consider the number $C_s(y)$ of its
row vectors with dot product $s$ against $y$. Then
$$
 \sum_{y\in\mathbb F_Q^b}\sum_s (C_s(y)-W/Q)^2
 \le Q^b MW.                                                 \tag{3}
$$
Indeed two distinct row vectors have equal dot products with
probability $1/Q$ for uniform $y$, and the number of ordered equal
pairs is at most $MW$. If any set of size at most $a$ receives more
than $2aW/Q$ hits, the inner sum exceeds $aW^2/Q^2$ by Cauchy.
Hence at most $Q^{b+2}M^2/(aW)$ column positions in the full list
can hit this many rows of the pool.

For the opposite direction ignore zero column vectors, which never
accept a value by the diagonal condition. Over uniform $x$ sum the
indicators of acceptance by the remaining pool columns, centered at
$|S_{jv}|/Q$. Nonproportional column vectors give independent tests.
At most $QM$ columns are proportional to any particular nonzero one,
and the covariance is at most $a/Q$. The variance of the sum is
at most $aMW$. Chebyshev and row multiplicity therefore bound the
number of row positions hitting more than $2aW/Q$ columns by the
same $Q^{b+2}M^2/(aW)$.

While all relevant pools have at least
$W_0=\exp(D-.46n\sigma)$ positions, either exceptional count is
at most
$$
 \exp(2D-D_j+o(n\sigma))/W_0
 \le W_0\exp(-.08n\sigma+o(n\sigma)).
$$
This allows a union over all layers and up to $n$ pools. For the
basic greedy argument use just one pool. Pick a position good in
both directions in all layers, removing it and every hit in either
direction. The fraction lost is at most $5ma/q$. Since
$\log(N/W_0)\ge .06n\sigma$, this gives $\gg_m (q/a)D$ choices.

## Nested restrictions

It now suffices to treat large $Y$. Put $R=\lfloor Y^{1/4}\rfloor$
and assume $Y$ exceeds a sufficiently large constant depending on
$m$. Then $R\le n^{1/4}$ and $maR^2/q$ is as small as desired.
Independently in each layer take a uniform nested sequence of linear
subspaces $V_{j0}\subset\cdots\subset V_{jR}$ of dimensions
$$
 v_{jr}=n_j-(R-r)h_j,\qquad h_j=\lfloor n_j/(200mR)\rfloor.
$$
Use $R$ disjoint consecutive intervals of length $\lfloor N/R\rfloor$
in time order. In interval $r$ keep positions with
$x_{ju}\in V_{jr}$ for every $j$. We verify there is a choice
keeping at least
$$
 \frac{N}{10R}\exp\left(-\sum_j(n_j-v_{jr})\log q_j\right)       \tag{4}
$$
in every interval.

For one layer, condition on all preceding layers. Suppose the
current count is $W\ge\exp(D-.43n\sigma)$. A nonzero vector
is retained with probability
$p_j=(q_j^{v_{jr}}-1)/(q_j^{n_j}-1)$, and zero is always retained.
Distinct one-dimensional directions have nonpositive covariance
by uniform subspace counting. At most $q_j M_j$ positions have
any one direction. Thus the variance is at most $q_j M_j$ times
the mean, which is at least $p_j W$. Here $p_j W$ exceeds $q_j M_j$
by an exponential factor in $n\sigma$ since $D_j\ge n\sigma$ and
$p_j\ge\frac12 e^{-D_j/(200m)}$. Chebyshev permits a relative
loss $1/(10m)$ simultaneously over the $R$ intervals, by the union
bound. Iterating over layers gives (4), using
$p_j=(1+o(1))q_j^{v_{jr}-n_j}$ and
$\sum_j(n_j-v_{jr})\log q_j\le D/(200m)\le .02n\sigma$.
The same lower bounds at all intermediate stages justify the
assumed count.

Use the same sets $S_{jv}$ within each class. In the first
layer group by the restriction of the column form to $V_{1,r-1}$.
In **every other layer** group by the finer restriction to
$V_{jr}$. This costs some classes but eliminates all cross-field
compatibility issues. Indeed for $u,v$ in one class and $j>1$,
$x_{ju}\in V_{jr}$ gives $B_j(u,v)=B_j(u,u)\notin S_{jv}$.
Every internal edge must therefore be witnessed by the first
layer alone. The number of classes is at most
$$
 \exp\left(\sum_j(v_{jr}+2a)\log q_j-h_1\log q_1\right)
$$
since there are at most $(q_j+1)^a$ choices of each set.

In each class use only the polynomials
$\prod_{s\in S_{1v}}(X\cdot y_{1v}-s)$ in $n_1$ variables.
Their evaluation matrix on a clique is triangular with nonzero
diagonal. By monomial expansion its rank is at most
$B=\binom{n_1+a}{a}$ over the first field. The binomial Ramsey
bound thus lets us repeatedly extract independent groups of
size $r$ while at least $K=(B+R+2)^R$ positions remain.
Put $z=n/a\ge Y$. Since $B\ge n_1+1$,
$\log K=O(Ra\log(e(1+2z)))$. In particular
$$
 \frac{R\log K}{n\sigma}\ll
 \frac{\sqrt Y\log(e(1+2z))}{z\sigma}
 \ll \frac{\log(e(1+2Y))}{\sqrt Y\,\sigma}.
$$
This is why no separate dimension logarithm is needed in $Y$.

The unused positions are negligible compared to (4). Indeed
$h_1\log q_1\ge n\sigma/(400mR)$ and
$$
 H+2a\sum_j\log q_j+\log(10R)+\log K
 \le n\sigma/(800mR)
$$
for sufficiently large $Y$ depending on $m$, since
$a+H/\sigma\le n/Y$ and $R\le n^{1/4}$. Every interval
consequently has at least $\exp(D-.43n\sigma)$ disjoint groups.

## Reverse choice

Work backwards through intervals. In interval $r$ choose
$b_r=\lfloor\eta_m(q/a)n\sigma/r^2\rfloor$ groups successively
for a sufficiently small fixed $\eta_m>0$. Until any active pool
has fewer than $W_0$ groups, the exception estimates guarantee a
group whose columns hit at most $2a/q$ of the positions of each
active pool per layer, and whose rows hit at most this fraction
of the current pool's columns per layer. Here the tests hold for
every individual position of the chosen group, since the candidate
groups are disjoint.

Delete the chosen group and all groups in its own pool with any
cross hit in either direction. This costs at most $5mar^2/q$ of
the groups. In an earlier pool $s<r$ delete groups with a forward
hit to the chosen group. Each earlier row lies in $V_{j,r-1}$ and
the chosen columns agree there in every layer. Only one test per
layer is needed, costing at most $2mas/q$ of that pool. Thus before
and during its turn the log size of pool $s$ drops by at most
$$
 (4mas/q)\sum_{r>s} b_r+(10mas^2/q)b_s\le14m\eta_m n\sigma.
$$
This precludes a first drop below $W_0$ for small enough $\eta_m$.
The selected groups form an independent set by (1), of size
$\sum r b_r\gg_m(q/a)D\log(1+R)$. This proves the first term.

## Lines at larger orders

Independently in each layer choose a uniform affine line and color
each point on it red with probability $1/(a+1)$ independently.
Retain a position if its row lies on the line and is red, and
every point on the line accepted by its column is blue, in every
layer. Conditional on the line containing the row, each column
form is constant or bijective there. In the constant case it
accepts nothing by the diagonal condition. Otherwise at most $a$
other points must be blue. Retention per layer has probability
at least $q_j^{1-n_j}(a+1)^{-1}(1-1/(a+1))^a$. Every retained
pair avoids all tests in (1). Taking expectation gives the second
term in (2), without the lower bound on order.

# Sharp excess in the common-domain incident scan

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft · [Incident compression, §1](incident-law-compression.md#1-covariance-and-the-last-scan)
· [Alternating families](incident-rank-frontier.md#which-exceptional-lists-to-remove).

Put $\sigma=\log q$, $d\to\infty$, $d=o(\sigma)$, $J=d\sigma$.
A word of incident point-hyperplane flags is consistent if
$i<j$ and $a_i\in b_j$ imply $a_j\in b_i$. For some fixed set $S$
of at most $q^{d+1}$ flags, the number of consistent length-$n$
words in $S$ is at least
$$
 \exp\{Jn+\Omega(qd\sigma^2)\}\qquad(n_0\le n=O(q\sigma^2)),\tag{1}
$$
where $n_0\sim qd\sigma/12$. The same domain works for every such
$n$. It is a union of $O(d)$ products of point and hyperplane sets
intersected with incidence, each product having at most $4q^{d+2}$
pairs before intersection.

Throughout this range the count in (1) holds even requiring distinct point
and hyperplane labels and simultaneous occupancy at most
$n e^{-Ad}$ in **every** alternating family, for any fixed $A>0$.
Here a family consists of all flags with $a\in W$ and
$b|_W$ a nonzero multiple of $B(a,\cdot)$ for a vector subspace
$W$ and a nonzero alternating form $B$ on it. As usual $b$ also
denotes a functional defining the hyperplane. There are at most
$q^{O(d^2)}$ such families, each of size at most $2q^d$ by counting
points and lifts.

Consequently the $O(qd\sigma^2)$ additive term of the common-domain
scan at $\Delta=\sigma$ is sharp for arbitrary domains, including
when $d\ll\sqrt\sigma$ and $n\asymp q\sigma^2$.
The extra $O(d)n$ allowance is $o(qd\sigma^2)$ for
$n=o(q\sigma^2)$. Stronger occupancy tests or further structure of
the random domain and its description could still improve the result.

## Ordered products

Take a chain of vector subspaces
$V_0\subset V_1\subset\dots\subset V_b\subseteq\mathbb F_q^{d+1}$
with $\dim V_i=3+3i$, $b=\lfloor(d-2)/3\rfloor$. For each
$i\ge1$ take the incident product
$$
 S_i=\{(a,y):a\in V_i\setminus V_{i-1},\quad
 V_{i-1}\subseteq y,\quad V_i\not\subseteq y,\quad a\in y\}.
$$
Write $u=\dim V_{i-1}$. Projecting modulo $V_{i-1}$ gives flags in
$\mathrm{PG}(2,q)$, each with $q^u$ point lifts and
$q^{d-2-u}$ hyperplane lifts. In particular
$$
 |S_i|=(q^2+q+1)(q+1)q^{d-2}\ge q^{d+1}.
$$
The point and form sets before intersecting with incidence have
product $(q^2+q+1)^2q^{d-2}\le4q^{d+2}$.
A uniform sample in this block gives a uniform projected point,
a uniform line through it and independent uniform lifts. Order
blocks from $b$ down to $1$. Every earlier hyperplane contains
every later point from a different block. Within one block incidence
is exactly projected incidence.

## Finding enough choices in one projective plane

Set $m=\lfloor q\sigma/4\rfloor$, $n_0=bm$. Draw $2m$ independent
uniform projected points in each block. For a position $j$ let $M_j$
count lines through this point avoiding all preceding points of
the same block. Conditional on that point the mean is
$$
 \mu_j=(q+1)\left(1-\frac{q+1}{q^2+q+1}\right)^{j-1}
 \ge (1-o(1))\sqrt q .
$$
Two such lines have nonpositively correlated avoidance indicators
since $1/(q^2+q+1)\le((q+1)/(q^2+q+1))^2$. Thus the variance
is at most $\mu_j$. The probability of $M_j<\sqrt q/3$ is
$O(q^{-1/2})$. By Markov and a union bound over the $b$ blocks,
with probability $1-o(1)$ each block has at least $m$ good slots.

For each good slot choose a line uniformly among its available
choices independently given the points, then choose uniform lifts.
The good slots have no forward hits within blocks. Both labels are
distinct within each block by the diagonal incidences, and across
blocks by disjointness of the two kinds of supports.

## Simultaneous caps without conditioning loss

For a fixed alternating family and a prescribed set of $\ell$ slots,
bound the probability of goodness and simultaneous membership in that
family under this procedure, starting with unconditioned iid points.
At each designated slot, given the projected points on goodness, choosing
an available line costs a density factor at most $4\sqrt q$ compared
with a uniform incident line. Bound just these $\ell$ factors,
integrate out all other lines, then drop the indicator of goodness.
Each unconditioned slot has membership probability at most
$2q^d/|S_i|\le2/q$, independently of the others. The resulting
probability is at most $(8/\sqrt q)^\ell$.

Take $\ell=\lfloor n_0 e^{-Ad}/2\rfloor+1$. The union bound over
families and choices of slots is at most
$$
 q^{O(d^2)}(16e n_0/(\ell\sqrt q))^\ell
 =\exp(-\Omega(\ell\sigma))=o(1).
$$
Indeed $Ad=o(\sigma)$ and $\ell=\exp((1-o(1))\sigma)$.
Thus with probability $1-o(1)$ every block has $m$ good slots and
no family has $\ell$ good members. Retain $m$ good slots per block.

For clarity, translate this last experiment to a count directly.
For each fixed mask of $m$ slots per block and any fixed word on
them, the probability that those slots are good and give that word
is at most
$$
 (4\sqrt q)^{n_0}\prod_{i=1}^b|S_i|^{-m}.
$$
This follows by conditioning on projected points, charging line
density only on retained slots, and dropping goodness after that
charge. Summing over at most $4^{n_0}$ masks, the number of
distinct capped words is at least
$$
 (1-o(1))\left(\frac{q^{d+1}}{16\sqrt q}\right)^{n_0}.
$$

## Restricting to one domain and adding length

In each block keep a uniformly chosen subset of
$\lfloor |\pi_a S_i|/(8b)\rfloor$ points and all their partners,
where $\pi_a$ denotes point projection. Every point in a block
has the same number of partners. Since $|S_i|\le4q^{d+1}$,
the total size of the retained blocks is at most $q^{d+1}/2$.
Each block has at least $q^4$ points, and $m=o(q^4/b)$, so each
of our words survives with probability at least $(16b)^{-n_0}$
by sampling without replacement. Some choice retains at least
$$
 (1-o(1))\left(\frac{q^{d+1/2}}{256b}\right)^{n_0}
 =\exp\{Jn_0+(1/2-o(1))n_0\sigma\}
$$
capped words.

## A long suffix outside the alternating families

In the plane of $V_0$, take $\lfloor q/2\rfloor$ lines with no
three concurrent. For instance use distinct slopes $c$ and affine
equations $y=cx+c^2$. Their points at infinity are distinct and
any affine point gives a quadratic equation in $c$. On each line
keep $\lfloor q/2\rfloor$ points after deleting all intersections
with the other chosen lines. Let $S_0$ be the incident product of
these points with all ambient hyperplanes tracing one of the chosen
lines on $V_0$. Each point is incident only to the lifts of its own
line, so all words on $S_0$ are consistent in any order.
All previous hyperplanes contain $V_0$, and both label supports
are disjoint from the previous ones.

This product has at most $q^{d+1}$ pairs before intersecting with
incidence and $\lfloor q/2\rfloor^2 q^{d-2}\ge q^d/9$ flags after.
Adjoin it to the retained blocks, staying within $q^{d+1}$ flags.
For a uniform flag in $S_0$, membership in any particular alternating
family has probability $O(1/q)$.

* If $V_0\not\subseteq W$, at most $q+1$ points lie in $W\cap V_0$.
* If $V_0\subsetneq W$, a prescribed projective restriction on $W$
  extending the trace fixes at least one additional field coordinate
  of the uniform lift.
* If $W=V_0$, a nonzero alternating form in dimension three has rank
  two, so all its traces pass through its radical point. At most two
  selected lines do so.

In $n-n_0$ iid draws from $S_0$, the same union estimate at
$\ell'=\lfloor n e^{-Ad}/2\rfloor+1$ gives probability
$\exp(-\Omega(\ell'\sigma))$ or less for any cap violation.
The point and form marginals are uniform on supports of size at
least $q^2/9$. Avoiding previous labels sequentially thus succeeds
with probability at least $\exp(-O(n^2/q^2))$. As $n=O(q\sigma^2)$,
the cap violation probability is negligible by comparison.
There are therefore at least $\exp(J(n-n_0)-O(n))$ allowable
suffixes. Their cost $O(n)=o(n_0\sigma)$ leaves the positive
excess in (1) intact, and the prefix and suffix caps add to at most
$n e^{-Ad}$.

The example uses a large fully consistent family $S_0$ which is
itself rare in a whole iid list of the proposed order. In particular,
the argument leaves open a simultaneous cap that also covers
families on planes built from points exclusive to chosen lines.

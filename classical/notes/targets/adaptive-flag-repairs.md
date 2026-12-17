# Arbitrary additions to an ordered nonincident list

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

[Lower target](growing-flags.md) · [Predetermined additions](../lemmas/independent-overlay.md) · [Sparse edits](../lemmas/growing-flag-obstruction.md#sparse-edits-at-the-proposed-scale)

**Mathematical draft outside Lean.** Let $k,r=t/k\to\infty$,
$b=r/\log r$, $q\asymp b$ a prime power, $d/k\to1$, and
$N=t b^{k-2}\exp(O(k))$. Sample $N$ independent uniform nonincident
point and hyperplane pairs $(a_i,H_i)$ in projective dimension $d$
over $\mathbb F_q$. Independently mark each $i<j$ with probability
$p=q^{-o(1)}$, possibly $p=1$. Let $G_0$ contain precisely the marked
pairs with $a_i\in H_j$.

With probability tending to one, **every supergraph** $G$ of $G_0$
on these positions contains $K_k$ or an independent $t$-set.
The extra edges can depend on all primary labels and all marks.
Consequently, adding edges even after examining the entire sampled
list cannot by itself recover the missing $\log\log r$ in the lower
base. The result does not cover coordinated deletions of $G_0$.

## Proof flow

Test a run of disjoint intervals for additions violating forward
incidence. One sparse interval permits the nested-subspace argument.
If all are dense, build a short sequence of four-vertex cliques that
cost only three dimensions apiece. Arbitrary additions could avoid
the pair or triple patterns used for independent overlays. The extra
middle vertex here gives many disjoint witnesses for **each** eligible
added edge. Use uniform mixing to preserve additions in every later
interval while choosing a witness. Finish with one vertex per
dimension in a reserved tail.

Write $Q=1+q+\cdots+q^d$. We have $Q=N^{1+o(1)}$,
$d,q=N^{o(1)}$, $p^{O(d)}=N^{-o(1)}$. With high probability both
label multiplicities are at most $M=N^{o(1)}$ by binomial tails
as in the sparse edits argument. All estimates below are uniform
in the parameters of the indicated tests.

## A mixing test for future additions

Take rows consisting either of single positions $x$ or of ordered
disjoint pairs $(x,y)$, with all rows of the same kind and all row
positions distinct. Columns $z$ are positions later than the rows.
Test $a_x\in H_z$ and require the mark $xz$, as well as $yz$ for
a pair row. This test intentionally omits $a_y\in H_z$.

With high probability every rectangle of at least $N^{.60}$ rows
and $N^{.75}$ columns has test density at least
$$
 \lambda=p^2/(4q).
$$
Indeed the incidence matrix times its transpose is
$q^{d-1}I+Q_{d-2}\mathbf1\mathbf1^\top$, where $Q_j=1+\cdots+q^j$.
For $A$ rows and $B$ columns the incidence count differs from
$(Q_{d-1}/Q)AB$ by at most $q^{(d-1)/2}M\sqrt{AB}=o(AB/q)$.
For each fixed choice of rows and columns conditional on labels
the required mark events use disjoint coins across cells. A
Chernoff bound has failure probability $\exp(-\Omega(ABp^2/q))$,
which beats the $\exp(O(N\log N))$ choices, including all pairings.

For any future edge set $J$ of size $E\ge N^{1.94}$ orient each
edge left to right. Apart from at most $N^{.65}$ rows, a row passes
the test on both endpoints of at least
$$
 \gamma E,\qquad \gamma=\lambda^2/8
$$
edges. To see this, give each left position weight equal to its
outdegree $w_z$. For any $N^{.60}$ or more rows the average weight
hit is at least $\lambda(E-N^{1.75})$, by summing the rectangle
bound on the sets $\{z:w_z\ge j\}$ over $1\le j\le N$, dropping
sets smaller than $N^{.75}$. Thus fewer than $N^{.60}$ rows hit
weight below $\lambda E/2$. Positions of weight below $N^{.75}$
cost at most $N^{1.75}$. For every heavier position $z$, fewer
than $N^{.60}$ rows hit fewer than $\lambda w_z$ of its right
neighbors. Summing their lost weight over $z$ gives at most
$N^{.60}E$. Hence outside another $8N^{.60}/\lambda$ rows the lost
weight is at most $\lambda E/8$. These estimates imply the claim.
No independence of $J$ from the labels or marks is used.

## Uniform four-vertex witnesses

Fix a prefix of at most $4\lfloor d/200\rfloor$ selected earlier
positions with point span $W$ of vector dimension $h\le3d/200$.
Consider later $i<l$ with $l-i\ge N^{.90}$, such that $H_l$
contains $W$, $a_i\notin H_l$, and $a_i,a_l$ are linearly
independent modulo $W$. Choose representatives $u,v$ for $a_i,a_l$
scaled to value one under a defining form for $H_l$. In the quotient
by $W$, put $z=\bar v-\bar u$, a nonzero vector in the kernel of
that form.

With high probability **simultaneously** for all such indices
there are at least $\lfloor N^{.70}\rfloor$ disjoint ordered middle
pairs $i<x<y<l$ with the following properties.

* The five edges within $(i,x,y,l)$ other than $il$ are in $G_0$.
  Every prefix position is joined to $x,y$ in $G_0$.
* The new points add exactly three dimensions to $W$. For any
  future hyperplane containing $W,u,v$, incidence of $a_x$ implies
  incidence of $a_y$.

Here are details of the simultaneous count. Condition on prefix
and endpoint labels. Use consecutive blocks of
$\lfloor N^{.89}\rfloor$ positions each inside $(i,l)$ for $x$
then $y$. For $x$ require $a_x\in H_l$ with projection outside
$\langle\bar u,\bar v\rangle$, and $H_x$ containing $W,u$.
Require marks from the prefix and $i$ to $x$ and from $x$ to $l$.
The point event has probability at least $1/(2q)$. The form
condition given the point costs $q^{-h-1}$ by normalizing the
form to one on that point. Mark probability is $p^{O(d)}$.
Thus independent trials give at least $N^{.86}$ successes except
with probability $\exp(-N^{.86})$ eventually.

On the multiplicity event a quotient point accounts for at most
$q^h M\le N^{.016}$ positions. For each distinct projected point
choose a representative $w$ and prescribe the projected point
$[w+z]$ for its partner $y$. The targets can be made distinct
at a further loss of at most a factor $q$ since any preimage of
a target lies on its line with $[z]$. Retain $\lfloor N^{.84}\rfloor$
distinct targets with their corresponding $x$ positions. This
selection uses only the first block and the fixed labels. If there
are too few targets despite the stated success count, the global
multiplicity bound has failed.

Expose the second block successively. Accept $y$ if its point
projects to a remaining target, its hyperplane contains $W,u,a_x$
for the associated $x$, and the marks from the prefix, $i,x$
to $y$ and from $y$ to $l$ all succeed. Remove the target upon
acceptance. Every lift of $w+z$ lies in $H_l$ and outside
$\langle W,u,a_x\rangle$ since $w$ is outside the endpoint span.
Consequently, until $\lfloor N^{.70}\rfloor$ acceptances the
conditional success probability is at least
$$
 \frac{N^{.84}}{2}\,\frac{q^h}{Q}\,q^{-h-2}p^{O(d)}
 =N^{-.16+o(1)} .
$$
The factor $q^h$ counts lifts of a projective point. The hyperplane
condition and fresh marks give the last factors. Binomial domination
gives failure probability at most $\exp(-N^{.71})$ eventually.
There are only $N^{O(d)}$ tests of prefixes and endpoints. The
union bound uses the two block estimates conditional only on the
exposed data and adds the probability of global multiplicity
failure once. The relation $\bar a_y\propto w+\bar v-\bar u$
proves both span and future-incidence assertions.

## Combining the tests

Use $m=\lfloor d/200\rfloor$ consecutive intervals of length
$\lfloor N/(2m)\rfloor$ at the start of the list. In each retain
as candidates the edges $il$ of $G$ with $a_i\notin H_l$.
If some interval has fewer than $N^{1.99}$ candidates, use the
[sparse interval proof](../lemmas/independent-overlay.md#a-sparse-interval-gives-an-independent-set-or-an-earlier-clique)
there with a fixed exponent gap $.005$. Its only probabilistic
input in this range is the multiplicity bound. In particular it
holds uniformly for adaptive choices of the extra edges. The
interval order $N'$ still satisfies $\log N'\sim d\log q$, so the
slowly growing $R$ in that proof exists. Under $K_k$ avoidance
this gives $\Omega(qd\log q\log(1+R))>t$ independent positions.

Otherwise process intervals in order. At each step the surviving
candidates in each unprocessed interval have both endpoints
joined in $G_0$ to the entire chosen prefix. Preserve at least
a factor $\gamma^3$ in each later interval per step. This keeps
every pool above $N^{1.94}$, since
$$
 N^{1.99}\gamma^{3m}\ge N^{1.99-6/200-o(1)} .
$$
In the current pool choose a left endpoint $i$ of outdegree at
least $N^{.92}$ which is a good singleton row for all later pools.
Low degrees cost at most $N^{1.92}$ edges and the exceptional
rows cost at most $mN^{1.65}$. Restrict later pools by its test.
Choose a right neighbor $l$ good for all these restricted pools,
discarding at most $mN^{.65}$ exceptional positions, $N^{.90}$
short distances and at most $Q_hM$ points in $\langle W,a_i\rangle$.
The latter is negligible and $a_i\notin W$ since $H_l$ contains
$W$ and misses $a_i$. Restrict by the singleton test for $l$.

Now apply the witness assertion for this prefix and $i,l$. Among
its disjoint pairs some $(x,y)$ is good for all remaining later
pools by the pair-row test, since $mN^{.65}<\lfloor N^{.70}\rfloor$.
Restrict those pools by that test. The omitted incidence of $a_y$
holds automatically because the tested hyperplanes already contain
$W,u,v$ and the test includes $a_x$. We have a clique extended
in order by $i,x,y,l$ at cost three dimensions and all three
required retention factors. This deterministic induction needs
no fresh randomness after choosing $G$.

Finally use $k-4m$ consecutive blocks of length $\lfloor N/(3k)\rfloor$
in the reserved tail. Until completion the span has dimension at
most $k-m\le(1-.002)d$ eventually. Uniformly for every block and
every possible prefix of size at most $k$ in preceding positions
with this span bound, a new vertex exists whose hyperplane contains
the span and whose marks to the prefix succeed. Indeed for a fixed
prefix of dimension $h'$ conditional on its labels the trials have
probability $(Q_{d-h'}/Q)p^{|\mathrm{prefix}|}\ge N^{-1+.002-o(1)}$.
The exponential failure bound beats $kN^{O(k)}$ tests. Each new
point is outside the preceding span by nonincidence. This finishes
the clique and proves the assertion.

## The loss across the field window

For $d=k-2$, put $Y=\min(\log k,\log\log r)$. There is an absolute
constant $C$ such that for
$$
 Cb/Y\le q\le b,\qquad
 N\ge\left\lceil t(Cb/Y)^{k-2}\right\rceil
$$
the same simultaneous conclusion holds. Thus even the whole
window of intermediate fields above the original construction's
scale admits the same obstruction to adding edges.

Restrict to the first $\lceil t(Cb/Y)^{k-2}\rceil$ positions,
denoting that size by $N$ again. All dense-interval arguments
use only $\log N\sim d\log q$, $k\sim d$ and the marking assumption.
For a sparse interval of order $N'$ let $D=d\log q$ and
$R=\lfloor\min(d^{1/4},\sqrt{\log q})\rfloor$. We have
$$
 |D-\log N'|\le O(k\log(2Y)+\log r+\log k),\qquad
 R|D-\log N'|=o(D).
$$
Here $C$ is fixed, $R\log(2Y)=o(\log r)$ and $R=o(k)$.
The sparse interval proof therefore gives at least
$c qd\log q\log(1+R)$ independent positions under $K_k$
avoidance, with $c>0$ absolute because the exponent gap is fixed.
Since $\log q\sim\log r$ and $\log(1+R)\ge Y/5$ eventually,
choosing $C$ large makes this exceed $t$.

**Surviving direction.** The proof leaves room for a construction
that deletes primary edges in response to the extra edges or changes
the joint sampling law. In particular, disjoint middle pairs alone
do not bound how cheaply an adversary can destroy many witness
families with a shared deletion set.

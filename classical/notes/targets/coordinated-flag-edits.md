# Coordinating the two directions of incidence

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

[Lower target](growing-flags.md) · [Adaptive additions](adaptive-flag-repairs.md) · [Binary compression](../lemmas/binary-flag-compression.md)

**Mathematical draft outside Lean.** Write $r=t/k$, $b=r/\log r$,
$Y=\min(\log k,\log\log r)$, with $k,r\to\infty$. For a nonincident
pair $(a_i,H_i)$ in $\mathrm{PG}(d,q)$ an arc $i\to j$ is permitted
if $a_i\in H_j$. The following results concern three different
constraints on the construction.

1. Taking **every** permitted arc, the underlying graph on one iid
   list has independence number $O(qd\log q)$ at order
   $q^d\exp(-O(d))$ when $\log q=O(d)$ and $q$ is a power of two.
   This removes the iterated logarithm on the independence side
   with only one pair per position. The graph can have large cliques.
2. Restricting the arcs to an orientation without directed triangles
   restores the deterministic clique cap, but then the nested-subspace
   obstruction applies even when the orientations and the entire list
   are chosen jointly.
3. At the target order, even allowing arbitrary additions together
   with $N^{2-\delta}$ coordinated deletions of the independently
   thinned forward graph fails with high probability, for every fixed
   $\delta>0$.

The general lower bound remains open. The first result would need
a different way to destroy large cliques while retaining enough
incidences in both directions.

## Proof flow

First remove the global ordering constraint and check independence
by a two-sided entropy argument. In each round reveal the exceptional
slots of the preceding round temporarily. Their values then pass the
new tests and can return to the word. Next test the natural strategy
of making every clique transitively oriented by forbidding directed
triangles. Split the graph recursively at a vertex of large semidegree
and apply the nested construction across the resulting ordered blocks.
Finally test whether targeted deletions can destroy the adaptive
four-vertex witnesses. Count how many families share one middle edge.
For the final clique extension use pair probabilities along a random
sequence of choices to avoid deleted edges even in small terminal pools.

## 1. One label pair, both directions

Suppose $q$ tends to infinity through powers of two and $d\to\infty$.
Put $D=(d+1)\log q$, $H=d+\log q$. For sufficiently large absolute
constants $C,A$ set
$$
 s=\lceil CqD\rceil,\qquad N=\lfloor s q^{d-1}e^{-AH}\rfloor.
$$
Sample $N$ independent uniform nonincident pairs. Join two positions
if either arc is permitted. Then
$$
 \Pr(\alpha\ge s)<e^{-s}. \tag{1}
$$
For $d=k-2$ and $\log r=O(k)$ taking $q$ a sufficiently small
constant multiple of $b$ up to rounding to a power of two gives
$s\le t$ and $N=t b^{k-2}e^{-O(k)}$. Thus (1) has the right order
and independence threshold in this range. The adaptive additions
argument already implies that this graph contains $K_k$ with high
probability.

### Invariant and temporary history

Suppose (1) fails. Conditional on the event, let $F=(F_1,\ldots,F_s)$
be the word of labels of an independent set, in increasing order.
All of its points avoid **all** its forms, including the diagonal.
We allow $O(\log D)$ further conditioning steps, each of probability
at least $1/2$ in the current law, including private random choices.
At every stage
$$
 \mathcal H(F)\ge s(D+AH)-3s. \tag{2}
$$
Indeed the original probability of any specified word appearing
is at most $\binom Ns q^{-2ds}$. Conditioning multiplies this
upper bound by at most $\exp(s+O(\log D))$. Use
$\binom Ns\le(eN/s)^s$.

At scale $\Delta$ keep a message of entropy at most $qD\Delta$
specifying an exceptional set $E$ of at most $\lceil qD\rceil$
slots, a common domain of size at most $e^{D+\Delta}$ for the other
slots, and a domain of size at most $e^{D+2\Delta}$ for $E$.
Initially $\Delta=D$ and $E$ is empty. Fix an absolute small
$\eta>0$ and halve $\Delta$ while $K=\eta\Delta\ge H$.

In a temporary history include the message and the values in $E$.
Start with all forms in $U$. Repeatedly remove any remaining slot
whose point hits more than $|U|/(2q)$ forms of $U$, recording that
slot and its value, and erase the hit forms from $U$. Use the first
eligible index each time. All forms of the word remain in $U$.
There are at most $4qD$ removals. Store the removed set as a mask
and its values in index order. The final $U$ is the complement of
the union of their hits, so recording the removal order is unnecessary.
All slots remaining in $S$ share point and form domains of size at most
$$
 a=16 e^D/|U|,\qquad b'=|U|,\qquad J=\log(ab')=D+\log 16,
$$
by the projective second moment in
[the binary scan](../lemmas/binary-flag-compression.md#3-invariant-and-temporary-scan).
Writing $\theta$ for this history, we obtain
$$
 \mathbb E\big[|S|J-\mathcal H_\theta(F_S)\big]\le B=C_1 qD\Delta . \tag{3}
$$
Indeed the history costs at most
$qD\Delta+O(s)+(D+2\Delta)\mathbb E(s-|S|)$, which cancels
the baseline $D$ per revealed slot in (2). The constant $C_1$ is
absolute for any fixed $C$ since $s=o(qD H)$. The previous message
and history are temporary and will be replaced.

### Two donors test the whole word

Let $T=\lceil C_2 qD\rceil$ where $C_2$ is a sufficiently large
absolute constant and $C>10(C_2+10)$. Expose $T$ slots of $S$
uniformly without replacement. At a uniformly random step use the
history just before revealing its next value. Call the next index
$i$ and choose $j$ uniformly among the other unexposed slots.
Use $\theta$ for the updated history including both indices and
$V$ for the unexposed slots. For $l\in V$ put
$$
 \delta_l=J-\mathcal H_\theta(F_l),\qquad
 I_l=\sum_{u\in V\setminus\{l\}} I_\theta(F_l;F_u).
$$
Then
$$
 \mathbb E(\delta_i+\delta_j)\le4B/s,\qquad
 \mathbb E(I_i+I_j)\le2B/T,\qquad
 \mathbb E I_\theta(F_i;F_j)\le 3B/(Ts). \tag{4}
$$
The conditional joint deficit of unexposed slots cannot increase
in expectation, by the chain rule. It dominates the sum of marginal
deficits and the total correlation. The expected drop of total
correlation on revealing $i$ is exactly $I_i$. Telescope and use
uniformity of both indices with $|V|\ge s/2$.

Except with probability at most $.05$, both deficits are at most
$10^{-4}K$ and the pair mutual information is at most $10^{-5}/q$.
This follows from (4) by taking $C$ sufficiently large depending on
$\eta,C_2,C_1$ and using $\Delta\le D$. In such a history take $P$
the point law at $i$ and $R$ the form law at $j$. Their product
incidence probability is at most $10^{-5}/q$ by relative entropy
since the actual joint law avoids incidence. Each marginal's
entropy deficit relative to its domain bound is at most $10^{-4}K$,
so its mass on atoms exceeding $e^K$ times the reciprocal domain
bound is at most $.01$. Indeed the positive part of log likelihood
has mean at most the deficit plus one. These are the hypotheses of
the [piece lemma](../lemmas/binary-flag-compression.md#1-describing-samples-from-a-sparse-pair).

Call a slot sparse if its realized form has incidence probability
at most $10^{-6}/q$ into $P$ and its realized point has incidence
probability at most $10^{-6}/q$ into $R$. **All fixed slots**, in
particular every slot in $E$, have both probabilities zero since
the donors are conditioned on their values and both directions
are forbidden. For any unexposed slot other than $i,j$, given
its realized value the donor law must avoid the corresponding
incidence. Hence the conditional probability of failing sparsity
is at most
$$
 10^6 q\big(I_\theta(F_i;F_l)+I_\theta(F_j;F_l)\big).
$$
Counting $i,j$ as possible failures too, (4) bounds the expected
number of failures by $2+2\cdot10^6 qB/T$. Take $C_2$ so large
that this is at most $.01qD$ for large parameters.

### Replacement without accumulating lost slots

In good histories apply the
[binary domain filter](../lemmas/binary-flag-compression.md#2-filtering-a-known-domain)
to $P$ and $R$ separately, each time starting with the whole
opposite space. Round $\log|U|$ up to an integer for the form
cap and round the point cap up separately, at cost $O(\log D)$
bits. The decoder needs only these caps and the sampled descriptions.
Each filter costs $O(D^2\log\log q+qKD)$ nats and gives domains
with product size at most $\exp(D+O(K))$. A fixed sparse slot
is missed with probability at most $2(\log q)^{-8}$. The affine
space cost is $o(qDK)$ since $D/H\le 2\log q$. Choose $\eta$
small enough so that the product size is at most $e^{D+\Delta/2}$
and the two filter descriptions together cost at most
$qD\Delta/10$ eventually. These choices precede $C$.

The prior exceptions **must** pass the new filter to retain the
exceptional-domain cap. To ensure this, for these zero-incidence
slots all tests in the filter pass deterministically whenever
sampling and domain-size checks succeed. Indeed every positive-mass
point of every donor piece misses each fixed form, and dually.
The only common failures are truncation of the sampling tables
or overflow, with probability $o(1)$ by the same filter estimate.
No union over slots is needed. On the other slots the expected
additional misses in good histories are at most
$2s(\log q)^{-8}=o(qD)$.

By Markov and the good-history probability, with probability
at least $1/2$ both filters succeed, all old exceptions return
and at most $\lceil qD\rceil$ slots miss the new product domain.
Fix public tables attaining at least this probability and condition
on success. The new mask consists of misses. Its slots all had
the former ordinary domain bound $e^{D+\Delta}$. To let the
decoder recover a domain for these exceptional slots, one must
also account for the description of that former domain. The next
paragraph gives the needed bookkeeping.

Keep only the two latest ordinary-domain descriptions and the
latest mask. A new ordinary description is always made from the
full ambient spaces, so decoding it uses no earlier message.
The former ordinary description costs at most $2qD\Delta/10$
by the preceding round, or zero if it is the ambient domain.
Adding $qD\Delta/10$ for the new description and $O(s)$ for
the mask fits $qD\Delta/2$. This proves the invariant at $\Delta/2$.

At termination $\Delta<H/\eta$ and still $\Delta\ge H/(2\eta)$
eventually. Storing the message and the word gives
$\mathcal H(F)\le qD\Delta+s(D+2\Delta)$, contrary to (2) with
$A>5/\eta$. This proves (1). In this argument it is the ability
to retest the fixed slots in both directions that removes the
number of scales from the independence threshold.

## 2. Why orienting every clique transitively fails

Take **any** list of nonincident pairs, not necessarily random.
On each retained edge choose one permitted orientation. Suppose
there is no directed triangle in this orientation. Every clique
then has a total order with all arcs forward, so the triangular
evaluation matrix gives clique number at most $d+1$.

For $d=k-2$, $q\asymp b$ and $N=t b^{k-2}e^{O(k)}$, such a graph
always has an independent $t$-set for large $k,r$. More generally,
for some absolute $C$ the same holds when $Cb/Y\le q\le b$
and $N\ge t(Cb/Y)^{k-2}$.

Assume $\alpha<t$. In any induced subgraph on $n\gg t$ vertices
some vertex has both indegree and outdegree at least $n/(10t)$.
Otherwise at least $n/2$ vertices have one common direction of
degree below that value. In their induced subgraph the average
degree is at most $n/(5t)$, giving independence at least
$(n/2)/(1+n/(5t))>t$ by the greedy independent-set bound.
Take the in-neighbors of such a vertex as the first block and
the out-neighbors as the second. Every edge between the blocks
goes forward, since the reverse arc would give a directed triangle.

Recurse inside the blocks for $\lceil\log_2 R\rceil$ levels,
where $R=\lfloor\min(d^{1/4},\sqrt{\log q})\rfloor$.
Retain $R$ equal-size leaves in their recursive order. Their log
size is at least $\log N-O(\log(2R)\log(10t))$. In the second
range restrict first to the stated threshold. With $D_0=d\log q$
both ranges give leaf log sizes at least $D_0-o(D_0/R)$ since
$R\log(2R)\log(10t)=o(D_0)$ and
$R|D_0-\log N|=o(D_0)$. In particular all splits are available.

Apply the [nested subspace proof](../lemmas/growing-flag-obstruction.md#building-groups)
with these leaves as intervals. Point and form multiplicities
are below $t=O(qD_0R)$ by nonincidence and $\alpha<t$.
The proof uses only the forward direction **between** intervals.
Inside each interval it extracts independent groups by the
binomial Ramsey bound and forbids both incidences between chosen
groups. Hence it applies with arbitrary intra-leaf orientations.
The resulting independent set has size at least
$c qD_0\log(1+R)$ with $c>0$ absolute, which exceeds $t$ in
the first range and in the second for sufficiently large $C$.

## 3. Allowing coordinated deletions in the adaptive additions argument

Fix $\delta>0$ and use the iid nonincident list, order and
independent marking of [adaptive additions](adaptive-flag-repairs.md),
in particular $q\asymp b$, $d/k\to1$,
$N=t b^{k-2}\exp(O(k))$ and $p=q^{-o(1)}$. Let $G_0$ be the
marked forward edges. With probability tending to one **every**
graph $G$ with
$$
 |E(G_0)\setminus E(G)|\le N^{2-\delta}
$$
has a $K_k$ or an independent $t$-set. All additions and deletions
can be chosen jointly after seeing the entire sample.

Write $\epsilon=\min(\delta/100,.001)$, $m=\lfloor\epsilon d\rfloor$,
and $Q_j=1+\cdots+q^j$, $Q=Q_d=N^{1+o(1)}$.
Use the simultaneous mixing test of the adaptive argument and the
global label multiplicity bound $M=N^{o(1)}$. Restrict the first
half to $m$ intervals of length $\lfloor N/(2m)\rfloor$. If any
has fewer than $N^{2-\epsilon}$ edges violating forward incidence,
use the [sparse interval argument](../lemmas/independent-overlay.md#a-sparse-interval-gives-an-independent-set-or-an-earlier-clique)
with gap $\epsilon/2$. This already allows arbitrary deletions.

### Sharing a deleted edge between witnesses

Call the missing marked forward edges deletions. Exclude from the
first-half construction every position with deletion degree above
$N^{1-50\epsilon}$. At most $2N^{1-50\epsilon}$ are excluded.
A surviving singleton or disjoint pair that passes the earlier
[mixing test](adaptive-flag-repairs.md#a-mixing-test-for-future-additions)
retains a fraction at least $\gamma'=p^4/(256q^2)$ of a future pool
of size $E\ge N^{2-8\epsilon}$, after removing edges touching
deleted neighbors. Indeed the original test retains $2\gamma' E$
and the loss is at most $2N^{2-50\epsilon}$. For a pair row we use
this only when the omitted incidence holds automatically.
Consequently all future pools stay above $N^{2-8\epsilon}$:
the initial exclusions lose at most $2N^{2-50\epsilon}$ and
$(\gamma')^{3m}=N^{-6\epsilon+o(1)}$.

At a given interval let $W$ be the point span of the current
prefix of $4j$ vertices, $j<m$, with $h=\dim W=3j$.
There are at least $N^{2-8\epsilon}/2$ candidate edges $il$
which pass the following tests.

* The left endpoint is good for all later pools. The right endpoint
  is good for the pools restricted by the left, including deletion
  restrictions. The total failures cost at most $2m N^{1.65}$ edges
  by the singleton test applied for each choice of left endpoint.
* We have $l-i\ge N^{1-9\epsilon}$ and the points of $i,l$ are
  independent modulo $W$. The failures cost at most
  $N^{2-9\epsilon}+NQ_hM$, since $H_l$ contains $W$ but misses $a_i$.

For every such prefix and pair there are simultaneously at least
$\lfloor N^{1-28\epsilon}\rfloor$ disjoint middle pairs $x,y$
as in the [four-vertex witness proof](adaptive-flag-repairs.md#uniform-four-vertex-witnesses)
before deletions. To check exponents, use two blocks of
$\lfloor N^{1-10\epsilon}\rfloor$ positions each. The first gives
$N^{1-13\epsilon-o(1)}$ or more successes up to an absolute factor
by the $q^{-h-2}p^{O(d)}$ bound. Quotient multiplicities and target
collisions lose at most $q^{h+1}M\le N^{3\epsilon+o(1)}$.
Keep $\lfloor N^{1-17\epsilon}\rfloor$ distinct targets. Until
the required number of pairs is reached each second-block trial
has success probability at least $N^{-17\epsilon-o(1)}$ by counting
the $q^h$ lifts and requiring the $h+2$ form constraints. Both
tail bounds beat all $N^{O(d)}$ choices. As before, the global
multiplicity event is charged once rather than conditioning future
trials on it.

Within each disjoint witness family remove pairs using excluded
vertices or a deleted edge to the prefix or the two endpoints.
This costs $O(kN^{1-50\epsilon})$. Remove up to $mN^{.65}$ pairs
failing the pair-row mixing test on later pools after both endpoint
restrictions. The remaining count summed over all $il$ is
$\Omega(N^{3-36\epsilon})$. A single deleted middle edge $xy$
can spoil at most $NQ_{h+2}M\le N^{1+3\epsilon+o(1)}$ of these
choices: fix $i$, then $a_l$ must lie in the span of $W,a_i,a_x,a_y$
by the prescribed quotient relation. Thus all deleted middle edges
spoil at most $N^{3-97\epsilon+o(1)}$ choices. Some quadruple
survives and extends the clique by four vertices at cost three
dimensions, retaining the required fractions in later intervals.

### A random tail extension after all edits are known

The prefix now has $4m$ vertices and dimension $3m$. Use
$k-4m$ consecutive tail blocks of length $B_0=\lfloor N/(3k)\rfloor$.
At each step choose uniformly in its block among **all** common
forward neighbors in $G_0$ of the current prefix. For this auxiliary
experiment ignore deletions. Nonincidence makes each such choice
increase the span dimension by one. Just before step $j$, indexed
from zero, the dimension is $h_j=3m+j$ and the prefix length is
$n_j=4m+j$. Throughout $h_j\le(1-\epsilon/2)d$ eventually.

We use the following properties simultaneously over all possible
prefixes and one or two specified later vertices. For an absolute
factor two the size of the choice set is at least
$$
 \tfrac12 B_0 p^{n_j} Q_{d-h_j}/Q .
$$
For any specified later vertex, the conditional probability that
the choice joins it by a marked forward edge is at most $8p/q$.
For two specified later vertices with distinct hyperplanes the
analogous probability is at most $8(p/q)^2$. To verify these
claims condition only on the labels of the prefix and the specified
vertices. Conditional on eligibility, the candidate point is uniform
outside the prefix span, by symmetry. Its probability to belong to
one or two distinct prescribed hyperplanes is at most $2/q$ or
$2/q^2$ respectively, and the corresponding marks are fresh.
The counts over the block are sums of independent indicators. The
mean choice count even multiplied by $(p/q)^2$ is at least
$N^{\epsilon/2-o(1)}$. Chernoff bounds for the lower count and
the two upper counts therefore beat all $kN^{O(k)}$ tests.

Put $z=p/q$ and $U=B_0 p^{4m}q^{-3m}=N^{1-3\epsilon+o(1)}$.
At step $j$ the choice count is at least $Uz^j/4$. Hence a
specified position in that block is chosen with probability at
most $(8z)^j4/(Uz^j)=N^{-1+3\epsilon+o(1)}$. A specified
deleted edge between steps $i<j$ has distinct endpoint hyperplanes
by nonincidence and the forward hit. Both endpoints must stay
eligible through the first $i$ steps, and the later one through
the intermediate steps. Even ignoring the condition at step $i$
that the earlier endpoint must join the later, its selection
probability as a pair is at most
$$
 (8z^2)^i\frac{4}{Uz^i}(8z)^{j-i-1}\frac{4}{Uz^j}
 \le N^{-2+6\epsilon+o(1)} ,
$$
since $8^k/z=N^{o(1)}$. These bounds concern the random choices
on the fixed sample. They require no independence of the deletion
set from the sample.

There are at most $4m N^{1-50\epsilon}$ deleted edges from the
prefix to the tail, and at most $N^{2-100\epsilon}$ deletions
within the tail. The union bound gives probability $o(1)$ of
using any. Thus a $K_k$ exists in $G$, as required.

The same argument gives the intermediate field window
$C_\delta b/Y\le q\le b$ at $d=k-2$ and
$N=\lceil t(C_\delta b/Y)^{k-2}\rceil$. Only the sparse interval
constant depends on the fixed exponent gap, as in
[the previous field comparison](adaptive-flag-repairs.md#the-loss-across-the-field-window).
The remaining repair problem allows deletions of order $N^{2-o(1)}$
and directed triangles, while preserving enough edges for (1)
or a replacement independence estimate.

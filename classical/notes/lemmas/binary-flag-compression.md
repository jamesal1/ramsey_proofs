# Compressing nonincident pairs in growing dimension

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Target and comparison](../targets/growing-flags.md#approaching-the-construction-ceiling).
Mathematical draft for review. Logs and entropies use base $e$.

## Statement

Let $q$ tend to infinity through powers of two and let $d\to\infty$.
Put
$$
 D=(d+1)\log q,\quad H=d+\log q,\quad
 Y=1+\log(D/H).
$$
For absolute constants $C,A$ and any
$Y\le Z\le Y+(\log q)/d$ take
$$
 t=\lceil CqDZ\rceil,\qquad
 N=\left\lfloor t q^{d-1}e^{-AH/Z}\right\rfloor .
$$
Sample $N$ independent uniform nonincident point and hyperplane pairs
in $\mathrm{PG}(d,q)$. Join $i<j$ if $a_i\in b_j$, writing $a_i$ for
the point and $b_i$ for the hyperplane. Then
$$
 \Pr(\alpha(G)\ge t)<e^{-t}
 \quad\text{for all sufficiently large }d,q. \tag{1}
$$
Always $\omega(G)\le d+1$ since each new form separates its point
from the preceding clique points.

This is [Bradač's nonincident construction, §2.4](https://arxiv.org/pdf/2605.28793#page=8).
The entropy lower bound for a selected subsequence, temporary scan,
vector exposure and repeated domain reduction follow the approach of
[OpenAI's fixed-row paper](https://github.com/openai/math/blob/main/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf)
and the [Davis project foundations](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/foundations/),
[ordered validation](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/ordered/)
and [schedule](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/proof/).
Here there is no reverse-incidence veto. This removes the core and
rank cases. The new input used below is a binary additive-energy
argument with several independently chosen pieces of a distribution.
It allows a log loss of order $H/Z$ and avoids any induction in the
projective dimension. No fixed-dimensional asymptotic estimate is
substituted at a growing dimension.

## 1. Describing samples from a sparse pair

Write $Q=(q^{d+1}-1)/(q-1)$. The mean fraction of incident points
is $\rho=(Q-1)/(qQ)$. For a point law $P$,
$$
 \sum_y (P(y^\perp)-\rho)^2\le q^{d-1}\|P\|_\infty. \tag{2}
$$
Indeed the incidence matrix times its transpose is $q^{d-1}I$
plus a constant matrix. The dual statement holds as well.

Use a parameter $K\ge H$. Suppose $P$ and $R$ are point and
dual-point laws supported on at most $a$ and $b$ labels, respectively,
with $|\log(ab)-D|\le 10K$. Suppose each law has at most $.01$
of its mass on atoms larger than $e^K/a$ and $e^K/b$, respectively.
Assume the incidence probability under their product is at most
$10^{-4}/q$.

**Piece lemma.** There are disjoint pieces of $P$ of total mass at
least $.8$, each of mass $\ge e^{-O(K)}$. On each piece the conditional
law, after choosing a vector representative for each projective point,
is supported on a binary affine space of size at most $a$, and has
maximum atom $e^{O(K)}/a$ or smaller. A space takes $O(D^2)$ nats
to specify by a translate and generators. We will describe only the
spaces of sampled pieces.

To prove this, remove the heavy atoms of $R$ and normalize to $R'$.
From $P$ remove heavy atoms, atoms below $e^{-K}/a$, and points
incident to more than $1/(2q)$ of $R'$. By Markov the retained mass
exceeds $.95$. Fix vector representatives of the dual points.
For each remaining point with initial representative $x$, there
exists a nonzero scalar $c_x$ such that
$$
 \mathbb E_{y\sim R'}(-1)^{\mathrm{Tr}(c_x x\cdot y)}
 \le -1/(2q).
$$
Indeed summing over all nonzero scalars gives
$q\Pr(x\cdot y=0)-1\le-1/2$, by orthogonality, with the absolute
trace to $\mathbb F_2$.

Take any residual set of these rescaled points $X$ of $P$-mass
at least $.1$. Thus $|X|\ge .1 a e^{-K}$. Put
$S(y)=\sum_{x\in X}(-1)^{\mathrm{Tr}(x\cdot y)}$.
The trace pairing is nondegenerate on the additive binary group
of size $e^D$. Orthogonality and Jensen give additive energy
$$
 E(X)=e^{-D}\sum_y |S(y)|^4
 \ge e^{-D}\frac{b}{2e^K}\left(\frac{|X|}{2q}\right)^4
 \ge e^{-O(K)} |X|^3 . \tag{3}
$$
Apply [Balog–Szemerédi–Gowers in the form of Reiher and Schoen](https://arxiv.org/abs/2308.10245)
to obtain a subset of size $e^{-O(K)}|X|$ or larger with doubling
$e^{O(K)}$ (difference equals sum here). By
[Gowers, Green, Manners and Tao on Marton's conjecture](https://arxiv.org/pdf/2311.05762)
it is covered by $e^{O(K)}$ translates of a binary subspace of size
at most $|X|$. Take its largest part in one translate. Its original
mass is at least $e^{-O(K)}$ by the lower atom cutoff. Remove this
piece and repeat until the residual mass is below $.1$. This proves
the assertion, including the conditional atom bound. The subspaces
are binary, not necessarily linear over $\mathbb F_q$.

## 2. Filtering a known domain

Let $V$ be a known set of dual points with $|V|\le e^{\log b+g}$,
$g\ge0$. There is a randomized description of a subset $V'\subseteq V$
of size at most $b e^{C_1 K}$ with cost
$$
 O\big(D^2\log\log q+qK(g+K)\big). \tag{4}
$$
For every fixed $y\in V$ with $P(y^\perp)\le 10^{-6}/q$, the miss
probability is at most $(\log q)^{-8}$. Constants throughout are absolute.
Only $V$, the size parameters and fresh public randomness are needed
by the decoder. The sampled point law itself is private to the encoder.

Draw $m=\lceil C_2\log\log q\rceil$ independent pieces, with probability
proportional to their mass. From each draw $n=\lceil C_3 q(g+K)/m\rceil$
independent samples conditional on that piece. A batch passes $y$ if
at most $n/(4q)$ samples are incident to it. Keep $y$ when at least
half its batches pass. For a fixed sparse $y$, the expected incident
fraction in a batch is at most $10^{-6}/(.8q)$. Markov and independence
of the batches bound rejection by $(\log q)^{-12}$ for large enough $C_2$.
This averaging matters because a single piece can place all its mass
on a hyperplane that was sparse under the original law.

Condition on the pieces. For each, (2) bounds the number of dual
points with incidence probability below $1/(2q)$ by
$O(q^{d+1}e^{O(K)}/a)\le b e^{O(K)}$. Even the union over the
$m$ batches has this size bound. Outside this union a batch passes
with probability at most $\exp(-c n/q)$ by the binomial tail.
The chance of passing half is at most $2^m\exp(-c mn/(2q))$.
Since $m=o(K)$ and $|V|\le b e^g$, the expected number of
such survivors is at most $b e^{-2K}$ on increasing $C_3$.
Return the empty set on overflow of the stated cap. Markov bounds
this failure by $(\log q)^{-12}$ eventually.

For the coding cost specify the $m$ affine spaces. On each, a public
uniform point and a public uniform number in $[0,1]$ permit rejection
sampling with acceptance probability $e^{-C_4K}$, using the conditional
atom bound and the space size. The decoder only needs the index of
the first success. Truncate each independent table at $\lceil
e^{2C_4K}\rceil$, using an empty result on any failure. This costs
$O(K)$ per sample with total failure probability below $(\log q)^{-12}$
for $g\le 2D$, the only range used (one can always replace larger
$g$ by $2D$). Indeed $\log(qD)=O(K)$. The sampled vectors decode
to projective points. No list of the private pieces is sent.
The same construction with sides exchanged filters points.

## 3. Invariant and temporary scan

Suppose the event in (1) has probability at least $e^{-t}$.
Condition on it and choose an independent subsequence of length
$t$ by any fixed rule. For any further random subsequence $F$ in
order, of length $n\le t$, the probability of each specific word of
length $n$ is at most $e^t\binom Nn q^{-2dn}$. There are at least
$q^{2d}$ choices at each original position. This union bound remains
valid for adaptive subsequences and extra randomness. Taking negative
logs and expectations gives
$$
 \mathcal H(F)\ge (D+AH/Z)\mathbb E n-3t. \tag{5}
$$
Here $n\log(t/n)\le t/e$, including $n=0$ by continuity.

At scale $\Delta$ maintain a message of entropy at most $qD\Delta$
that gives the length and a set of at most $e^{D+\Delta}$ possible
pairs at each slot. Initially take $\Delta=D$ and no message, since
$Qq^d\le e^{2D}$. Fix a sufficiently small absolute $\eta>0$,
and while $K=\eta\Delta\ge H$ we halve $\Delta$ at expected cost
$O_\eta(qD)$ discarded slots per round. The message need not describe
the positions in the original list.

For a temporary history start with the message. Maintain the set $U$
of hyperplanes avoiding the point of every previously recorded pair.
Initially take all hyperplanes. Every current hyperplane is in $U$.
Record a pair if its point is on more than $|U|/(2q)$ members of
$U$ and update $U$ by removing those members. The new hyperplane
remains, so at most $4qD$ pairs are recorded. Drop these recorded
slots. Store their indices by a mask and their values by the previous
domains. For each remaining slot, with $u=\log |U|$ at that step,
the history gives point and form domains of sizes at most
$$
 a_i=16e^{D-u},\qquad b_i=e^u, \tag{6}
$$
by (2). These numerical upper bounds may exceed the ambient sizes.
The values $u$ are nonincreasing, since only recorded steps change
$U$.

Write $J=D+\log16$. If $S$ is the remaining slot set and $\theta$
the temporary history, then
$$
 \mathbb E\big[|S|J-\mathcal H_\theta(F_S)\big]
 \le C_5 qD\Delta . \tag{7}
$$
Indeed $\mathcal H(\theta)\le qD\Delta+O(t)+(D+\Delta)\mathbb E(n-|S|)$.
Subtract (5) from this plus $J\mathbb E|S|$ since $F$ is recoverable.
The $D$ charge cancels for every recorded slot. Here and below
$t=O(CqDZ)=o(qDH)$ for any fixed $C$, since $Z/H\le Y/H+1/d$.
In particular $C_5$ can be
absolute, independent of how large the fixed $C$ is. The temporary
history is used for analysis only and is not part of the next message.

## 4. Exposure and the choice of tests

Divide $[0,D]$ into bins of width $K$ (shorten the last if needed).
Within each bin split the remaining positions in time order into
blocks of $m_0=4T$ positions, $T=\lceil qK\rceil$. Discard the
last incomplete block per bin, losing $O(qD)$ positions. Restricting
to the full blocks preserves (7) by subadditivity and the slot caps.

The following details justify using conditional marginal laws even for
a subsequence selected after seeing the stream. In each of $T$ rounds
choose one fresh slot per block uniformly without replacement, independently
across blocks. Let $E$ denote these representatives and $\theta$ now
include the earlier exposures and the new indices but not the new
values. For each unexposed slot put
$$
 \delta_i=J-\mathcal H_\theta(F_i),\qquad
 I_i=I_\theta(F_i;F_{E\setminus\{i\}}).
$$
At a uniformly chosen round the following expected sums hold with
$B=C_5 qD\Delta$ up to absolute constant factors.
$$
 \mathbb E\sum_i\delta_i\le B,\quad
 \mathbb E\sum_i I_i\lesssim B/T,\quad
 \mathbb E\sum_{i\in E}\delta_i\lesssim B/m_0,\quad
 \mathbb E\sum_{i\in E} I_i\lesssim B/(m_0 T). \tag{8}
$$
The expected joint deficit of the unexposed slots cannot increase,
by the chain rule. It dominates both the marginal deficit sum and
total correlation (sum of marginal entropies minus joint entropy).
Exposing $E$ decreases total correlation in expectation by the
correlation within $E$ plus $\sum_{i\notin E} I_i$ over the other
unexposed slots. Telescope this over the rounds. For a slot $i$,
omit the entire representative from its block in the information
test. The resulting quantity is independent of the choice in its
block before revealing any new values. It equals $I_i$ if selected
and is at most $I_i$ otherwise. Since its selection probability is
at most $2/m_0$, this gives the selected-slot estimate and then the
full sum. The marginal deficit estimate uses the same sampling bound.

Use two passes with disjoint sets of earlier exposures. For example
draw a random permutation per block, take the first $T$ places in
one pass and the next $T$ in the other, with a uniform round in each.
Each pass conditions only on its own history, and every slot is still
unexposed in at least one. We can use separate representatives in the
two passes and discard the union of their bad blocks.

In each pass declare a representative usable when
$\delta_i\le 10^{-4}K$ and $I_i\le 10^{-5}/q$.
By (8) the expected number of positions in blocks failing either test
is $O(B/K+qB/T)=O_\eta(qD)$. At a usable slot each marginal
entropy deficit relative to (6) is at most $\delta_i$. Thus each
marginal has at most $.01$ mass above $e^K$ times its reciprocal
domain bound for large $K$. Indeed the positive part of the log
likelihood relative to that reciprocal has expectation at most the
deficit plus one, by integrating the negative tail.

For each bin and pass use the first two usable representatives
to obtain an early point law, and the last two to obtain a late
dual law. Drop the first two and last two usable blocks of each bin
from the targets (all if fewer than five), at cost $O(qD)$.
For the early pair use the first point and the second dual,
and for the late pair the penultimate point and last dual.
Their joint incidence probability is zero. The product incidence
probability is at most $10^{-5}/q$ since relative entropy from
a law supported outside an event to a law giving it mass $p$ is
at least $-\log(1-p)\ge p$, and pair information is at most $I_i$.
Equation (6) and the bin width give $|\log(ab)-D|\le 10K$.
This supplies the hypotheses of Section 1 for each pair.

For any unexposed target slot in the pass, the realized dual is
sparse into **all** strictly earlier representative point laws,
except with conditional probability at most $10^6 q I_i$.
Indeed conditional on the slot value, the joint vector of other
representatives must avoid incidence in every earlier point
coordinate. If one marginal assigns incidence mass above
$10^{-6}/q$, the conditional divergence to the vector's marginal
law is at least $10^{-6}/q$. Average over the slot and use Markov.
The same reasoning applies to the point and all later representative
dual laws. By (8) the expected losses for these two tests in both
passes total $O_\eta(qD)$. No union bound over the number of bins
is needed. All losses are estimated separately in each pass before
assigning a surviving target to a pass where it is unexposed.

## 5. Passing a smaller message

In each pass start with all dual points, and visit bins with donors
in time order (decreasing $u$). Use the early point law in each
bin in Section 2 and store the resulting domain for that bin.
Carry that domain forward as $V$ for the next test. Round the log
bound $\log b$ up to the upper end $v$ of the bin, so the new domain
has size at most $e^{v+C_1K}$. For the first test use
$g=D-v+2K$, and subsequently $g=v_{\rm prev}-v+(C_1+2)K$.
These suffice even using the original unrounded $b$ in (4).
For the overflow test both encoder and decoder use the public cap
$e^{v+C_1K}$. Increasing the cap from its private value only reduces
the probability of overflow. Use the analogous rounded cap in reverse.
The sum of $g+K$ is $O(D)$ by telescoping. Harmlessly truncate $g$
at $2D$ if necessary. Use the dual procedure in reverse time for
the late dual laws, starting with all point labels. Here the log
bounds are $D-u+\log16$, rounded up using the lower bin endpoint.
The sum is again $O(D)$.

For a surviving target take the product of the two domains at
its bin in a pass where it was unexposed. Every donor used to
filter its dual was earlier and every donor used to filter its
point was later. Thus Section 4 gives the required sparsity for all
these tests. Conditional on the actual word, the analysis histories
and choices, use fresh random tables for each test. A fixed such target
fails with probability at most $O((D/K+1)(\log q)^{-8})$ by Section 2,
conditioning successively on the preceding domains. Drop failures,
at expected cost $o(qD)$ since $D/K,Z=O(\log q)$. The product size is at most
$e^{D+C_6 K}$ for an absolute $C_6$.

The new message consists of the test descriptions in (4), the
occupied bin masks, and the list of pass and bin indices for the
surviving slots in order. The decoder runs the tests on the full
initial domains. It needs neither the old message nor the donor
laws. The length in nats, including padding and counts, is at most
$$
 C_7\left(qDK+\frac{D^3\log\log q}{K}
       +t\log(2+D/K)\right). \tag{9}
$$
The $D^2\log\log q$ term per test is from describing the binary spaces.
Since $D/K\le D/H\le 2\log q$ and $Z=O(\log q)$,
the space cost divided by $qDK$ is
$O((\log q)^2\log(2+\log q)/q)=o(1)$.
The last term divided by $qDK$ is $O(CZY/H)=o(1)$, using
$Y^2/H+Y/d=o(1)$.
This justifies the bound $C_8 qDK$ for an absolute $C_8$.
Fresh public tables need not be sent. Average the number of losses
over them and fix tables for this round that achieve at most that
average. The private random choices of pieces and indices are allowed
in (5), and only their descriptions enter (9).

Fix $\eta$ so small that $C_6\eta,C_8\eta<1/2$.
The domain and message bounds now give the invariant at
$\Delta/2$. The loss per round is at most $C_9 qD$ with $C_9$
depending only on this fixed $\eta$. There are $O(Y)$ rounds.
Take $C$ large enough that $\mathbb E n\ge t/2$ at termination.
At that point $\Delta<H/\eta$. Make one final temporary scan
without reducing the domains again. Charging the unrecorded slots
at $J$ and the recorded ones at $D+\Delta$, we get
$$
 \mathcal H(F)\le D\mathbb E n+5qD\Delta+O(t).
$$
Since $t\ge CqDZ$, $C\ge1$ and $Z=o(H)$, this contradicts (5)
for $A>20/\eta$. Constants were chosen before
taking $d,q$ sufficiently large. This proves (1).

## 6. Ramsey comparison

Let $k,r=t/k\to\infty$, $L=\log r$, $Y_*=1+\log\min(k,L)$.
Now $t$ denotes the requested independence threshold. Put
$Z_*=Y_*+L/k$.
Take $d=k-2$ and a power of two
$q\asymp r/(L Z_*)$ with a sufficiently small absolute multiplier.
Use $Z=Y+(\log q)/d$ in (1).
Then $\log q\sim L$, $D/H\asymp\min(k,L)$, $Z\asymp Z_*$,
$H/Z=O(k)$ and the independence
threshold in (1) is at most $t$ and at least a fixed fraction of it.
Consequently
$$
 \boxed{R(k,t)\ge t\left(\frac{c r}{L Z_*}\right)^{k-3}} .
 \tag{10}
$$
For $L=O(kY_*)$ we may replace $Z_*$ by $Y_*$ with a constant
depending on that comparison. In this range the loss of one power
of the field size is the main distinction between the two rules.
In particular if $L=O(k)$, (10) matches the
[construction ceiling](growing-flag-obstruction.md#field-sizes-for-two-growing-parameters)
within $e^{O(k)}$ for fields up to $(r/L)^{2-\delta}$ for fixed
$0<\delta<1$. The lower construction itself is in that range.
For $k=t^{\alpha+o(1)}$, $0<\alpha<1$, this reads
$$
 \log R(k,t)\ge k\log(t/k)-k\log\log t
                    -k\log\log\log t-O_\alpha(k).
$$
This comparison is to the capacity of the specified lists. It still
leaves the iterated-logarithm factor per row against the general
factorial upper benchmark where that benchmark applies.

## 7. The exact power for nonincident lists

For $q\le (r/L)^{2-\delta}$ with $0<\delta<1$ fixed, any
nonincident list in dimension $d=k-2$ with independence below $t$
has length
$$
 N<t\left(\frac{C_\delta r}{L Y_*}\right)^{k-3}. \tag{11}
$$
Here is the extra factor beyond the joint ceiling for both rules.
Choose a uniform projective line and color its points independently
red or blue with equal probability. Keep positions whose point is
on the line and red and whose hyperplane cuts the line in a blue
point. Given that the point is on the line, the cut exists and is
distinct by nonincidence. Thus the expected retained count is
$N(q+1)/(4Q)$ and the result is independent. Hence
$N\le 8t q^{d-1}$.

For detail, put $B=r/(L Y_*)$ and suppose $N\ge t(C_\delta B)^{d-1}$.
The line bound gives $q\ge(1-o(1))C_\delta B$.
In the [single-position argument](growing-flag-obstruction.md#field-sizes-for-two-growing-parameters)
take $W_0=B^{(1-\delta/4)k}$ as before. We still have
$q^{d+1}t^2=o(W_0^2)$ and $\log(N/W_0)\ge(\delta/8)kL$
eventually. Thus $q\le C'_\delta r/L$. Also
$d\log q-\log N\le k\log(C'_\delta Y_*)$ since $q<t$.
The nested argument there with
$R=\lfloor\min(d^{1/4},\sqrt{\log q})\rfloor$ now forces
$t\gg q k L Y_*$, contradicting sufficiently large $C_\delta$.
This proves (11). In particular the nonincident ceiling is reached
within $e^{O(k)}$ already for $k\gtrsim L/\log L$.

For $k=o(L/\log L)$, (10) instead gives
$t(ct/L^2)^{k-3}$. The [weighted incident count](weighted-incident-ranks.md)
gives the stronger $t(ct/(kL^2))^{k-2}$ in this range. See the
[crossover calculation](../targets/growing-flags.md#slow-rows-and-the-incident-rank-scan).

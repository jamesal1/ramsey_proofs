# The independence threshold at a prescribed list length

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Growing rows](growing-flags.md) · [Earlier stopping scales](growing-frontier.md) · [Binary compression](../lemmas/binary-flag-compression.md)

**Mathematical draft outside Lean.** Let $q\to\infty$ through
powers of two and fix $0<b<1/2$. Let $q^b\le d\le\sqrt{q/\log q}$.
For **every** length $N\ge q^{.6d}$, put
$$
 \sigma=\log q,\quad D=(d+1)\sigma,\quad
 H=(d\sigma-\log N)_+,\qquad
 Z=1+\log\frac{D}{\sigma+H}.
$$
All logarithms are natural. Use the ordered nonincident list
in projective dimension $d$ with edges $ij$ for $i<j$ and
$a_i\in H_j$. Then
$$
 \boxed{\min_{\text{lists of length }N}\alpha(G)
       \asymp_b \max\{q D Z,\ Nq^{1-d}\}.} \tag{1}
$$
An iid uniform nonincident list attains the upper bound with
probability tending to one. Both bounds allow repeated labels.
In particular $R(d+2,t)>N$ for integer
$t\ge C_b\max\{qDZ,Nq^{1-d}\}$, since the ordered graph has a
triangular evaluation matrix with nonzero diagonal on any clique.

For $q^{.6d}\le N\le q^d$ the same conclusion holds with
absolute constants in either of the following ranges.

* $\exp(C_0\sqrt\sigma)\le d\le c_0\sqrt{q\sigma}$.
* Arbitrary $d\to\infty$ with
  $H\ge C_0\max\{\sigma/\log d,D/\sqrt{q\sigma}\}$.

Here $C_0$ is sufficiently large and $c_0>0$ sufficiently small.

For example, take $q^b\le d\le\sqrt{q/\sigma}$ and $Y=\log\sigma$.
At $N=\lfloor q^{d(1-1/Y)}\rfloor$
the threshold is $\Theta(qd\sigma\log Y)$, saving an unbounded
factor of order $Y/\log Y$ over the independence allowance at
$N=\lfloor q^d e^{-d}\rfloor$. At $N=q^d$ it is $\Theta_b(qd\sigma^2)$.
At still larger $N$ the contribution of the line eventually
dominates. The precision here concerns **prescribed order**.
The smaller threshold in the first example requires a larger
order loss. Optimizing the field near factorial order still
leaves the iterated logarithm.

## Proof flow

Use the incidence second moment for the smaller orders, nested
subspaces as the order approaches $q^d$, and the line bound for
arbitrarily long lists. For the upper bound choose the last
compression scale using the order deficit. At the largest orders
the number of bins can be a power of $q$. Encode their indices
in time order, since the number of forms surviving the temporary
scan never increases. Check the resulting description cost and
the number of rounds separately.

## Lower bound for every list

The [line argument](../lemmas/binary-flag-compression.md#7-the-exact-power-for-nonincident-lists)
gives $\alpha\ge Nq^{1-d}/8$ by coloring points of a random
line red or blue and retaining positions with a red point
whose hyperplane cuts the line in a blue point.

We always have $\alpha\gg qD$. Indeed we may suppose all point
and hyperplane multiplicities at most $qD$ since each repeated
label gives an independent set. While a pool has size
$W\ge q^{.55d}$, use the [incidence estimate](../lemmas/growing-flag-obstruction.md#keeping-all-earlier-pools-large)
on both sides to find a position with at most $2W/q$ hits in
either direction. The exceptions together number at most
$8q^{d+1}(qD)^2/W=o(W)$. Delete the chosen position and all
hits, losing at most a fraction $5/q$ each time. This gives
$\Omega(qD)$ choices since the initial log size exceeds the
stopping log size by at least $.05d\sigma$.

It remains to recover the multiplier $Z$ when $H\le d\sigma/100$.
Take
$$
 R=\max\left(1,\left\lfloor
          \frac1{1000}\left(\frac{d\sigma}{H+\sigma}\right)^{1/4}
                      \right\rfloor\right).
$$
Then $100RH\le d\sigma$ and $\log(1+R)\gg Z$.
In all stated ranges $R=O((q\sigma)^{1/8})$, either by the
dimension cap or by the lower bound on $H$. Thus $100R^2\le q$.
Also $R=O(d^{1/4})$ gives $100R\le d$ eventually and
$$
 R^2\log(d+R+2)+R\log(qd\sigma R)=o(d\sigma).
$$
The [nested subspace theorem](../lemmas/growing-flag-obstruction.md#statement)
therefore gives $\alpha\gg qD\log(1+R)$. When $H>d\sigma/100$,
$Z$ is bounded and the preceding greedy estimate suffices.

## Upper bound with many bins

We prove an auxiliary statement with absolute constants $C,A,M$
for arbitrary $d,q\to\infty$. For
$M\max\{\sigma,D\sqrt{\sigma/q}\}\le h\le D$
let $W=1+\log(D/h)$. Whenever
$$
 t\ge CqDW,\qquad N\le t q^{d-1}e^{-A h/W}, \tag{2}
$$
the iid ordered nonincident list has $\Pr(\alpha\ge t)<e^{-t}$
for all sufficiently large parameters. The proof
uses the binary compression draft and its
[audit](../lemmas/binary-compression-audit.md#checks-on-adaptive-choices-in-both-versions).
The point of including the constants below is that $W$ can be
comparable to $\sigma$, or bounded.

Suppose the tail bound fails. Conditional on the event, choose
an independent word of length $t$. Any further random subsequence
$F$ of length $n$ satisfies
$$
 \mathcal H(F)\ge (D+Ah/W)\mathbb E n-3t
$$
by the union bound on occurrences of a specified word.
Set $\Delta=D$ initially and halve it while $K=\eta\Delta\ge h$
with a fixed small $\eta$. Maintain the domain invariant of
[variable stopping](growing-frontier.md#a-variable-stopping-scale),
with message length at most $t\Delta/(CW)$ and log domain
size at most $D+\Delta$ per slot. Uniformly in these rounds
$$
 D/K\le D/h=e^{W-1}\le \sqrt{q/\sigma}/M,\qquad
 \log(qD)\le 2\sigma+\log K,\qquad W\le\sigma,\quad K\ge M\sigma.
$$
Here and below bounds involving $M$ are used after choosing
$M$ large, independently of $b$.

### Filters and errors

Use the ordinary piece extraction with $K\ge\sigma$. In the
[domain filter](../lemmas/binary-flag-compression.md#2-filtering-a-known-domain)
take $\lceil C_2 W\rceil$ batches with
$\lceil C_3 q(g+K)/\lceil C_2 W\rceil\rceil$ samples each,
where $g$ is the inherited log gap. The pointwise error can
be made at most $e^{-B W}$ with arbitrarily large fixed $B$.
Indeed the sparse-target failure probability per batch is below
$.01$, so the majority tail is $e^{-\Omega(C_2W)}$. Outside
the low-rate exceptions the majority pass probability is at
most $2^{O(C_2W)} e^{-\Omega(C_3(g+K))}$. Choose $C_2$
depending on $B$, then $M$ large enough compared to $C_2,B$.
The cap and sample constants can be chosen independently of
$B$. The exception union increases the log cap by
$O(\log(C_2W))=o(K)$ and the mask overhead $O(C_2W)$ is at
most $K$. Hence the overflow probability is at most $e^{-2K}$
using an absolute large $C_3$. Truncating public sampling tables
has still smaller error, since $\log(qD)=O(K)$. The total
samples per test are $O(q(g+K))$, including rounding.

The [temporary scan, exposure and donor choices](../lemmas/binary-flag-compression.md#3-invariant-and-temporary-scan)
are unchanged. Their expected joint deficit bound becomes
$O((t/(CW)+qD)\Delta+t)=O(t\Delta/(CW))$, since $M\ge C$
can be required. The scan, incomplete blocks, unusable
blocks, endpoint reservations and failed sparsity tests cost
$O_\eta(t/(CW))$ positions in expectation per round, using
$\lceil qK\rceil$ exposure steps per pass. The maximum over
the entire vector of representatives is essential for this
cost to be independent of the number of bins. Failed domain
filters cost at most $O(t e^{-(B-1)W})$ per round by a union
bound along the two chains. This estimate is small even when
$W$ is bounded, by choosing $B$ large.

### Describing the bins

The new message retains the two chains of domain filters in
both passes. The total gap cost is $O(qDK)$, as the gaps
telescope. The affine-space cost is $O(C_2 D^3 W/K)$.
Its ratio to $qDK$ can be made arbitrarily small after fixing
$C_2$, since
$$
 \frac{D^2 W}{qK^2}\le\frac{W}{M^2\sigma}\le\frac1{M^2}.
$$
The bin of a surviving slot is determined by the temporary
scan value $\log|U|$ immediately before it. This value is
nonincreasing, and the same scan precedes both exposure passes.
Subsequence deletions preserve this ordering. Thus encode the
bin sequence by its run lengths.
A unary description costs $O(t+D/K)$ bits. The pass choices,
chain masks, length and any empty-result bits fit the same bound.
Use public bin endpoints for the domain caps as in the audit.
This makes the new message cost
$$
 O(qDK)+O(C_2 qDK/M^2)+O(t),
$$
even when $\log(D/K)$ is of order $\sigma$. Choose $\eta$
small enough that the $O(K)$ excess of the new log cap fits
$\Delta/2$ and the first term fits $t\Delta/(4CW)$.
Choose $M$ large enough that the remaining terms fit the
same allowance. This restores the invariant.

There are at most $O(W)$ rounds. Choose $\eta$ first, then $C$
large and $B$ large enough to retain expected length at least
$t/2$, then $C_2$ and $M$ as above. The $C_2$ dependence occurs
only in errors and in terms controlled by increasing $M$. At termination
$\Delta<h/\eta$. By the [last scan](growing-frontier.md#exposure-and-replacement)
the entropy above $D\mathbb E n$ is at most
$5th/(C\eta W)+O(t)$. This contradicts the word lower bound
for sufficiently large absolute $A$, since $h/W\ge M$.
This proves (2).

## Choosing the scale for an arbitrary order

Set
$$
 h=\max\{M\sigma,MD\sqrt{\sigma/q},H/(2A)\}.
$$
Then $h\le D$ eventually and $W=O(Z)$ as $h\gg\sigma+H$.
The three possible maxima give respectively
$$
 \frac{Ah}{W}\le
 \begin{cases}
  2AM\sigma/\log d & (h=M\sigma),\\
  3AMD/\sqrt{q\sigma} & (h=MD\sqrt{\sigma/q}),\\
  H/2 & (h=H/(2A)).
 \end{cases}
$$
Indeed in the first case $W\ge(\log d)/2$ and in the second
$W=1+\frac12\log(q/\sigma)-\log M\ge\sigma/3$.
The factor $W$ in the order exponent thus allows a shortfall
smaller than the affine description scale by a factor of order
$\sigma$ when that scale binds.

For $q^b\le d\le\sqrt{q/\sigma}$ the first two charges are
$O_b(1)$. Thus
$$
 t=\left\lceil C_b\max\{qD Z,N q^{1-d}\}\right\rceil
$$
satisfies (2) for sufficiently large $C_b$. For the third charge
use $N=q^d e^{-H}$ and $t\ge q$. This proves (1).

For $N\le q^d$ it suffices to have $Ah/W\le H+\log D$,
since $t\ge qD$. For $\exp(C_0\sqrt\sigma)\le d\le c_0\sqrt{q\sigma}$
the first charge is at most $\log d$ by choosing $C_0$ large.
The second charge is $O(1)$ below $d=\sqrt{q/\sigma}$ and at
most $6AMc_0\sigma\le\log d$ above it by choosing $c_0$ small.
Finally for arbitrary $d\to\infty$ and
$H\ge C_0\max\{\sigma/\log d,D/\sqrt{q\sigma}\}$, all three
charges are bounded by $H$. This proves both additional ranges.
This includes the example $H\sim d\sigma/\log\sigma$ whenever
$d/\log\sigma\to\infty$, including $d$ polynomially larger than
$q$.

# 2. Constructing the lower bounds

[Contents](README.md) · [Field choices and intermediate estimates](notes/targets/growing-flags.md) · [Upper comparison](deletion.md)

## Two ordered graphs

Use the point and hyperplane models of [Bradač, ``2.4–2.5](https://arxiv.org/pdf/2605.28793). A list of $N$ flags gives a graph on **positions**. Repetitions are allowed. Write $a\perp b$ if the form $b$ vanishes on the point $a$ in projective space $\mathrm{PG}(d,q)$. All tests below put $(a,b)$ earlier than $(x,y)$.

* **Nonincident flags.** Require $a\not\perp b$ in each flag. Join the positions if $a\perp y$. A clique gives a triangular matrix of evaluations with nonzero diagonal. Its rank is at most $d+1$, so take $d=k-2$.
* **Incident flags.** Require $a\perp b$ in each flag. Join if $a\perp y$ and $x\not\perp b$. Along a clique each next point escapes the span of the preceding points, since the immediately preceding form vanishes on that span. The last form vanishes on all points of the clique, so its order is at most $d$. Take $d=k-1$.

In either case it remains to exclude an independent subsequence of length $t$. For iid uniform flags one can fix its positions, count the successful label sequences and multiply by $\binom Nt$. A bound below one gives $R(k,t)>N$. A separate alteration argument below allows more witnesses if we can remove them cheaply.

## Growing fields and slowly growing rows

Put $\sigma=\log q$, $D=(d+1)\sigma$, $J=d\sigma$. In the incident case a random flag costs roughly $(2d-1)\sigma$ nats to specify. An independent word of length $t$ should cost roughly $tJ$. Saving $(d-1)\sigma$ per position pays for the $q^{d-1}$ factor in $N/t$. The challenge is to keep the total overhead small when $d$ grows.

1. In the [reverse scan](notes/lemmas/reverse-potential.md) keep, for each later form $y$, a set of possible partners $X_y$. Recording $(a,b)$ forces $X_y\gets X_y\cap b^\perp$ whenever $a\perp y$. Record positions which substantially shrink these sets. Charging the logarithmic loss to the affected partners bounds the number of full records. For a common starting domain of size $\le e^{J+\Delta}$ the [refined count](notes/lemmas/round-slow.md) for length $n$ is
   $$
   Jn+O\big(n(1+\log D+\Delta/\sigma)+qD\Delta\big)
   $$
   in log units. The full records share the domain saving. Charging their unrestricted cost at every stage would lose the estimate.
2. To supply those domains, use samples from earlier and later blocks to detect conflicts. A frequently hit form can have many mutually incident partners, so one also tests the **joint** point and form law. In characteristic two the [additive energy argument](notes/lemmas/joint-flag-compression.md) describes heavy exceptional sets. [Fixing the empirical tests first](notes/lemmas/entropy-recycling.md) lets each smaller domain replace its predecessor in the description. Repeating this step and applying the common-domain count at the end gives the [single-log estimate](notes/lemmas/single-log-incident.md) for $H=\log(t/k)$, $k\to\infty$, $k=o(H)$,
   $$
   R(k,t)\ge t\left(\frac{ct}{H(H+k\log k)}\right)^{k-2}.
   $$
3. In the smallest dimensions [two common projections](notes/lemmas/intermediate-refresh.md) work across all size classes of a band. Keep the extreme supports in each class as samples, project using the same coarse supports and apply the bounded-dimensional ordered and short-row estimates of [Davis](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/ordered/) away from the exceptional sizes. This avoids paying for repeated subdivision of every class. With $L=\log t$, the resulting bound is
   $$
   R(k,t)\ge t\left(\frac{ct}{k^2L\log L}\right)^{k-2},
   \qquad 3\le k\le\sqrt L .
   $$
   This use of external estimates is essential. The uniform dependence on $k$ is the point of the comparison.

A more precise [incident estimate](notes/lemmas/round-slow.md) holds for large powers of two $q$, $\log\sigma\le Z\le\sigma/\log\sigma$, $\log\sigma\le d\le\sigma^2$, $t\ge CqDZ$,
$$
 R(d+1,t)\ge t q^{d-1}\exp[-A(\sigma+d)/Z].
$$
At $d\asymp\sigma$, $Z=\log\sigma$ this reduces a loss of order $\sigma/\sqrt{\log\sigma}$ in the previous estimate to $O(\sigma/\log\sigma)$ at the same field.

## Long nonincident lists

For $q$ growing through powers of two, $d\to\infty$, fix $0<\beta<1/2$ and let $h_0=\max(\sigma,D/q^{1-\beta})$. The [long-list argument](notes/lemmas/round-growing.md) gives
$$
 t/(qDh_0)\to\infty\quad\Longrightarrow\quad
 R(d+2,t)\ge(1-o(1))tq^{d-1}.
$$
The stronger statement concerns the independence number at fixed length. If $Nq^{1-d}/(qDh_0)\to\infty$, its minimum over lists and its typical iid value are both $(1+o(1))Nq^{1-d}$. The lower estimate averages incidence-free choices over projective symmetries. In the other direction, sample bases inside known parent domains. Two ordered traversals keep the total cost of passing descriptions between domains small. The last scan specifies exceptional positions explicitly and applies a binomial tail to the original list for the remaining positions. At this length the description costs can be absorbed in an arbitrarily small relative slack. Choosing $N$ just below $tq^{d-1}$ gives the Ramsey consequence.

For $q^\beta\le d\le q^{1-\beta}$ and $N\ge q^{.6d}$ the same note bounds the minimum within constants depending on $\beta$ by
$$
 \max\{Nq^{1-d},\,qD[1+\log(D/(\sigma+(d\sigma-\log N)_+))]\}.
$$
This explains why the leading constant at a prescribed smaller field does not settle the optimized field choice. The [joint choice of field](notes/targets/growing-flags.md#approaching-the-construction-ceiling) and the small-row estimate give the lower envelope in [Chapter 1](comparison.md).

## Fixed ratios

Take $t/k\to r\ge1$ and fix a prime power $q$. Put $p=1-1/q$, $u=1/(-\log_q p)$. Track the number $M$ of forms avoiding the points seen so far. After a new point the new count $M'$ has variance at most $M/q$ by the projective incidence identity. The form succeeds with conditional probability $M'/q^d$. Induct on the remaining length using the majorant $\prod_{i<n}\max(q,p^iM)$, splitting off the upper tail of $M'$. The [finite product estimate](notes/lemmas/flag-ratio-profile.md) with $V=1+q+\cdots+q^d$ gives
$$
 R(k,t)\ge\frac{tq^{d-1}}{12e}
 \exp\left[-\frac1t\sum_{i<t}(\log(V/q)+i\log p)_+\right].
$$
Summing the arithmetic progression gives
$$
 \liminf k^{-1}\log_q R(k,t)\ge
 \begin{cases} r/(2u)&r\le u,\\1-u/(2r)&r\ge u.\end{cases}
$$

For $q>2$, $r>u$, the [two-end estimate](notes/lemmas/field-envelope.md) improves the second branch strictly. A regular point shrinks the form set about as predicted. Exceptional points that delay shrinkage are few. Bound their number on **every prefix**, then reverse the order, interchange points and forms and count the suffix conditional on the available set at the cut. Rank bounds on both ends control the exceptional choices left in the middle. For instance the [ternary argument](notes/lemmas/cross-suffix.md) adds $.00132$ at $r=3$. The [integrated count](notes/lemmas/round-ratios.md) adds $E/r$ for any row meeting **both** tests below. It integrates the number of early exceptions over their loss thresholds. Use the best eligible row and convert all fields to the same log base before comparing.

| $r$ at least | $u/r$ at most | $E$ |
|---|---|---|
| 3.27 | .83 | .004 |
| 3.5 | .775 | .0064 |
| 4 | .68 | .0126 |
| 5 | .55 | .020 |
| 10 | .55 | .025 |
| 100 | .55 | .036 |
| 100 | .10 | .052 |

## Nonbinary fields near the switch

At $t-uk=o(k)$ put $x=(t-uk)_+$ and
$
 M=\max\left\{0,\frac{x^2}{4u}-(u-1)k,\frac{x^2}{3u}-2(u-1)k\right\}.
$
For fixed $q>2$ the [distinct-label alteration](notes/lemmas/distinct-alteration.md) gives
$
 R(k,t)\ge(1-o(1))(t/e)p^{-t/2}q^{-M/(t-1)}.
$
First discard positions with repeated point or form labels. Then count dependent entries in a candidate witness, keeping the costs for the two ends separate. The three terms in the maximum correspond to the competing counts in the proof.

At fixed $0<\delta=r-u\le.15$ the [explicit count](notes/lemmas/explicit-prefactor.md) adds $\delta^2/(6ur)$ to the base-$q$ rate $1-u/(2r)$. The [quotient argument](notes/lemmas/pruned-flags.md) improves the multiplicative constant by pruning frequent linear relations before counting the remaining dependencies. For $q=3$ and $.15\le\delta\le3-u$, the [integrated prefix estimate](notes/lemmas/cross-suffix.md) adds $.1275\delta^2/(ur)$. These changes matter even for the choice of field. The first binary–ternary crossing of the original product rates is at $r\simeq2.81597007$, while the [iid witness calculation](notes/targets/growing-flags.md#beyond-the-full-first-moment) places its crossing near $2.8141$. These are comparisons between methods.

## Binary prefactors and the diagonal

Let $a=k-1$ and sample binary pairs with $x\cdot y=1$. On an independent subsequence the previous points admit a unique functional on their span taking value one on each. At rank $i>0$ this leaves $2^{i-1}$ possible points for a rank-preserving step. Count the rank increases separately and sum over their locations. The [exact probability](notes/lemmas/binary-ratio-prefactor.md) for $t$ specified positions is
$$
 P_t=(2^a-1)^{-t}\sum_{j=1}^a\binom{t-1}{j-1}
 2^{aj-j(j-1)/2}\prod_{i=0}^{j-1}(1-2^{i-a}).
$$
Delete a vertex from every bad set. The expected order left is at least $N-\binom NtP_t$. Optimizing near $T=((t-1)!/P_t)^{1/(t-1)}$, estimating the sum by its last terms and using Stirling gives, uniformly for $t\ge k\to\infty$,
$$
 R(k,t)\ge(1-o(1))\frac te
 2^{a-a(a-1)/(2(t-1))-H_2((a-1)/(t-1))},
$$
where $H_2$ is binary entropy in bits. At $t=k$ the exponent is $k/2-o(1)$.

For $k\le t=O(k)$ a [finer alteration](notes/lemmas/direct-binary.md) gives $R(k,t)-1\ge T(1+(\ln\ln\ln t-o(1))/t)$. Trim witnesses at both ends, keep the removed labels in the overlap count and discard the few vertices involved in short cycles or excessive degrees of the resulting hypergraph. Random greedy acceptance on the remaining locally tree-like neighborhoods gives the extra factor. This correction is relative to the exact $T$, so it should be kept separate from the entropy approximation.

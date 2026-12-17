# One logarithm for repeated incident compression

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Comparison](../targets/growing-flags.md#slow-row-refinements).

Let $L=\log(t/k)$, $k\to\infty$, $k=o(L)$. With an absolute $c>0$,
$$
 \boxed{R(k,t)\ge t\left(\frac{ct}{L(L+k\log k)}\right)^{k-2}.} \tag{1}
$$
For $k\gtrsim L/\log L$ this matches the joint ordered-list
ceiling within $e^{O(k)}$ subject to its field restriction.

Use [joint flag compression](joint-flag-compression.md) with the
same notation, $d=o(\sigma)$, $h=\lceil\log_2(2d+2)\rceil$ and
$$
 t=\lceil CqD(h+\sigma/d)\rceil,\qquad N=\lfloor t q^{d-1}e^{-Ad}\rfloor.
$$
Retain its entropy lower bound (2) assuming the event of existence
has probability at least $e^{-t}$. Start with $\Delta=D$ and halve it
while $K=\eta\Delta\ge\sigma$, at most $h$ times.

## Small domains and fixed empirical tests

Use the [reverse-heavy scan](reverse-potential.md) at each round.
It passes forms causing large reverse hit probabilities to the
next degree level. There are $O(qD)$ recorded slots and all
remaining domains have log size at most $J_*=J+O(d)$.
Use the degree labels and high and reciprocal classes as in
§2 of the joint proof.

Use [fixed empirical tests](entropy-recycling.md#fixing-low-forms-before-exposure)
in both orientations before exposing donors. Add the samples
defining the covers and the removal sets, the removal masks and
two low boundary indices per slot to the temporary history.
Their cost is $o(qD)+O(t\log(d+1))$. Only final cover samples
must be retained in the replacement message. Every empirical
removal has a domain of log size at most $J-4K$ by the product
bound there. For the other positions, low membership at every
cutoff is now determined by the history.

Let $B$ bound the expected joint deficit from $J_*$ per unrecorded
slot, summed over those slots. Since the original message costs
$qD\Delta$ and recorded values cost $\Delta$ extra per position,
subtracting the entropy lower bound for the input word gives
$$
 B=O(qD\Delta+td).
$$
The labels and masks cost $O(t\log(d+1))$. This argument uses
the sum of the conditional entropy of the unrecorded word and
the entropy of the temporary history as an upper bound on the
input entropy. It applies even though the samples depend on the
word. By subadditivity the empirical removals cost at most
$B/(4K)$ positions in expectation. Dropping them preserves the
bound on the remaining conditional deficit since their domains
are no larger than $e^{J_*}$.

## One stopping time

Use the trim thresholds and donor rules of §§2–3 of the joint
proof. At cutoff $v$ a reciprocal slot is eligible exactly when
its form lies outside the fixed union of empirical covers for
$u\le v$. Otherwise the cover already handles it. At every later
history a nonignored eligible slot has trimmed low mass at least
half. Thus joint extraction and selection of the heavier type
give a donor event of probability at least $1/8$. The same lower
bound holds for high donors. There is no ineligibility loss.

Expose the union of the donor indices at each step as in the joint
proof, stopping just before a uniform step among $T=\lceil qK\rceil$.
This costs $O(TD/K)=O(qD)$ positions including the final donors.
Total correlation initially has expectation at most $B$. Revealing
a vector drops it in expectation by at least the sum, over the
other slots, of their mutual informations with this vector.
The expected summed information at the stop is thus at most $B/T$.
The expected sum of marginal deficits stays bounded by $B$ by
the chain rule, so trimming and ignoring cost $O((t+B)/K)$.

Require conflict at most $\epsilon/q$ against each applicable
donor before conditioning. As in the joint proof, given a target
value the divergence to the vector marginal dominates the largest
such conflict probability. Hence the expected loss is
$O_\epsilon(qB/T)=O_\epsilon(B/K)$. Take $\epsilon$ so small
that $8\epsilon\le10^{-12}$. This is sufficient for §4 of the
joint proof with a single stop. It avoids any need to combine
tests from different times.

## Validating and summing

Use the batches and message of §§4–5 of the joint proof with
the fixed empirical covers replacing the high-rate mixture
covers. For clarity, the reverse rate bound still applies.
For a low form $b$ at cutoff $v$ and a participating bin
$u\le v$ of original size $n_u$, at most $n_u q^{-9/10}$ of
the remaining actual points are incident with $b$. This is
deterministic for every word compatible with the history.
Thus even after conditioning on the chosen history and drawing
a fresh donor from any component supported on low forms, the sum
of reverse hit probabilities over those targets is at most this
bound in expectation. Markov at $q^{-4/5}$ loses at most
$n_u q^{-1/10}$ targets per donor use and batch. All other tests
depend only on the unchanged atom, support and conflict bounds.
In particular the inherited domains still have sizes at most $e^{v+O(K)}$,
and the reciprocal tests operate at complementary endpoint scales.

The replacement message size is $O(qDK)$ and the domain size
$e^{J+O(K)}$, so choose $\eta$ sufficiently small for halving.
The expected losses per round are
$$
 O_{\eta,\epsilon}(qD+td/K)+o(t/h).
$$
Summing over geometric scales gives $O_{\eta,\epsilon}(qDh+td/\sigma)+o(t)$.
Since $d=o(\sigma)$, a large enough $C$ leaves expected length
at least $t/2$. At termination $\Delta<\sigma/\eta$. The last
message and the final scan cost $O_\eta(qD\sigma+td)=O_\eta(td)$
beyond $J$ per retained position summed over the word. This
contradicts the entropy lower bound for sufficiently large $A$.

Finally take $d=k-1$ and a power of two within a factor two of a
small constant times $t/[L(L+k\log k)]$ in the requested parameters.
Then $\sigma\sim L$ and the constructed threshold is a fixed fraction
of the requested one, proving (1).

# Entropy of selected positions and fixed empirical tests

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. This note supplies the
single-round estimates for mixing validation batches over several
stopping times in [joint flag compression](joint-flag-compression.md).
The [single-stop proof](single-log-incident.md) uses only the
fixed empirical tests below. It controls the remaining deficit with
the reverse scan. All logarithms are natural.

Use that note's notation, including the entropy inequality
$$
 H(F)\ge (J+Ad)\mathbb E|F|-3t \tag{1}
$$
for **every** random subword of the initially selected consistent word.
Suppose $t=O(q\,\mathrm{poly}(D))$, $d=o(\sigma)$ and
$K=\eta\Delta\ge\sigma$ with $\eta$ fixed and small. Take
$\kappa=K$ in its temporary scan. There are $O_\eta(qD)$ recorded
expensive slots. The cheap domains have size at most $e^{J+K}$
eventually, since the count is $O(2^d e^J+e^{J+K-\sigma})$ up to
polynomial factors in $d$. Use the same degree labels and threshold
$M$ for high slots. The estimates below cost in expectation
$$
 O_{\eta,C_0}\big(qD+t\log(d+1)/K\big) \tag{2}
$$
positions per round. Constants may also depend on the fixed trimming
and test constants. We never pay $K$ nats on all untouched cheap slots.

## Fixing low forms before exposure

Work in each reciprocal bin and in each orientation independently on
the same cheap word. In one orientation write $u$ for its form scale
(in the reversed orientation this denotes $D-u_{\rm original}$).
At each slot the support of the form has size at most
$e^{u+(M+2)K}$ by the degree labels and reciprocity. We construct
a public set $H_u$ of forms of size at most $e^{u+(M+60)K}$
and temporarily remove some slots. For every form outside $H_u$,
its empirical hit rate on the remaining points of the bin is below
$\theta=q^{-9/10}$. Use the empty set for an empty list.

Let $Y$ be the forms hitting the current list at rate at least
$\theta/4$. If $|Y|\le e^{u+(M+60)K}$, use
$O(D/\theta)$ draws with replacement from the list to define
$H_u$ by empirical rate at least $\theta/2$. There exists a sample
including all forms of true rate at least $\theta$ and excluding
all below $\theta/4$, by Chernoff and a union bound over all forms.
Fix one deterministically and send the sample values. This ends the bin.

Otherwise, for each point $x$ put $f(x)=\Pr_{y\in Y}(x\perp y)$.
Its list average is at least $\theta/4$. By splitting values at
least $\theta/8$ into $O(D)$ dyadic intervals, some lower endpoint
$z\ge\theta/8$ has a fraction $\alpha$ of the list with
$f(x)\ge z$ satisfying $\alpha z\gg\theta/D$. Sample
$O(D/z)$ forms from $Y$ so that the set $X$ of points of empirical
rate at least $z/2$ contains every such point and contains only
points with $f(x)\ge z/4$. The same simultaneous sampling proof
applies. By [incidence variance](incident-law-compression.md#1-covariance-and-the-last-scan),
since $qz$ tends to infinity,
$$
 |X|=O(q^{d-1}/(|Y|z^2))\le e^{D-u-(M+60)K}
$$
eventually. Remove all occurrences in $X$ and repeat. If $m$ slots
were removed at this step from a list of length $n$, then
$1/z=O(Dm/(n\theta))$. Summing $m/n$ over the decreases of a list
costs at most $1+\log t$. Thus **all** sample values, thresholds
and delimiters, even over both orientations and all bins, cost
$q^{9/10}\,\mathrm{poly}(D)=o(qD)$ nats. Only the final sets
$H_u$ need be transmitted in the replacement message, via their
samples. The removal samples are temporary history.

Drop the union of the two orientations' removals. A removed value
can be encoded in $J-4K$ nats or less (up to rounding), given the
history and a mask specifying its orientation. Indeed the union of
all $X$ in its bin has at most $t\le e^{2K}$ times the size bound
above. Multiplying by that slot's opposite support gives at most
$e^{D-56K}$ possibilities, even without using incidence. The cost
of the removals in positions follows by applying (1) in the next section.

For a cutoff $v$, use $\bigcup_{u\le v}H_u$ as its high-form
cover and call the complement low. The union size is $e^{v+O_M(K)}$
or less. Record the low segment of the nested cutoffs for the
realized form at every surviving reciprocal slot in each
orientation, costing $O(t\log(d+1))$ nats in temporary history.
Consequently at **every** later history, a nonignored slot low at
a given cutoff has conditional trimmed low mass at least $1/2$.
All others not low there already use the public cover. There is no
loss from a small positive eligibility probability.

To see why the empirical test suffices for the reverse hit estimate,
let $n_u$ be the cheap bin size before the two removal procedures.
For any word compatible with the history, every low form $b$ at
$v\ge u$ satisfies
$$
 \sum_{i\text{ still present in bin }u}1_{x_i\perp b}\le n_u\theta .
$$
Additional removals only reduce this sum. Given the history, integrate
over the target word and **independently** over any donor law supported
on low forms there. Thus $\sum_i\mathbb E r(x_i)\le n_u\theta$,
where $r(x)=\Pr_b(x\perp b)$. No assumption of conditional independence
among actual word slots is needed. The same bound averaged over a
random batch component holds when its mixture is supported on low
forms. Markov gives the required $n_u q^{-1/10}$ bound for $r>q^{-4/5}$
per donor and participating bin, including any subset of those targets.

## Charging the selected subword

Starting with this temporary history, take $T=\lceil C_0 qK\rceil$
adaptive exposure steps, each revealing $O(D/K)$ unexposed donor
positions. Let $\mathcal H_j$ be the history just before step $j$,
with $0\le j<T$, and $\mathcal H_T$ the terminal history. Choices
are deterministic given the current history. Write $p_{ij}(a)$
for the conditional probability that slot $i$ equals flag $a$.
Take the subword consisting of

1. the expensive scan slots and all donors exposed,
2. the empirical removals, and
3. all unexposed surviving slots with realized
   $p_{iT}(F_i)>e^{-J+3K}$.

The old message, masks, degree labels, empirical samples and low
labels have total cost $O(qD\Delta+t\log(d+1))$. The first group
costs at most $J+\Delta$ per slot using the old common domain.
There are $O_{\eta,C_0}(qD)$ such slots. Decode the exposures
in order by the deterministic selection rule, so no time label
per slot is necessary. The other groups cost at most $J-3K$ each
by the removal estimate and the cardinality of the terminal
heavy-atom list. All conditional laws used to decode the lists
are determined by the history. The extra masks to interleave the
groups cost $O(t)$ even at random lengths. Applying (1) to this
subword cancels $J$ on precisely its positions and proves (2)
for the expected total size of groups 2 and 3.

## Likelihood along the entire trajectory

Let $Z_j$ be the donor vector at step $j$. For a target value $a$
let $c_{ij}(a)$ be the probability under the vector marginal at
$\mathcal H_j$ of **any** conflict with $a$ in the correct time
order. Stop this calculation for slot $i$ just before its own
exposure, if any. Conditional on $\mathcal H_j,F_i=a$, Bayes gives
$$
 \mathbb E\left[\frac{p_{ij}(a)}{p_{i,j+1}(a)}
           \ \middle|\ \mathcal H_j,F_i=a\right]
 =\sum_{z:\Pr(Z_j=z\mid\mathcal H_j,F_i=a)>0}
       \Pr(Z_j=z\mid\mathcal H_j)
 \le 1-c_{ij}(a).
$$
The support restriction uses consistency. Multiplying the ratios
with factors $e^{c_{ij}(a)}$ therefore yields a nonnegative
supermartingale starting at one, frozen upon stopping.

First apply the inverse ratio estimate without the exponential
factors, starting at the first time the actual posterior exceeds
$e^{-J+4K}$. This is a stopping time given the target value.
Except with probability $e^{-K}$, a crossing at a never-exposed
slot implies terminal probability above $e^{-J+3K}$, by conditional
Markov at that time. Thus all slots ever realizing a heavy joint
atom, including any later exposed, cost (2) in expectation.

Use the endpoint trims of §2 of the joint note. Beyond joint heavy
atoms the extra conditional probability is $O(e^{-2K})$ per step.
Indeed at a high slot each heavy endpoint set gives at most
$e^{J-6K+O(1)}$ flags by partner counts. At a reciprocal slot the
product of a heavy endpoint count and the opposite support size is
at most $e^{D-20K}$, so mixing gives $O(e^{J-10K})$ flags.
Multiply by $e^{-J+4K}$ in each case. Hence the union over $T$
steps is negligible within (2). At the first time a slot is ignored
the conditional chance of actual trimming exceeds half. This time
is measurable from the history alone, so the expected number ever
ignored is at most twice the expected number ever actually trimmed.
No crossing or ignoring times are encoded.

For a slot never exposed, except with probability at most $e^{-K}$,
the exponential supermartingale gives
$$
 \sum_{j<T} c_{ij}(F_i)
 \le \log\frac{p_{iT}(F_i)}{p_{i0}(F_i)}+K .
$$
The initial atom is at least $e^{-J-2K}$ except with probability
$e^{-K}$ by the cheap support bound, and the terminal atom is at
most $e^{-J+3K}$ after the selected-subword exclusions. Thus the
sum is at most $6K$. At most $6qK/\epsilon$ steps have any
individual ordered donor conflict probability above $\epsilon/q$.
Take $C_0\ge 6000/\epsilon$.

Consequently outside (2) positions in expectation, each target on
the realized trajectory is trimmed-in and nonignored throughout
and satisfies all donor conflict bounds at a fraction at least
$.999$ of the steps. The fixed low labels permit all donor events
to have constant original mass. The estimate is simultaneous over
all cutoffs. Independent uniform draws of step indices with replacement
after the trajectory is fixed can therefore supply independent batches
for this target. Rare component exceptions involving target laws
can still be charged by their unconditional expectations per draw.
Across geometrically decreasing $K\ge\sigma$, (2) sums to
$O_{\eta,C_0}(qD h+t\log(d+1)/\sigma)$.

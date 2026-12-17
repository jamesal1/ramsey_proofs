# One less logarithm for growing incident rows

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. [Regime table](../targets/growing-flags.md#slow-row-refinements).
Write $Y_t=\log\log t$. For $3\le k\le\sqrt{\log t}$,
$$
 \boxed{R(k,t)\ge t\left(\frac{t}{C B_t\log t}\right)^{k-2},
 \qquad B_t=k^2 Y_t+k Y_t^2.}                                  \tag{1}
$$
This saves a factor $Y_t$ in the divisor over [thin scales](thin-scales.md).
The gain over [single-log compression](single-log-incident.md)
diverges for $k\to\infty$, $k=o(\sqrt{\log t/Y_t})$.

Use thin scales with the changes below. SI, PC, BP refer to
[incident geometry](slow-incident-geometry.md),
[projection costs](slow-projection-cost.md) and
[small domains](balanced-projections.md). Combine the
[shorter leaf test](drop-path.md), using the external geometry
and moment arguments there, with the
[dimension-free open-band exclusion](cheap-blocks.md#a-dimension-free-alternative).
The latter permits an extra factor $d$ of precision in each open
hit rate, enough to condition on rare donors at the coarse levels.

## Scales and exposure

For prime $q$ set $\sigma=\log q$, $Y=\log\sigma$,
$2\le d\le\sqrt\sigma$, $H=(d+1)\sigma$, $J=d\sigma$. Take any
$w\to\infty$ with $w\le\log Y$ and put
$$
 \kappa=(d^2Y+dY^2)w^{20},\quad n_*=\lceil q\sigma\kappa\rceil,
 \quad N=\lfloor n_*q^{d-1}e^{-Ad}\rfloor.
$$
Use SI's ordered graph on $N$ independent incident flags. Suppose
the probability of a consistent word of length $n_*$ is at least
$e^{-n_*}$. Select one conditional on existence. SI gives
$H(F)\ge(J+Ad)\mathbb E|F|-3n_*$ for any further random subword
$F$, where $H(F)$ denotes entropy.

As in thin scales use the two cumulative scans and encode the
first scan's expensive subword with the [reverse scan](reverse-potential.md).
Take a deterministic upper bound $D$ on
$d+\Lambda/n_*+d^2\Delta/\kappa$ where $\Lambda$ is the current
message cost and $\Delta$ the excess of its per-slot log domain
over $J$. Use $\Delta=\sigma$ for this accounting in the initial
round by the expensive-subword argument, so $D_0=d+d^2\sigma/\kappa$.
The scan upper bound is $J\mathbb E|F|+O(n_*D)$ and the expected
joint deficit for exposure is $O(n_*D)$. Set
$$
 K=C_0YD,\quad K_{\max}=\sigma/w^{12},\quad
 P(K')=K'w,\quad \tau=w^{-2},\quad
 T_0=\lceil qKd/\tau\rceil,\quad M=4T_0 .
$$
We check $K\le K_{\max}$ below.

Run SI's coupled exposure. In **open** bands trim at incidence
$\tau/(qd)$ into the relevant good marginal. Given a good first
endpoint, select the later representative maximizing this incidence,
as in SI. On a good hit the conditional product conflict probability
is bounded below by an absolute constant by the dimension-free
exclusion. Its hypotheses hold since $K=o(\sigma)$, $d\le\sqrt\sigma$
and the endpoint thresholds are unchanged. Integrating and reversing
gives open trimming loss $O(qd I_v/\tau)$ at slot $v$, where $I_v$
is the vector information of SI. In integer and high bands keep
the earlier conflict tests at $\tau/(qd)$, and require usable
representatives to have $qI_i\le\tau/d$ and retained probability
at least $.9$ in both passes. These tests have the same cost.
Thus all trims and unusable blocks together lose $O(n_*D/K)$
in expectation. For integer colors we still use the original
$\Omega(1/d)$ conflict estimate of shorter blocks.

## Conditioning on low forms

Use the [shared-domain tree](hybrid-slow-rows.md) and the mesh
$K_i=\min((3/2)^i K,K_{\max})$ at depth $i$. Put $Z=1+\log d$.
For $d$ below an absolute $d_0$ use the full spaces as in thin
scales. Otherwise take $\delta=c/Z$ for small fixed $c$, and set
$a_0=\tau$. Keep the low-form mixture cutoff $q^{-9/10}$.
At each node mark the last representative of each open grid
interval of length $K_i$. Choose the earliest unmarked donor
per band having retained mass at least $\delta$ on low forms
inside both inherited domains. Condition on this event to give
the donor law $D_j$. Let $u_j$ be its original form label.

For an open donor the marked later representative in the same
grid interval has at least $.95$ of its retained law inside
both domains by induction. Its form atom bound gives at least
$\lceil e^{u_j-8K_i}\rceil$ distinct forms there. Every such
form $y$ satisfies
$$
 p_j(y)=\Pr_{D_j}(a\perp y)\le \frac{\tau}{.9 q d\delta}
 <\frac{a_0}q,
$$
where $a$ is the donor point. This uses the stronger open trim
before conditioning, and $d_0$ large. Thus the open donor is
sparse directly, even if $Y\tau$ is large. In integer bands keep
the sparse cutoff $\lceil e^{u_j-40K}\rceil$ as before.

For the earliest sparse donor use the indicated forms as opposite
set. Sample points independently with probabilities equal to
their $D_j$ masses times $e^{H-u_j-7K}$. These are at most one
since $1/\delta=o(e^K)$ and the original point atom is at most
$O(e^{u_j-H+6K})$. The mean size is at least $q e^{3K}$ and
$\tau e^{3K}\gg d\sigma$. Hence a realization has size within
a factor two of the mean and hit rate at most $4\tau/q$ on
every form with $p_j<a_0/q$. Its product with the opposite set
has log size at least $H-O(K_i)$. Apply the shorter leaf test
through BP at $K_i$ to get the form cap. Only the pointwise
error $\sigma^{-100}$ on those forms is used. No coverage loss
of order $\tau$ is accumulated along the shared-domain tree.

All other tests of thin scales are unchanged. In particular,
the mass at $p_j\ge a_0/q$ with mutual rate below $a_0/(2q)$
is $O(Z/(cd))$ by the information test. Raw mutual rows use
$O(q(d+Y)/\tau)$ samples. Together with the high-rate and
nonsparse tests this leaves additional uncovered mass at most
$O(c/Z+Z/(cd)+Y^{-2})$ per node, by integration of pointwise
errors and Markov as there. Summing over $O(Z)$ ancestors gives
less than $.005$ by choosing $c$ small and $d_0$ large. This
proves the coverage induction in both orientations and gives the
fine roots log gaps $O(\sigma)$.

## Costs and conclusion

The coarse geometric cost at depth $i$ is
$O(qP(K_i)\sigma d^2/2^i)$ by BP (2). Its sum is
$O(qP(K)\sigma d^2)$. The fine tests have relative incidence
$O(\tau)$ by the open trim and the integer color bound $O(qdI_j)$.
BP (1) and full-space revalidation cost
$O(qP(K)d\sigma Y+qd^2\sigma K)$ as in thin scales. The new
domains have $\Delta'=O(K)$ and the new message including all
raw tests satisfies
$$
 \frac{\Lambda'}{n_*}
 =O\left(d+\frac{Kw(d^2+dY)+d^2(d+Y)Z/\tau}{\kappa}\right)
 =O(d)+O(C_0D/w^{19}).
$$
Indeed $(d+Y)Z/(Y+Y^2/d)=dZ/Y=O(d)$. This also absorbs
$d^2\Delta'/\kappa$. Thus take $D'=C_4d+D/2$ for an absolute
$C_4$ and stop at $D\le4C_4d$. Over $O(Y)$ rounds,
$$
 \sum K=O(C_0Y(D_0+dY))=O(C_0(dY^2+\sigma/w^{20}))
 =o(K_{\max}).
$$
This checks the scale range. The fraction lost per round to marked,
selected, endpoint and incomplete blocks is, by the same mesh sum,
$$
 O\left(\frac{d^2}{\kappa\tau}(1+Z K/K_{\max})\right)
 =O\left(\frac{1+Z K/K_{\max}}{Yw^{18}}\right).
$$
It sums to $o(1)$, as do the scan deletions and the polynomial
union bounds on pointwise errors. Exposure and trimming together
cost $O(1/C_0)$ in total fraction. Fix $C_0$ large so the final
expected length is at least $n_*/2$. The last scan contradicts
the subword entropy lower bound for large fixed $A$.

Finally take $d=k-1$ and a prime between
$t/(4B_t w^{20}\log t)$ and $t/(2B_t w^{20}\log t)$, with
$w\to\infty$ arbitrarily slowly below $\tfrac12\log Y_t$.
Then $\sigma=\log t-O(Y_t)$, $d\le\sqrt\sigma$ by the unit
slack, and $n_*\asymp t$, $n_*\le t$. Clique exclusion gives
(1) with the additional $w^{20}$ in the divisor. If the normalized
required divisor $(t^{k-1}/R(k,t))^{1/(k-2)}/(B_t\log t)$
were unbounded, pass to a divergent subsequence and choose
$w^{20}$ little-oh of that quantity. This contradiction gives
the absolute constant in (1).

# Charging the two projections to the side sizes

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Growing flags](../targets/growing-flags.md).
Mathematical draft. Natural logarithms.

This strengthens the [slow incident argument](slow-incident-geometry.md),
abbreviated below as SI. It uses the same
[fixed-dimensional input](sparse-pair-input.md), including its external
geometry and moment arguments. We retain its growing batch count
and its stated range of validity.

Put $Y=\log\sigma$, $\sigma=\log q$ and
$$
 B(d,Y)=d^4 Y^6+d^3 Y^{15}.
$$
For primes $q$ sufficiently large and $2\le d\le\sigma^{1/4}$,
the SI graph on $N=\lfloor q^d\sigma\rfloor$ independent uniform
incident flags satisfies
$$
 \Pr(\alpha\ge n_*)<e^{-n_*},\qquad
 n_*=\lceil q\sigma B(d,Y)\rceil .
$$
Thus, with $B_t=B(k,\log\log t)$, uniformly for
$3\le k\le(\log t)^{1/4}$,
$$
 \boxed{R(k,t)\ge\frac{t}{C B_t}
       \left(\frac{t}{C B_t\log t}\right)^{k-2}.} \tag{1}
$$
Indeed take $d=k-1$ and a prime between $t/(4 B_t\log t)$ and
$t/(2 B_t\log t)$. The loss $O(\log\log t)$ in $\sigma$
reduces its fourth root by $o(1)$, so the unit slack suffices.
Then $n_*\le t$ and the clique bound of SI applies. Here
$B_t=o(\log t)$ for $k=o((\log t)^{1/4}/(\log\log t)^{3/2})$.
For bounded $k$ stronger fixed-row results are available.

## 1. The projection tree

Use SI §1 with
$$
 Y^3\le K\le C\sigma Y^{-13},\qquad P=K Y^3,\qquad
 \frac{e(S,T)}{|S||T|}\le C Y^{-4}/q.
$$
Retain the product lower bound $q^{d+1}e^{-CK}$. The two caps and
pointwise guarantees there cost
$$
 O\big(qP d^2(x+y+Y)\big) \tag{2}
$$
nats, with the same failure bound. Here $x,y$ are the two log domain
gaps. Halve the larger side's **log size** in each of the two
calls, tracking both sizes through any side exchanges.

At a node of dimension $j\ge6$, write
$s=\log_q|S|\le z=\log_q|T|$. Mixing and the product hypothesis
give $s+z=j+1+O(K/\sigma)$. Use the center dimension
$$
 m=\left\lfloor (z-1)/2-1/8\right\rfloor.
$$
It is at least one, since $z\ge3.5-o(1)$, and less than $j/2$
since $|T|\le Q_j$. Even after the first lift to $A_1$ of size
$O(q^{m+j+1}/|T|)$, the fresh center's expected fractional loss
by the singleton test on $S\cap A_1$ is at most
$$
 O(q^{m-j-1}+|A_1|q^{m-j})=O(q^{-1/4}).
$$
For the first projection use $|S|\le O(q^{j+1}/|T|)$ in the same
calculation. The expected cut sizes on the second side are at
least $(1-o(1))q^{z-m}$ for both the hidden set and its domain.

Set $\epsilon=1/Y$. In both projections require cut relative errors
and lost fractions at most $\epsilon$, and the new incidence count
at most $(1+\epsilon)q^{-m}e(S,T)$, measured against the original
sets at this node. The covariance and expectation bounds of SI give
failure $o(\epsilon)$ for all but the incidence test, which succeeds
with probability $\Omega(\epsilon)$ by Markov, also for zero
incidences. Thus these centers exist, the second chosen after
decoding $A_1$.

At every return require coverage $1-\epsilon$ of each hidden set.
The two final validations of SI give this improvement. Starting
with $.9$ coverage, the expected fraction lost in the opposite set
is $O(Y^{-4})$ by the hit threshold, hence the stronger coverage
condition still has probability $1-o(1)$. The cap-size and
pointwise estimates are unchanged. At a leaf use the original $.99$
cap from the fixed input with its parameter $W=Y$ and then validate
anew. Thus the first lift covers $1-O(\epsilon)$, and the second
call on singleton fibers still starts with $1-O(\epsilon)$ of
the parent's hidden first set. Its lift suffices for validation.

Let $f(u)=\max(1,u-4)$. Each child has first log size at most $s$
and second log size at most $z-m+o(1)\le z/2+1.7$. For $j\ge12$
we have $z\ge6$, so $f(z/2+1.7)\le f(z)/2$. Therefore the sum
of $f(s)f(z)$ over the two children is at most the parent's value.
The tree stopped below dimension twelve has $O(d^2)$ leaves,
since each costs at least one and the root value is $O(d^2)$.
Each continuation is bounded in size. The depth is
$O(1+\log d)=O(Y)$ by the same halving on each path. These bounds
hold also for every partial tree. Consequently the relative
incidence grows along each path by at most
$(1+O(\epsilon))^{O(Y)}=O(1)$, the product deficit increases by
$O(1)$ and the domain gaps by $O(1)$, justifying the estimates
throughout. Equivalently cap the recursion at
$2\log_2(d+2)+12$ steps, which the potential bound never exceeds.
The leaves qualify for the fixed input. Summing the validation,
leaf and center costs as in SI proves (2).

## 2. A cumulative scan and the exposure scales

Write $\kappa=B(d,Y)$. Keep SI §2, including its entropy lower
bound (4), with the following changes. At current rank $r$ test
popularity and poverty on **all** $U_r$ of rank at most $r$ with
the original thresholds. Update on expensive positions only.
A failure of both tests raises the ranks of at least
$|U_r|/(16q)$ members of $U_r$. The potential
$\sum_{i=0}^d\log(1+|U_i|)$ drops by at least $1/(32q)$,
as in the [unweighted cutoff check](weighted-incident-ranks.md).
Both scans together therefore cost $O(q\sigma d^2)$ expensive
positions. The popularity count uses at most $2q^{r-1}$ points
per stored span for $r\ge1$ and is zero at rank zero. Poverty
gives $O(q^{d+1}/|U_r|)$ first points and at most $|U_r|$
second points. The same $J=d\sigma+O(1)$ and reciprocal domain
bounds hold with $|U_r|$ replacing the largest level size. The
temporary masks cost $(2\log d+O(1))n_*$, so SI (5) becomes
$$
 H(F)\le d\sigma\,\mathbb E n+(2\log d+O(1))n_*+
 \Lambda+O(q\sigma d^2\Delta). \tag{3}
$$

Use the parameters
$$
 D=1+\log d+\Lambda/n_*+d^2\Delta/\kappa,\qquad
 K=Y^3+DY^2,\qquad
 T_0=\lceil qK d^2 Y^4\rceil,\qquad M=4T_0 .
$$
Deterministic upper bounds for $D$ suffice. Initially $\Delta=d\sigma$
and $\Lambda=0$, so $K=O(Y^3+\sigma Y^{-13})$.
The update proved below keeps this range. Also $n_*/M\le\sigma^3$.
Use the reciprocal classes, the coupled passes, good endpoints,
cores with $\rho=.01/(d+1)$ and conflict tests of SI. Group
the high classes by **forward rank $r$ alone**. Indeed every
donor in such a group has $r'\ge d+2-r$ as required for the
variance exception, and the target second endpoint and donor
second endpoint counts use only $r$. Use the actual $r'$ at each
slot for trimming, available from the temporary masks.
The expected joint deficit is $O(n_*D)$ by (3). Make the following
substitutions in the tests.

* In open bands use the incidence cutoff $Y^{-4}/q$.
  The loss bound is $O(qd^2Y^4 I_v)$.
* In integer and high classes use individual and averaged conflict
  cutoffs $1/(qd^2Y^4)$. These are $o(\rho^2/q)$.
  The loss bound is again $O(qd^2Y^4 I_v)$.
* Require $qI_i\le d^{-2}Y^{-4}$ for a usable representative in
  each pass, along with the original $.9$ retained probability.

The exposure bounds in SI now charge $O(n_*D/K)=O(n_*/Y^2)$
for trimming and unusable blocks together. This uses the factor
$1/M$ on the representative sum before charging a whole block.
The expensive positions also fit this allowance.

## 3. Decoding and the new budget

In open bands the sampled supports satisfy the relative incidence
bound $O(Y^{-4})$. Indeed $e^{3K}Y^{-4}\gg d\sigma$ for the
simultaneous Chernoff estimate. The suffix maxima, binning and
bisection of SI §3 apply unchanged. In the middle integer bands
the two colored marginals have incidence probability
$O(I_i/\rho^2)=O(Y^{-4}/q)$, so the same sampling and (2) apply.
All uses of the integer rectangle argument and high-class
complementarity require only $o(\rho^2/q)$ for the conflict cutoff.
The open and integer costs, including extreme integer tests and
rectangle bases, total
$$
 O\big(qP d^2(d^2\sigma+d\sigma Y)+q d^3\sigma+q d\sigma K\big).
 \tag{4}
$$
There are $O(d\sigma/K+d)$ calls. The original $\sigma^{-100}$
pointwise errors still pay for the bisections.

For high classes use rows of length $h=\lceil C_0q(d+Y)\rceil$.
To check the first row fix an indicated target and its true
$r$-space $L$. Every intersection with a different $r$-space
lies in a hyperplane of **this fixed** $L$. There are at most
$2q^{r-1}$ such hyperplanes and each has donor second mass
$O(e^K/q^2)$. Hence the probability that any proper intersection
contains $.1h/q$ sampled second points is at most
$$
 2q^{r-1}(C e^K/q)^{.1h/q}=o(q^{-1})
$$
for sufficiently large absolute $C_0$. Together with the hit
counts in SI this identifies $L$ except with probability
$O(\sigma^{-10})$ by increasing $C_0$. Only an expected loss of
targets is charged. The second-row dyadic sum in the rich-space
count converges uniformly since $.1h/q\ge 2(d+1)$.
Thus the new domain excess is $O(dK)$ and the high-class cost
is $O(q\sigma d^2(d+Y))$.

The incomplete and endpoint blocks cost a fraction at most
$$
 O\left(\frac{M(d+d\sigma/K)}{q\sigma\kappa}\right)
 =O(d^3Y^4/\kappa)=O(Y^{-11}).
$$
All other expected losses fit $O(n_*/Y^2)$, including high-class
variance exceptions summed before representative selection.
As in SI §4, fix new randomness by averaging. Transmit only the
new tests, block metadata and a mask with $O(d)$ choices per
old slot. In (4) the main term per initial slot is
$$
 O\left(\frac{(Y^6+DY^5)(d^4+d^3Y)}{\kappa}\right)
 =O(1+D/Y).
$$
The other terms, including the high rows, cost $O(1+D/Y)$ as
well. Thus
$$
 \Lambda'/n_*\le \log d+O(1+D/Y),\qquad
 d^2\Delta'/\kappa=O(d^3K/\kappa)=O(1+D/Y).
$$
In particular $D'\le 2\log d+C_1+C_1 D/Y$, which preserves
the asserted range and reaches $O(1+\log d)$ in $O(Y)$ steps.
Take one more compression there, so the two displayed error
terms are $O(1)$. The expected remaining length is at least
$(1-O(1/Y))n_*$. Now (3) allows at most
$(3\log d+O(1))n_*$ nats above $d\sigma\,\mathbb E n$.
By convexity SI (4) requires at least
$(\log\kappa-O(1))n_*$ since $\log\kappa=O(Y)$.
As $\log\kappa\ge3\log d+15\log Y$, this is impossible.

## 4. A sufficient condition for cubic cost

The [shared domain argument](hybrid-slow-rows.md) supplies the
following sufficient condition for removing the fourth power.
Take $d\le\sigma^{1/3}$ and $\kappa=d^3Y^{15}$. Suppose that in
each refresh, for the two extremal calls at the root of each open
band and the single call in each middle integer band, one can supply
domains covering at least $.9$ of the respective hidden supports,
with log gaps $O(\sigma Y)$ each. Allow total additional cost
$O(n_*(1+D/Y))$ nats and additional expected loss $O(n_*/Y^2)$
positions. Assume the domains and supports are fixed before fresh
projection and validation tables. No target coverage by these
initial domains is required. Under these hypotheses the proof gives
(1) with $B_t=k^3(\log\log t)^{15}$ through $k\le(\log t)^{1/3}$.

Indeed, restrict the root supports to those domains, which costs
only constant factors in the incidence and product hypotheses.
After (2) validate anew from the resulting caps, **into the full
spaces** at the roots, using the original supports intersected
with their caps as sampling sets. These intersections have at
least $.8$ coverage and the cap-to-support size ratios are
$e^{O(K)}$. SI validation works with $.8$ in place of $.9$
by adjusting the absolute pointwise threshold, at total extra
cost $O(q d^2\sigma K)$ over all roots. Use only these fresh
full-space caps on targets and pass them to the children.
This restores pointwise guarantees for targets even outside
the supplied domains. The main term in (4) now becomes
$O(qP d^3\sigma Y)$, which divided by $n_*$ is $O(1+D/Y)$.
All other estimates hold as written, since $K$ still starts
at $O(Y^3+\sigma Y^{-13})$, $n_*/M\le\sigma^3$ and
$\log d=O(Y)$. The final entropy contradiction uses only
$\log\kappa\ge3\log d+15\log Y$.

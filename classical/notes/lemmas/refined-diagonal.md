# Refining the diagonal argument

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

16 December 2026. Mathematical draft. Proof flow · [Two-set lemma and notation](fixed-ratio-hybrid.md).

## Result

The [uniform proof](uniform-diagonal.md) uses the separate symmetric contraction and improves both numerical constants below. This page records the refinement of the original table method.

For some constant $C$, the integer replay
gives
$$
 R(n,n)\le C\exp(1.2336702300\,n),\qquad
 \boxed{R(n,n)\le 3.43381^n\quad\text{for all sufficiently large } n.}
$$
The lower bound on $\log(3.43381)$ rounded down in units of $10^{-10}$
is at least $12336704318$, strictly above $12336702300$. This absorbs
the multiplicative constant eventually. No effective starting order is claimed.
The preceding 600-cell calculation gave exponent $1.2337523170$.
The drop in log rate is $0.0000820870$ per target vertex.

The same calculation proves uniformly for $t\ge k$ as $k\to\infty$
$$
 R(t,k)\le \binom{t+k-2}{k-1}\exp(-0.15245k+O(\log k)).
$$
Indeed on $1/100\le\rho=k/t\le1$ the minimum certified gain per smaller
target is at least $0.15245625$, with limiting cell
$[1196/1200,1197/1200]$. Use concavity of the binomial rate between
cell endpoints and the [sparse argument](fixed-ratio-hybrid.md#a-uniform-consequence)
below $1/100$.

## Proof by restricting earlier bounds

Use the density lemma and preliminary choices of the
[tilted argument](fixed-ratio-hybrid.md#the-rate-calculation), which builds on
[Chen, Fan and Wang](https://arxiv.org/abs/2612.04894). The change is in
how the earlier estimates are used. In the starting table, divide each
cell below one in half and use the corresponding reciprocal cells above one.
For a previously certified density chord with endpoints $(s,a),(t,b)$
and threshold $d$, any closed subcell $[u,v]\subseteq[s,t]$ inherits
the endpoint bounds
$$
 a+(b-a)\frac{u-s}{t-s},\qquad a+(b-a)\frac{v-s}{t-s}.
$$
This holds at every threshold $d'\ge d$. In particular the interpolation
above one must use the actual reciprocal ratios. The unconditional
bounds are inherited by restricting below one and then reversing colors.
New cells closer to zero use binomial tangents. These observations justify
the starting bounds and all earlier density references in the refinement.

At each new stage build density bounds by (4) or (5) in the earlier
argument. Use only the previous unconditional table for the support and
only available density references for preliminary steps. Combine the
complementary thresholds by (6) there. The integer verifier rounds
each inherited endpoint and every new upper estimate upward.
The additional certificate has 246,918 tilted estimates, 19,442,843
preliminary intervals and 3,133 complementary splits.

| Additional stage | Checked upper exponent at the diagonal |
|---:|---:|
| 1 | 1.2336816227 |
| 2 | 1.2336739275 |
| 3 | 1.2336727584 |
| 4 | 1.2336702300 |
| 5 | 1.2336705099 |

The point bound retains stage four. All stages are valid on their own
stated intervals. The interval saving uses the better whole-cell
certificate for each cell, so there is no need to interpolate across
unrelated proofs at its endpoints.

The improvement comes from refining the intervals, thresholds and
choices of local controls. The two observations below are separate from
this finite derivation. The single-table test was less effective in a
small-grid search, and the second-set option is unnecessary here.
The replay verifies the numerical inequalities conditional on the paper
argument. Independent review and formal verification remain open.

## When preliminary steps in the second set help

Use $d,w,a,b$ from the tilted bound and fix a ratio $\rho=k/t$.
There is a symmetric option in the preliminary argument. After the
balanced cut retain only columns in $Y$ with red degree at least
$(d-\epsilon)|X|$. A constant fraction remains. First take blue choices
in $Y$ down to a remaining blue target of $\lceil\eta t\rceil$. Each
remaining column still has its original red degree into $X$. Now keep a
constant fraction of the rows with red degree at least $(d-2\epsilon)$
times the new column count. Take the preliminary blue steps in $X$ down
to $\lceil\theta t\rceil$ as before. Choose $\epsilon$ small enough for the
density threshold in the tilted lemma.

Let $D_Y,D_X$ be the two integrated costs, and include the two corresponding
peak tests from equation (5) of the previous proof. The terminal test is
$$
 \frac{a+\eta B(\eta)+D_Y+w(b\theta+D_X)}{1+w},\qquad
 B(v)=\sup_{u\ge v}\frac{G(u)-a}{u}.
$$
Indeed the second set now avoids a blue clique at the smaller target.
The two blue cliques need never be joined. Either one separately extends
a blue clique in its own surviving set. The ceiling errors in the terminal
test cost a bounded factor using the same support line, since the rounded
second target is at least $\eta t$.

There is a useful exclusion for this extra option. Include the elementary
binomial rate $E$ among the bounds defining $G$. Then
$$
 B(\rho)\le \sup_{u>0}\frac{E(u)-a}{u}
   =-\log(1-e^{-a})<-\log(1-d).
$$
The equality follows by differentiating, with maximum at $u=e^a-1$.
The last inequality uses $a>-\log d$. Since $B(\eta)\ge B(\rho)$,
the extra choices cannot improve the terminal test if their average cost
is at least $-\log(1-e^{-a})$. In particular this excludes every chain
whose density thresholds in $Y$ are all at least $d$. A useful chain
would need a cheaper average and must also pass the peak tests.
This is a comparison for the same controls and first-set path.

## Checking a proposed table by strict improvement

Here is a sufficient criterion independent of a particular search.
Use finitely many closed ratio cells, paired with reciprocal cells.
Suppose candidate bounds $G,H$ on these cells, with fixed choices of
proofs, satisfy the following conditions.

* Each density proof from (4) or (5) of the tilted argument, using the
  proposed inputs, returns a chord strictly below the proposed density
  bound at both endpoints. Preliminary references may use the proposed
  bounds. Outside the grid use established estimates.
* Each unconditional record is either established independently or at
  least the complementary maximum chord obtained from the proposed
  density bounds. Density references can also be to established bounds.

Then all the proposed bounds hold with multiplicative constants.
For the proof add $c(1+\rho)$ to every proposed rate. This is enough for
large $c$ by the elementary bound. A support for $Y$ increases the
log-order estimate by at most $c(i+k)\le c(t+k)$ for every red target
$i\le t$. Equivalently the support coefficient on a cell starting at
$l$ may increase by $c(1+1/l)$. To avoid overcharging at the right
endpoint, apply the original supporting inequality with the additional
constant $c(t+k)$ held fixed throughout each use of the two-set proof.
All preliminary peaks at ratios $z\le\rho$ increase by at most
$c(1+\rho)$. At a variable start, use the same argument on the actual
remaining chain, dropping the unused part of the first interval.
The terminal test increases by at most $c(1+\rho)/(1+w)$.
Reciprocation preserves the extra rate since
$\rho c(1+1/\rho)=c(1+\rho)$. By finiteness, the strict margins in the
first condition permit reducing $c$ by a common positive increment,
or to zero if smaller, first for density bounds and then for the
unconditional bounds. Finitely many repetitions prove the criterion.
This argument requires a uniform strict margin even at the first
preliminary reference. A numerical fixed point alone does not suffice.

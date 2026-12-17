# The binary window at every fixed ratio

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Regime comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. Logs are binary unless indicated.

Let $t/k\to r$ with $1<r<\infty$, $m=k-1$, $p=1/r$ and $p_k=m/t$.
Use iid uniform binary pairs $(x_i,y_i)$ with $x_i\cdot y_i=1$
and join $i<j$ for $x_i\cdot y_j=0$. With the
[exact prescribed probability](binary-ratio-prefactor.md#the-probability-for-a-prescribed-subsequence)
$P_t$, let $X$ count independent $t$-sets in the list and put
$$
 A=(t!/P_t)^{1/t},\qquad \mu=\binom Nt P_t .
$$

* For **every** such $r$, $\Pr(X>0)\to1$ if $\mu\to\infty$ and
  $\Pr(X>0)\to0$ if $\mu\to0$. Equivalently the threshold has
  bounded width in $t\ln(N/A)$. By the rank formula and Stirling,
  $$
  A=(1+o(1))\frac te\,2^{m-m(m+1)/(2t)-H_2(p)}.
  $$
* If $r$ is irrational and $\mu\to\theta\in(0,\infty)$ then
  $X$ converges in law to $\mathrm{Poisson}(\theta C_p^2)$,
  where $0<C_p<1$ is defined below. Thus at
  $N=\lfloor A\exp(c/t)\rfloor$ the limiting probability of
  existence is $1-\exp(-e^c C_p^2)$. There is no claim here about
  the bounded window at exact rational ties.

These are thresholds before deletion. They extend the
[near-diagonal argument](binary-clusters.md). In particular, even
though the limiting Poisson mean may be smaller than the limiting
first moment, the center changes only by a bounded amount on this
window scale.

## The rank process

A prescribed independent set is called a witness. Under its
conditional law let $R_i$ be its point rank through step $i$, $R_0=0$.
By the rank formula the end deficit $b=m-R_t$ is tight, and each
fixed $b\ge0$ has probability bounded below away from zero as $k$
grows. Indeed relative to $b=0$ its weight is
$$
 \frac{\binom{t-1}{m-1-b}}{\binom{t-1}{m-1}}
 2^{-b(b+1)/2}\prod_{h=1}^b(1-2^{-h})^{-1}.
$$
For fixed $b$ this tends to a positive constant, and the ratio
is bounded by $O(1)C_r^b2^{-b(b+1)/2}$ uniformly. After the
first forced increase, the other increases are uniformly placed
given $b$.

Given the path, take a uniform full flag $W_j$ in dimension $m$.
Conditional on the flag take a uniform functional $\gamma$ subject to being
one on the unique nonzero vector of $W_1$. Given these data draw
all variables independently as follows.

* Choose $x_i$ uniformly in $W_{R_i}$ with $\gamma(x_i)=1$,
  outside $W_{R_i-1}$ on increases.
* Choose $y_i$ uniformly in $\gamma+W_{R_i}^\perp$.

The point span after each step equals $W_{R_i}$ and every form
agrees with the common functional on its prefix. Conversely every
witness with this path determines the flag through $R_t$ and
$\gamma$ on $W_{R_t}$. The number of extensions and all sampling
denominators depend only on the path. This proves the conditional
law. The point and form atoms are at most $2^{2-R_i}$ and
$2^{R_i-m}$ respectively.

Define an infinite point process by starting with the first basis
vector and independently at each step thereafter increasing rank
with probability $p$. On an increase use the next basis vector.
Otherwise take an independent uniform odd sum of the current
basis vectors. Let $C_p$ be the probability that **every** nonempty
finite subset of positions of size $s$ has rank strictly above
$ps/2$. There is positive probability of repeating the first vector
long enough to fail, so $C_p<1$. Positivity is proved below.

The ranks of subsets of the first $B$ points in a witness and of
the last $B$ forms read backwards converge jointly to those of two
independent copies of this process, for each fixed $B$. In fact,
writing each point in the basis of rank increases gives exactly the
odd-sum rule and the forward increase indicators tend to iid
Bernoulli after the forced first step. In coordinates adapted to
the flag, the last $B$ forms are independent uniform draws on
the displayed affine spaces. Their subset ranks depend in law only
on $b$ and on the last $B$ increase indicators, because $\gamma$
is outside the largest of these nested annihilators. The draws are
independent of the point coefficients. Conditional on any fixed
$b$, the first and last indicators are asymptotically independent
by sampling without replacement, and the first limiting law does
not depend on $b$. Tightness then proves asymptotic independence.
Reversal and exchange of points and forms give the same marginal
law at both ends.

## Controlling short selections

Fix a sufficiently small constant $\tau>0$ depending only on $p$.
There is a deterministic $e_B\to0$ such that with conditional
probability at least $1-e_B-o(1)$ in a witness the following hold.

1. On any selection of at most $\tau t$ positions the points in
   the second half all increase rank in forward order, and the
   forms in the first half all increase rank in reverse order.
2. Every selection of size $s\ge \sqrt B$ has point rank and
   form rank at least $3ps/4$.
3. On any selection of fewer than $\sqrt B$ positions every point
   at index $i>B$ increases rank in forward order, and likewise
   for forms at reverse index greater than $B$.

Here rank increases are relative only to earlier members of the
selection in the indicated order. We give the details for points,
with the form assertions following by reversal. With high probability
$R_i=p_k i+O(t^{3/4})$ uniformly, by the hypergeometric tail bound
on the path and tightness of $b$. Also for fixed $\epsilon=p/16$,
except with probability tending to zero as $B\to\infty$ after $k$,
$R_i\ge(p-\epsilon)i$ for every $i\ge p\sqrt B/32$. This follows
by summing the exponential tails, first restricting to $b=o(t)$.
For clarity, for a sample of size $j$ without replacement from
a binary population of mean $a$, the moment generating function of
its sum at $v\ge0$ is bounded by $(1+a(e^v-1))^j$ by expanding the
product and bounding the probability of all ones on any subfamily
by $a$ to its size. Apply the same to zeros for the other tail.
Markov's inequality gives probability at most $2e^{-c h^2/j}$
for deviation beyond $h\le j$ with absolute $c>0$.

Choose a fixed $C$ large enough that $H_2(1/C)<p/4$ and $C>4/p$.
For $i\ge\sqrt B$, the chance $x_i$ is a sum of at most $i/C$ previous
points, conditional on flag, functional, path and previous points,
is at most
$$
 2^{2-R_i+iH_2(1/C)}.
$$
This is summably small for the indicated paths. This proves
1 and 3 if $\tau<1/(2C)$ and $B$ is sufficiently large.

For 2 it now suffices to consider sets of $s\ge\sqrt B$ positions
inside the first $\lceil Cs\rceil$ indices, allowing a shorter
ambient list. Indeed later selected points must all increase rank.
If a smaller initial part is used, pad it to size $s$ by adding
earlier indices within that interval. The rank increase from
padding is at most the number added. There are at most $(e(C+1))^s$
such sets. For a fixed set, after at least $(1-7p/8)s$ rank losses,
a further loss at its $j$th position, with ambient index $i\ge j$,
has conditional probability at most
$$
 2^{2+j-1-(1-7p/8)s-R_i}\le 2^{1-ps/16}.
$$
For $i<p\sqrt B/32$ the bound follows directly from $j\le i$ and
$R_i\ge0$. Otherwise use the path lower bound. To lose more than
$(1-3p/4)s$ ranks thus costs $2^{-\Omega_p(s^2)}$ even after
summing over the at most $2^s$ loss patterns. This proves 2.

The same estimates apply in the infinite process, revealing a new
basis vector deterministically whenever rank increases. That step
cannot cause a loss and a stall has the same point atom bound.
Condition on the first $B$ steps all being increases. The path
lower bounds then have at least their previous probability by
monotonicity, and the conditional estimates given a path above
are unchanged. For large enough $B$ there is positive probability
that 2 and 3 both hold on the point side. By the initial increases
and 3, all smaller selections are independent, proving $C_p>0$.

## A triangular matrix on thinned positions

Use $a=t^{3/4}$ in this section. For each set $I$ of $\ell$
positions keep the $j$th selected position precisely when
$\lfloor p_k j\rfloor>\lfloor p_k(j-1)\rfloor$. Write
$i_1<\cdots<i_s$ for the resulting sequence, $s=\lfloor p_k\ell\rfloor$.
With conditional probability $1-o(1)$ in a witness, **simultaneously**
over all $I$, the matrix
$$
 M_{hl}=x_{i_h}\cdot y_{i_l}-1,\qquad 1\le h,l\le s,
$$
has rank at least $s-O(a)$. Its entries on and above the diagonal
are zero. We also require the full path estimate
$|R_i-p_k i|\le 2a$, which holds with high probability.

To prove this, condition on such a path, flag and functional.
For each $l$ expose the selected points after $i_l$ in order,
modulo $W_{R_{i_l}}$. At $i_h$ with $h>l$ the number of previous
draws there is $h-l-1\le p_k(i_h-i_l)$ by thinning. If $b$ of
these were dependent in the quotient, the probability of another
loss is at most
$$
 2^{2+R_{i_l}+h-l-1-b-R_{i_h}}\le 2^{2+4a-b}.
$$
Consequently more than $7a$ losses cost $2^{-\Omega(a^2)}$ after
summing over all choices of the loss indices. Sum also over all
$2^t$ sets and at most $t$ cuts. Given successful point data,
the $l$th column of $M$ is uniform in a subspace of dimension
at least $s-l-7a$, since $y_{i_l}-\gamma$ is a fresh uniform
annihilator and the quotient rank just counted is its image
dimension. Expose columns in reverse order. After $b$ losses
the probability of another is at most $2^{7a-b}$. The same union
bound gives the claim with, for example, $11a$ allowed losses.

In particular on the full list, every suffix of $j$ positions has
form rank at least $p_k j-O(a)$. Indeed its thinned columns are
a subfamily of the full-list matrix with at most the same rank
deficiency, and subtracting one costs at most one rank.

## Cost of an overlap

Fix $B$ large. Retain witnesses satisfying 1–3 and both estimates
of the preceding section. For irrational $r$ additionally require
every nonempty subset of the initial $B$ points and of the last
$B$ forms to have rank strictly above $p/2$ times its size.
For general $r$ one can instead require at least $3p/4$ times
its size in both tests. Denote the resulting probability at
prescribed positions by $P_B$. Then $P_B\ge c_p P_t$ for all
sufficiently large fixed $B$ and $k$ large depending on $B$,
for some fixed $c_p>0$. Indeed the infinite-process positivity
proof gives positive probability even for the $3p/4$ test on all
finite subsets. Apply convergence of the two ends and subtract
$e_B+o(1)$.

Fix all labels on a previously retained set. Consider a second
$t$-set sharing $\ell$ indices, with $h=t-\ell$ new positions.
The probability of its retention is bounded as follows. We may
suppose that the prescribed labels permit a retained completion.

**Small overlaps.** For $1\le\ell\le\tau t$, let $u,v$ be the two
ranks on the overlap. By 1–3,
$$
 u+v\ge(1+p/2+\epsilon_B)\ell
$$
for some $\epsilon_B>0$. Apply the point bound on its first half
and the form bound on its second half, using 1 on the opposite
halves. Here “first half” refers to positions in the first half of
the second $t$-set. For any subfamily with size below $\sqrt B$
use 3 and the finite endpoint tests. When $\ell\ge 16\sqrt B/p$,
the same reasoning gives $u+v\ge(1+5p/8)\ell$, even ignoring
the ranks in the small subfamilies on the two tested sides.
By the [orbit argument](binary-clusters.md#two-overlap-bounds)
the conditional probability is at most
$$
 O(P_B)2^{m(2\ell-u-v)+uv}
 \le O(P_B)2^{(1-p/2-c_B)m\ell}
$$
with $c_B>0$ by taking $\tau<p^2/32$. The first inequality uses
invariance of the retention tests under invertible linear changes
on points and the corresponding dual changes on forms.

**Nearly full overlaps.** If $1\le h\le\tau t$, expose new positions
in order. For a new position $i$ its form must evaluate to one on
all earlier points and its point must evaluate to one on all later
shared forms. If retention is possible these ranks are respectively
at least $p_k(i-1)-O(a)$ and $p_k(t-i)-h-O(a)$ by the path and suffix
bounds. As the pairing-one conditioning costs at most two bits,
the conditional probability of retention is at most
$2^{-h(m-h-O(a))}$.

**Intermediate overlaps.** Suppose $\ell,h\ge\tau t$.
In the second $t$-set thin the overlap as above and write $r_j=R_{i_j}$.
For its prescribed labels consider the following necessary constraints
on a possible flag in the witness law.
$$
 x_{i_j}\in W_{r_j},\qquad
 z_j=y_{i_j}-y_{i_s}\in W_{r_j}^\perp .
$$
Put $U=\operatorname{span}\{x_{i_1},\ldots,x_{i_s}\}$. The matrix
of evaluations on these points of the $z_j$ is exactly $M$,
since the last selected form evaluates to one on all these points.
Hence both lists have rank at least $s-O(a)$. For each $j$, all
$z_l$ with $l\ge j$ vanish on $W_{r_j}$. Their restrictions to
$U$ have rank at least $s-j-O(a)$, by deleting columns of $M$.
Thus a necessary condition is
$$
 \dim(U\cap W_{r_j})\le j+O(a).                              \tag{1}
$$

We bound the probability of these constraints for a uniform flag.
Equivalently fix the coordinate flag and apply a random invertible
linear transformation to the prescribed points and its dual to the
forms. Expose the images of any basis from the thinned points first.
Each basis point at $i_j$ must fall into a subspace of dimension
$r_j$ and is uniform outside the preceding span. Thus their cost
in bits is at least $\sum_{j=1}^s(m-r_j)-O(ma)$. Discard images
violating (1). Next expose images of a basis from the $z_j$.
Given the point images and previous form images, each new form
is uniform among extensions of its specified restriction on the
image of $U$, outside the preceding form span. Indeed the restriction
map on the dual has kernel $U^\perp$ in original coordinates.
An isomorphism on a partial form span respecting restrictions
extends by completing a basis of its intersection with the kernel
to a kernel basis, then lifting the missing restriction basis
vectors. The number of choices for these completions is independent
of the images already chosen. This proves uniformity.

Excluding the previous span leaves at least half the affine space
of extensions whenever a choice is possible. Requiring annihilation
of the coordinate $r_j$-space imposes at least $r_j-j-O(a)$ new
bits by (1). Therefore the total flag cost is at least
$$
 \sum_{j=1}^s (m-r_j)+\sum_{j=1}^s (r_j-j)-O(ma)
 =ms-s^2/2-O(ma).
$$
This is uniform over admissible rank paths, so averaging over
paths costs nothing. Conditional on path, flag and functional,
the prescribed pairs have probability at most $2^{(2-m)\ell}$
by the independent sampling rule. Dividing by their unconditional
iid probability, at least $2^{-2m\ell}$, and multiplying by $P_t$
gives the following upper bound on the conditional retention
probability.
$$
 P_t 2^{m\ell-ms+s^2/2+O(ma)}
 =P_t 2^{(1-p_k/2)m\ell-p_k^2\ell h/2+o(t^2)} .             \tag{2}
$$
The use of $P_t$ permits dropping all remaining tests after
restricting paths and flags as above.

## Summation and the full count

For $N\asymp A$ we have $\log N=(1-p_k/2)m+O(\log t)$.
A uniform second set shares exactly $\ell$ positions with
probability at most $(t^2/N)^\ell$. Thus given a retained set,
the expected number of other retained sets with small or
intermediate overlaps is $o(\mu)$, by geometric summation of
the small bound and the quadratic slack in (2).
For nearly full overlaps there are at most $(tN)^h$ choices,
so the corresponding sum is $o(1)$ by $\tau<p^2/32$.
Disjoint sets are independent. Since $\binom Nt P_B\ge c_p\mu$,
the second moment proves existence for $\mu\to\infty$ in this
range. Larger $N$ follow by monotonicity, truncating at $2A$.
If $\mu\to0$, Markov suffices. Since $\mu\sim(N/A)^t$ for
$N\asymp A$, this proves the first claim.

Let now $r$ be irrational and $\mu\to\theta\in(0,\infty)$.
For fixed $B$, along any subsequence with $\binom Nt P_B\to\theta_B$,
the retained count converges in law to $\mathrm{Poisson}(\theta_B)$
by the [disjoint-set recursion](binary-clusters.md#the-poisson-window).
Indeed the conditional expectation of the number of overlapping
other retained sets is $o(1)$, the count on disjoint sets is
independent of the event of retention, and the unconditional
expected number meeting a fixed set is $O(\mu t^2/N)$.

The finite endpoint tests cannot fail anywhere with high probability.
For fixed $s\le B$ and $j<ps/2$ the expected number of $s$-sets
of point rank at most $j$ in the **entire stream** is at most
$$
 O_B(N^s)2^{-m(s-j)+O_B(1)}
 =2^{m(j-ps/2)+o(m)}=o(1)
$$
by choosing basis positions and requiring all remaining points
in their span. This also applies to forms, and irrationality
excludes equality. All other failures of retention have expected
count at most $\mu(e_B+o(1))$. Thus the probability that the full
count differs from the retained one is at most $\theta e_B+o(1)$.
Let $C_{p,B}$ denote the infinite-process probability with the
test restricted to the first $B$ positions. By endpoint convergence,
$|\theta_B-\theta C_{p,B}^2|\le\theta e_B$ for every subsequential
limit. Taking $B\to\infty$ proves the asserted full-count law
since $C_{p,B}\downarrow C_p$ and $e_B\to0$.

When $p$ is rational the same proof gives the strict-test limit
if $(p_k-p)t/\log t\to+\infty$, since rank exactly $ps/2$
then also disappears globally. If $(p_k-p)t/\log t\to-\infty$,
use the weak test of rank **at least** $ps/2$ in defining $C_p$
and in retention. For bounded small overlaps the exponent margin
in the summation becomes $(p-p_k)m\ell/2-O_B(\log t)$, which
still diverges. All unbounded overlaps and the globally absent
strictly lower ranks work as before.

## An alteration gain at order $1/t$

The same endpoint process improves the
[random-priority deletion estimate](binary-clusters.md#a-finite-improvement-by-random-priorities).
Define $D_p$ to be the probability in the process that every nonempty
selection of $s$ points has rank at least $1+(s-1)p/2$.
Then $0<D_p\le p<1$. The upper bound uses the first two points.
For positivity, use the proof of $C_p>0$ with $B$ so large that
$3ps/4\ge1+(s-1)p/2$ for $s\ge\sqrt B$.
Write $T=((t-1)!/P_t)^{1/(t-1)}$ and let $\gamma_E$ denote Euler's
constant. For all the fixed ratios considered here,
$$
 R(k,t)-1\ \ge\
 T\left(1+\frac{-\gamma_E-2\ln D_p+o(1)}{t}\right).             \tag{3}
$$

Take $N=\lfloor t^2 T\rfloor$ and fix a large endpoint length $B$.
For each fixed $2\le s\le B$ and $j<1+(s-1)p/2$, the expected
number of $s$-sets in the list with point or form rank at most $j$ is
$$
 O_B(N^s 2^{-m(s-j)})
 =N\,2^{m(j-1-(s-1)p/2)+o(m)}=o(T/t).
$$
This uses $\log N/m\to1-p/2$ from the rank formula. Delete one
vertex per such set at this negligible expected cost. It remains
to hit only witnesses satisfying the finite $D_p$ test on the
first $B$ points and on the last $B$ forms. Let $c$ be the
conditional probability of these two tests in a prescribed witness.
Then $c\to D_{p,B}^2$ by the endpoint convergence, where $D_{p,B}$
is the corresponding probability on the first $B$ process positions.

Apply random priorities to these witnesses in the original list,
taking the union of both deletion sets. The average expected degree
in this witness hypergraph is $\binom{N-1}{t-1}P_t c$ by double
counting. By the increasing-event argument in the linked estimate
and convexity over both vertices and lists, the expected number
surviving the priorities alone is at least
$$
 N\int_0^1(1-x^{t-1})^{(N/T')^{t-1}}\,dx,
 \qquad T'=T c^{-1/(t-1)}.
$$
With $b=t-1$ and $M=(N/T')^b$, substitute $x=uT'/N$.
The integral after removing the factor $T'$ differs from
$\int_0^\infty e^{-u^b}\,du=\Gamma(1+1/b)$ by $o(1/t)$.
Indeed on $[0,2]$ the log error in
$(1-u^b/M)^M$ is $O(4^b/M)$, and the tail beyond two is bounded
by $\int_2^\infty e^{-2^{b-1}u}\,du$. Hence the attained order is
at least $T'\Gamma(1+1/b)-o(T/t)$. Every remaining graph is
$K_k$-free by triangularity and has no independent $t$-set.
Expanding the two factors first at fixed $B$ and then sending
$B\to\infty$ gives (3).

# Complete flags with two open ends

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · [Fixed ratios](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. All logarithms use base $q$.

Use the [iid nonincident law](nonbinary-threshold.md) with a fixed
prime power $q>2$, and put $u=1/(-\log_q(1-1/q))$. Write $(r,z)$
for the following guarantee. Whenever $t/k\to r$ and $\epsilon>0$
is fixed, a list of $\lfloor q^{(1-z+\epsilon)k}\rfloor$ positions
has an independent $t$-set with probability tending to one. Thus
**larger** $z$ is stronger. The following hold.

* For all fixed $r\ge u$ one can take
  $$
  z=\frac1{2r}+\frac{u^2}{8(u+2)r^2}. \tag{1}
  $$
  This strengthens the [complete flag estimate](fixed-ratio-overlap.md#7-the-binary-iid-threshold-is-sharp).
  The recursive formula below gives a larger saving.
* For $r=2u$ one can take $z=3/16$, and for $r=2.56u$ one
  can take $z=1/10$. The [variable multiplicities](#variable-multiplicities)
  proof also gives $z\gg \exp(-r/(2u))$ with an absolute constant.
  These estimates can be used as alternate seeds in the recursion.

These are existence bounds on independent sets before deletions.
They give no general Ramsey upper bound.

## Two-end transfer

Given $(\rho,z)$ with $0<z\le1$, take $0<\eta<1/2$ and set
$$
 \delta=\eta z,\qquad b=1-2\eta,\qquad
 R_0=\frac{1-2\eta^2}{2\delta},\qquad r=2\rho\eta+R_0 .
$$
If $\delta\le b/2$, then $(r,\delta)$ holds.
The idea is to choose a complete flag witness using only its middle
levels. Conditional on the witness, both ends of the stream have
fresh lower-dimensional lists.

Write the space as $\mathbb F_q e_0\oplus U$ with $n=\dim U=k-2$.
Split the stream into three consecutive parts of equal sizes up
to rounding. Use a complete flag $(W_j)_{j=0}^n$ on $U$.
With $D=\lfloor\eta n\rfloor$, the middle uses the
[usual witness](fixed-ratio-overlap.md#7-the-binary-iid-threshold-is-sharp)
at all levels $D<j<n-D$. Its points and forms are
$$
 x=e_0+v,\quad v\in W_j\setminus W_{j-1},\qquad
 y=e_0^*+w,\quad w\in W_j^\perp\setminus W_{j+1}^\perp .
$$
Use $\lfloor\rho\eta k\rfloor$ positions from each end,
so the middle requires $(R_0+o(1))k$ positions. Assign as equal
multiplicities as possible to its $bn+O(1)$ levels in order.
Their mean tends to $R=R_0/b>1$.

Once a middle witness is chosen, take first-part points in
$e_0+W_D$ and last-part forms in $e_0^*+W_{n-D}^\perp$.
This gives every required cross pairing one. For clarity, choose
a basis adapted to the flag. In the first part require point
coordinates $0,1$ to be $(1,1)$ and all coordinates above $D$
to be zero, using normalized representatives. Require form
coordinates $0,1$ to be $(1,-1)$, leaving all others free.
The contributions from coordinates $0,1$ cancel in every pairing
within the first part. The remaining $D-1$ relevant coordinates
therefore give exactly the iid nonincident law in dimension $D-1$
after projection to projective classes. Indeed the retained vector
pairs on these coordinates are uniform subject to nonzero pairing,
since coordinates above $D$ of a form have equally many choices in
each case. The retention probability is $q^{-(n-D)+O_q(1)}$.
Dually, in the last part use coordinates $0,n$ for cancellation
with form restricted to $e_0^*+W_{n-D}^\perp$.

The retained sample sizes exceed $q^{(1-z+\epsilon/2)(D+1)}$
with high probability by binomial concentration, since
$\delta=\eta z$. Both samples are fresh conditional on the middle.
Apply $(\rho,z)$ with dimension parameter $D+1$. It remains to
prove that the middle witness exists with high probability.

## Extra noninversions in the middle

Split the middle part into consecutive equal blocks, one per
required position, discarding leftovers. Their common size $L$
has $\log L=(1-\delta+\epsilon)n+o(n)$.
Count choices of a flag and one position per block satisfying
the level conditions. Use the [permutation second moment](fixed-ratio-overlap.md#7-the-binary-iid-threshold-is-sharp).
For two choices with coincident indices in $\ell>0$ blocks, let
$\ell_j$ count coincidences at level $j$, $J$ be their support
and $a=|J|$. Write
$$
 A=a/n,\qquad Z=\ell/n,\qquad d_j=j-\dim(W_j\cap W'_j).
$$
In the notation of the linked proof the weight of $\pi$ is
proportional to $q^{-D(\pi)}$ where $D(\pi)$ counts noninversions.
Before averaging over permutations, the overlap ratio for this
pattern is bounded by
$$
 L^{-\ell} q^{\sum_{j\in J}\ell_j(n-2d_j)+5\ell}.
$$
The pivot conditions force at least
$\sum_{j\in J}(n-2d_j)-\binom{a+1}2$ noninversions touching
$I=J\cup(J+1)$.

For **each** $j\in J$ there are also at least $(D-d_j)_+^2$
noninversions disjoint from $I$. Indeed among the first $D$
indices at least $D-d_j$ have image at most $j$, and among the
last $D$ at least $D-d_j$ have image above $j$. Take these
pairs at the level minimizing $d_j$, and put $v=\min_{j\in J}d_j/n$.
Charging all these noninversions and bounding the number of
permutations by $n!$, the log contribution divided by $n^2$ is
at most
$$
 (\delta-\epsilon) Z-
 \left[A-A^2/2+2v(Z-A)+(\eta-v)_+^2\right]+o(1). \tag{2}
$$

The bracket is at least $\delta Z-o(1)$. Indeed the last two
terms have minimum over $v\ge0$ equal to
$\eta^2-(\eta-(Z-A))_+^2$. If $Z-A\le\eta$ this is at least
$\eta(Z-A)$, which suffices since $\delta\le\eta<1/2$.
Otherwise put $x=A/b$. Balancing consecutive integer multiplicities
gives
$$
 Z\le R_0 x+b x(1-x)+o(1).
$$
For mean $B+\tau$ with integer $B$ and $0\le\tau<1$, the excess
on a fraction $x$ of levels is at most
$\min((1-\tau)x,\tau(1-x))\le x(1-x)$ per level averaged over
all levels. Use the actual fraction, differing from $x$ by $o(1)$.
Now
$$
 A-A^2/2+\eta^2-\delta(R_0 x+b x(1-x))
 = (1-x)\big[\eta^2+b x(b/2-\delta)\big]\ge-o(1).
$$

For $Z$ bounded below this proves exponential decay on the $n^2$
scale. For $Z$ below a sufficiently small positive constant the
same holds whenever $v<\eta/2$, by the last square of (2).
For $v\ge\eta/2$, drop that square entirely. The other terms still
give $A-A^2/2+2v(Z-A)\ge\delta Z$. Now sum the permutation weights
with the $n^{2a}$ bound from the linked proof in place of $n!$.
This uses only the noninversions touching $I$, since the remaining
permutation partition sum cancels against the normalizer. The
resulting log bound is $-\epsilon n\ell+o(n\ell)$ uniformly.
At most $O(n)^\ell$ patterns at each $\ell$ suffice, so the sum
is $o(1)$. Disjoint choices contribute at most one to the second
moment ratio. This proves the transfer.

## Iterating the transfer

Write $a=1/z$ and $F=(2\rho z-1)/z^2$, so
$\rho=(a+F/a)/2$. The new parameters are
$$
 a'=a/\eta,\qquad F'=2F .
$$
In particular one may choose **any** $a'\ge2a+2$, exactly the
constraint $\delta\le b/2$.

For any seed $(p,1/p)$ with $p>2$, put $\rho_0=a_0=p$
and $F_0=p^2$. Iterate at equality to obtain
$$
 a_j=2^j(p+2)-2,\qquad F_j=2^j p^2,\qquad
 \rho_j=(a_j+F_j/a_j)/2 .
$$
Here $F_j\le a_j^2$ and the ratios increase to infinity since
$\rho_j\le a_j<a_{j+1}/2$. For $\rho_j\le r<\rho_{j+1}$,
$j\ge1$, use a flexible last step from $j-1$, giving
$$
 z=\frac1{r+\sqrt{r^2-F_j}}.
$$
Indeed $a'=r+\sqrt{r^2-F_j}\ge a_j$. Write $M=2^j(p+2)$.
Then $F_j\le M^2/2$ and
$$
 r<\rho_{j+1}=M-1+\frac{F_j}{2M-2}\le\frac54 M,
$$
where the last inequality follows by multiplying through by
$2M-2$. Consequently
$$
 z-\frac1{2r}=\frac{F_j z^2}{2r}
 \ge\frac{F_j}{8r^3}\ge\frac{p^2}{10(p+2)r^2}. \tag{3a}
$$

For (1) take $p=5u/4$. The [adjacent estimate](adjacent-witnesses.md)
at $p$ permits $z=1-5/8+1/60\ge1/p$. As
$p^2/(10(p+2))\ge u^2/(8(u+2))$, (3a) proves (1) from
$\rho_1=p+1+p^2/(2p+2)<2.56u$ onward.
For $u\le r\le2u$ the adjacent estimate permits $z\ge1/6$,
and $z\ge1/4$ for $r\le3u/2$, sufficient since $u>2.7$.
For $2u<r<2.56u$, use the second example below, taking a
subset of the longer witness. Its $1/10$ suffices because
$1/(4u)+1/(32(u+2))<1/10$.

## Variable multiplicities

The following different witness law is useful near $2u$ and as
a source of seeds. Fix $0<z<1$ and $1/(2u)<a<1-z$.
Give a bounded nonincreasing positive integer multiplicity $m(x)$
on $[0,a]$, and put
$$
 y(x)=1-m(x)(z+x).
$$
Suppose for every measurable $E\subseteq[0,a]$ one has
$$
 \int_E y(x)\,dx\ge |E|^2/2. \tag{3}
$$
Then $(2u\int_0^a m(x)\,dx,z)$ holds.

First work with $n=\lfloor auk\rfloor$ point representatives in
the prefix and $n$ form representatives in the suffix, ordering
from each outer end inwards. Use multiplicity $m_i=m(i/(uk))$
at representative $i$. Generate the regular prefix points and
uniform suffix form representatives avoiding them as in the
[adjacent argument](adjacent-witnesses.md#a-witness-law).
Require every terminal segment of $j$ suffix forms to have avoiding
fraction $(1+O(k^{-3}))\alpha^j$, and every subset of $j$ suffix
forms to have avoiding fraction at most $\alpha^j\exp(o(j))$
uniformly, where $\alpha=1-1/q$. These properties hold with high
probability. Apply the [Fourier and subset proof](suffix-enumerator.md#testing-many-sets-against-the-suffix)
directly. Its estimates (2)–(4) require only that both lengths are
linear and that $Q\alpha^n$ is exponentially large. Here
$Q=(q^{k-1}-1)/(q-1)$ and $a<1$. Use (3) there with the entire
point space to get a constant multiplier. Small subsets give
the sharper multiplier $1+o(1)$ by the same rank union bound
as in (5) there. The strict imbalance of lengths in that note
is needed only for its later overlap summation.

For each prefix point sample $m_i$ independent forms in the domain
avoiding that point and all previous points. For each suffix form
sample $m_i$ independent points in the domain avoiding that form
and all subsequent forms. The sequence is independent.

Select $\ell>0$ positions. Suppose $s$ prefix representatives
and $g$ suffix representatives are touched, with $h_i\le m_i$
positions selected at each touched representative on the respective
side. Relative to iid pairs the marginal density has log at most
$$
 \sum_{\rm touched}\left[k(h_i-1)+h_i i/u\right]
       +sg/u+o(k\ell).
$$
Indeed each repeated coordinate costs at most $\log Q\le k$,
and drawing the opposite coordinates costs $i/u+o(1)$ each by
the domain estimates. Each selected suffix representative costs
$n/u+o(1)$ for its own domain. Integrate out the unselected
coordinates, retaining the constraints on the $n-s$ unselected
prefix representatives from the $g$ selected suffix forms.
Their subset estimate saves $(n-s)g/u-o(kg)$, giving the cross
term. Dropping conditioning costs $1+o(1)$ multiplicatively after
bounding the sampling denominators. As usual, independent uniform
coordinates suffice as reference since the law is supported on
nonincident pairs.

For each side take $E$ to be the union of the grid cells of the
touched representatives. On each cell $((i-1)/(uk),i/(uk)]$
we have $1-h_i(z+i/(uk))\ge y(x)-h_i/(uk)$ almost everywhere.
Thus the sum of these slacks over the two sides is at least
$(s^2+g^2)/(2uk)-O(\ell/k)\ge sg/(uk)-O(\ell/k)$ by (3).
The marginal log density is at most $(1-z)k\ell+o(k\ell)$.
The block second moment at the end of the [adjacent proof](adjacent-witnesses.md#balancing-partial-pairs)
gives existence at this exponent.

To cover rounding and sequences tending to the stated ratio from
above, decrease $z$ by a sufficiently small fixed $\nu>0$ and
extend $a$ by $\nu$, with multiplicity one on the extension.
Condition (3) persists. For an old selection of measure $s$ and
a new part of measure $g\le\nu$, the old slacks increase by at
least $\nu s\ge sg$ in the integral. On the extension the slack
is at least $1-z-a>\nu$ using the original parameters. The new
length exceeds the desired one for large $k$ and $\nu$ can be
smaller than any prescribed exponent margin.

## Two examples and the harmonic sum

For $r=2u$, take $z=3/16$, $a=13/24$ and give multiplicity at
least $j$ on $[0,d_j]$ for $j=2,3$, with $d_j=1/j-z$. Use
the smallest positive multiplicity meeting these requirements.
Then $\int m=a+d_2+d_3=1$. For $r=2.56u$, take $z=1/10$,
$a=31/50$, the same rule for $j=2,3$, and also
$d_4=(1-a)/3-z$. This gives $\int m=1.28$.

Here is a check of (3) in both examples. The distribution of $y$
under Lebesgue measure has mass $a$ and density $1/j$ on the
respective intervals for multiplicity $j$, adding densities on
overlaps. They are
$$
 [1-z-a,1/2],\quad [0,1/3],\quad
 [0,1-3(z+d_4)],\quad [1-4(z+d_4),1-4z]
$$
with $d_4=0$ and the last interval omitted in the first example.
All are inside $[0,a]$. The density is at most one up to
$1-z-a$, at least one from there to $1/2$, and at most one
afterwards. Its cumulative mass minus the uniform cumulative
mass therefore changes sign at most once, from negative to
positive. The integral of its increasing quantile function
minus $s^2/2$ on $[0,s]$ reaches its minimum at an endpoint.
This integral is exactly the difference in (3) for the worst
set of size $s$. At $s=0$ it vanishes. At $s=a$ the difference
is
$$
 a(1-z-a)-\sum_{j\ge2}(z d_j+d_j^2/2),
$$
equal to $1/768$ and $1/45000$, respectively.

Finally for any fixed $r\ge1$ take $a=1/3$,
$z=\exp(-r/(2u)-2)$, $m(x)=\lfloor(1-x)/(z+x)\rfloor$.
Here $y(x)\ge x$, so (3) holds and
$$
 \int_0^a m(x)\,dx\ge (1+z)\ln((a+z)/z)-2a>r/(2u).
$$
This profile is useful before the recursive estimate takes over.
For example, for $u$ large and $\rho=2u\ln u$, it supplies
$z\ge1/\rho$ once $2\ln u\ge e^2$. Starting the recursion at
$(\rho,1/\rho)$ then gives (3a) with $p=\rho$ for
$r\ge \rho_1=\rho+1+\rho^2/(2\rho+2)$.

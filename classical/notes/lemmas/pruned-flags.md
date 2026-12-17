# Charging repeated shifts on distinct labels

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft. Keep the definitions and range of
[explicit prefactors](explicit-prefactor.md), including fixed $q>2$,
$t/k\to r=u+\delta$, $0<\delta\le .15$, $p=\delta/3$, and base-$q$ logs.
Set $\tau=\log(q-1)$. Then
$$
 \boxed{R(k,t)\ge(1-o(1))N_0 q^{(s_*+2[(r-2p)\tau+\lambda p])/r}.}
$$
This replaces $\nu$ in that estimate by $(r-2p)\tau+\lambda p$. The extra
saving comes from testing a frequent linear relation both within
the ends and across them, and counting the remaining dependencies
in a quotient.

Use the same global exclusions, restrict to distinct labels on
each side, and apply the same separation of the main range. Thus
at each end $D=\lfloor .168k\rfloor$, $b/k=p+o(1)$ dependent
entries, $h=D-b$ basis entries and $L=(r-.336+o(1))k$ regular
middle steps. Here $b,h$ refer to one end. We may assume the
two-minor parameter $m$ on each end is bounded by a sufficiently
large fixed constant. Otherwise the existing $\mu m k+o(mk)$
saving already exceeds both desired end savings combined.
Likewise assume both $T_i$ bounded by a sufficiently large
fixed constant, since with bounded $m$ the earlier weighted
estimate costs only $O(k)$ extra in the log and $L$ is linear.

## Frequent shifts and their tests

In chronological basis coordinates, all but $O_q(1)$ dependent
entries can be normalized to $e_i+w$ for $w$ in a fixed
bounded-dimensional space, by the [two-minor argument](post-saturation.md#two-disjoint-minors).
Indeed only boundedly many distinct labels lie in that space.
Choose one such representation per entry. No shift is zero.
Call a shift frequent if it occurs at least $\sqrt k$ times,
and let $U$ span these shifts, with $a=\dim U\ge1$. All but
$O_q(\sqrt k)$ dependent entries use frequent shifts. Constants
here may depend on the fixed bound on $m$.

Project the rows modulo $U$ by eliminating $a$ pivot coordinates.
Let $n$ be the maximal two-minor size on these projected rows in
the remaining coordinates. Then $n\le m+2a$, since on either
column set the correction has rank at most $a$ and intersecting
the two resulting row bases leaves at least $n-2a$ rows.

Given nonzero basis evaluations $X$, iid uniform on nonzero scalars,
avoidance of all entries requires $w\cdot X=0$ for every frequent
shift except on an event of probability $o(1)$. Indeed a nonzero
value forbids its negative at $\sqrt k$ distinct indices, and we
can sum over possible values after dropping the equation. Solving
the simultaneous equations costs at most $(q-1)^{-a}$, then testing
the $n$ projected rows by the disjoint-minor bound costs at most
$q^{-c_q n}$ on the remaining iid coordinates. Consequently the
extra avoidance cost in the middle satisfies
$$
 T\ge a\tau+c_q n-o(1).
$$
If $a=1,n=0$ and the generating shift has support size $j\ge3$,
we can instead use $T\ge\tau+c_q-o(1)$, since the probability
of the shift equation is
$q^{-1}(1+(q-1)(-1/(q-1))^j)\le q^{-\tau-c_q}$ by character
orthogonality. Support one is impossible for positive avoidance
with bounded $T$ at large $k$.

## Two extra payments

We may suppose the first $\lfloor k^{.75}\rfloor$ dependences
are reached within the first $2k^{.85}$ entries of each end.
Otherwise the delays $j_l=r_l-l+\lfloor6.24m\rfloor$ of
[the weighted estimate](explicit-prefactor.md#a-weighted-end-estimate)
have sum $\Omega(k^{1.7})$: the rank at that dependence exceeds
$k^{.85}$ and never decreases. The penalty
$\alpha^{\sum j_l}$ beats even $q^{O(k\log k)}$ choices for delays,
directions and coefficients, so these terms are negligible on
the required $q^{O(k)}$ scale relative to the matching sum.

In this early portion choose a frequent shift $w$ witnessed at
least $\sqrt k$ times there, possible by the bounded number of shifts.
Its support lies in the early basis coordinates, since each of
its distinct indices can cancel at most its own coordinate.
For $a=1$ this describes $U$ in $q^{o(k)}$ ways.

For every subsequent position of this end the internal avoidance
test gains a factor at most $1/(q-1)+o(1)$ on top of the usual
basis test, by the same shift equation. Indeed, given the end
labels, test the opposite label first as an unrestricted uniform
vector, requiring nonzero evaluations on the basis so far and on
all early shifted rows. Dividing by $\alpha$ for the own evaluation
gives exactly the former basis bound times this additional factor.
This saves $(D-o(k))\tau$ in the log per end.

Use uniform nonzero vector representatives for the two bases.
Fix all coefficient descriptions projectively relative to these
representatives, so each prescribed dependence costs $1/Q$.
For the cross tests retain the first basis and sample the opposite
basis as unrestricted independent uniform vectors. Zero-vector
conditioning costs $1+o(1)$ overall. After requiring all basis
cross evaluations nonzero, the $h_1$ by $h_2$ evaluation matrix
has iid nonzero entries. Each column must avoid the first early
shifts and each row the opposite early shifts. The probability
that at least $k^{.8}$ columns pass while violating their shift
equation is $q^{-\Omega(k^{1.3})}$ by independence between
columns and the nonzero-value bound. The same holds for rows.
Otherwise prescribe the exceptional rows and columns in $q^{o(k)}$
ways. The remaining equations have rank at least
$h_1+h_2-2k^{.8}-1$, since the row and column equation spaces
intersect in at most the line spanned by the outer product of
the two shifts. Solving on pivot entries therefore saves another
$(h_1+h_2-o(k))\tau$ in the log. This argument only retains
necessary tests on the unrestricted basis vectors. The omitted
basis independence conditions can be dropped after taking the
uniform internal and middle bounds on valid bases.

## Counting the quotient lifts

For bounded $a,n$, use the following additional uniform property.
Choose any $a$ ambient vectors and any $3n$ stream labels. Modulo
their joint span, among all other entries count zeros plus excess
above two per nonzero projective direction. With high probability
the result is at most $2.42a+3.84n$, simultaneously on each side.
Indeed the choices cost at most $q^{(a+3\cdot .528 n)k}$.
A zero costs at least $.472k-O(1)$ after choosing its position,
and a group of size $z\ge3$ costs at least
$[(z-1)-.528z]k-O(z)\ge .416(z-2)k-O(z)$. Sum over size patterns
as in the earlier weighted estimate, using
$.416\cdot2.42>1$ and $.416\cdot3.84>3\cdot.528$.

Describe $U$ in $q^{ah}$ ways, reduced to $q^{o(k)}$ if $a=1$.
Take $W$ to be $U$ together with the $n$ original selected rows
and $2n$ axis labels of the projected minors. This costs at most
$q^{nh+O(\log k)}$ further choices. All rows modulo $W$ are zero
or in projected axis directions. Mark zero dependences and all
but the first dependence in each nonzero direction. There are at
most $n+2.42a+3.84n$ marks by the uniform property, since each
used nonzero direction has a basis entry and at most $n$ selected
rows are dependences. Prescribe marked indices and directions
in polynomially many ways.

At rank $r_l$ at most $r_l+a+n$ nonzero axis directions are
available, counting axes in the sum of the prefix span and $W$
and subtracting the $2n$ axes in $W$. Thus as in the earlier
weighted estimate we can use delays
$$
 j_l=r_l-l+J,\qquad J=\lfloor3.42a+5.84n\rfloor.
$$
They are nonnegative and there are at most $j_l+1$ choices
of direction per step. Each direction with a unique axis has
at most $q^a-1$ lifts of the frequent type. At most $\dim W$
nonzero directions have multiple axes, by taking differences of
their representatives. Each occurs at most once unmarked.
The marked, ambiguous and infrequent entries together cost
$q^{o(k)}$ to locate and lift, since $\dim W$ is bounded.
Summing the delays thus gives the usual
$\alpha^{\binom b2}G_b$ times
$$
 q^{\mathbf1_{a>1}ah+nh+b\log(q^a-1)+\lambda Jb+o(k)}.
$$

## Pruning clusters

On each side forbid four positions projecting to a single nonzero
direction modulo any line $U$. Also forbid two disjoint triples
each projecting to one nonzero direction modulo the same line.
Here line means a vector space of dimension one. The total expected
number of configurations in the stream, summing over lines, is
at most
$$
 q^{(1+4\cdot .528-3)k+O_q(1)}
 +q^{(1+6\cdot .528-4)k+O_q(1)}=o(N)
$$
by the same membership count. Impose these restrictions only on
the proposed witness, deleting one position per forbidden
configuration in the full stream at the final alteration.
There is now at most one unit of excess among nonzero directions
modulo any line.

When $a=1,n=0$ and the shift has support two, take $J=-1$.
Indeed a dependent entry needs both support axes already present:
a lift using just one would be a repeated axis. The two axes
coincide projectively in the quotient, so at most $r_l-1$
directions are available. There are no zero entries by bounded
$T$ and the shift estimate (a label in $U$ would require a
nonzero shift evaluation). If a dependence uses the doubled
direction it spends the only unit of excess, so no marks are
needed. If none uses it, remove this direction from the choices
entirely, leaving $r_l-2$ directions with at most one mark.
In both cases $r_l\ge l+1$ and there are at most $r_l-l$
choices at unmarked steps, giving the claimed delay.

## Net saving

The middle saving less the displayed coding cost is at least
$L\tau-b\tau+\lambda b-o(k)$ per end. To check this, each unit of $n$
pays $(r-.336)c_q$ per $k$ and costs at most
$.168-p+5.84\lambda p$, leaving more than $.13$ by
$u>2.7095$, $c_3>.165$, $\lambda<.37$ at three and
$(u-.43)c_q>.46$ for $q\ge4$. This pays the extra delay
$4.42\lambda p<.082$ when $a=1,n>0$. At $a=1,n=0$ use either
the negative delay or the stronger support estimate. For $a\ge2$
the extra $(a-1)(r-.336)\tau$ exceeds
$a(.168+4.42\lambda p)$, covering all remaining coding costs.

Adding the internal and cross savings gives
$[(r-2p)\tau+\lambda p]k-o(k)$ per end since $h=D-b$. The stall summation
and deletion in [explicit prefactors](explicit-prefactor.md#summing-and-deleting)
now apply unchanged with the stated replacement of $\nu$.

# Explicit nonbinary prefactors through the field switch

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. Use base-$q$ logs, with fixed prime power $q>2$.
Put $\alpha=1-1/q$, $\lambda=-\log\alpha$, $u=1/\lambda$,
$Q=(q^{k-1}-1)/(q-1)$. Suppose
$$
 t/k\longrightarrow r=u+\delta,\qquad 0<\delta\le .15,\qquad
 s_*=1-\frac{u}{2r}+\frac{\lambda\delta^2}{6r}.
$$
Use $G_b,w_*,c_q',P_*$ and $N_0$ from the
[matching count](saturation-window.md). In particular, writing
$x=t-uk$ (eventually positive),
$$
 N_0=\frac te\,\alpha^{-(t-1)/2+x^2/(3t)}q^{-2c_q'x/(3t)}.
$$
Define
$$
 c_q=-\log[\alpha(1+(q-1)^{-2})],\qquad
 \mu=(r-.336)c_q-.168-(2+6.24\lambda)\delta/3.
$$
Put $\gamma=.168+(2+6.24\lambda)\delta/3$ and
$\nu=(r-.336)\log(q-1)-2\gamma$. Then
$$
 \boxed{R(k,t)\ \ge\ (1-o(1))N_0\,q^{(s_*+2\nu)/r}.}             \tag{1}
$$
Here $\mu>0$. For $q=3$, use $u>2.7095$, $c_3>.165$ and
$\lambda<.3691$. The resulting linear lower bound takes its
minimum at $.15$, giving $\mu>.033$. For $q\ge4$, use
$(u-.43)c_q>.46$ from the [end estimate](ternary-ends.md).

The proof also extends the **absence** half of the multiplicative
iid threshold in the matching count through this interval.
The extra $s_*/r$ in (1) comes from deleting one position per
remaining witness. The $2\nu/r$ comes from first deleting all
repeated point and form labels across the stream. Each end must
then pay for a shared linear constraint on many distinct dependences.
We have $\nu\ge2\mu$ since $\log(q-1)\ge2c_q$, using
$c_q\le\lambda$ for $q\ge4$ and direct substitution at three.

## Separating the main range

Sample the [iid nonincident list](fixed-ratio-overlap.md#statement)
of size $N\asymp N_0$. The graph excludes $K_k$ by triangularity.
The algebra of [the matching weights](saturation-window.md#weights-of-pairs)
alone gives
$$
 \log P_*=\binom t2\log\alpha+\lambda x^2/3+2c_q'x/3+o(k),\qquad
 (t!/P_*)^{1/t}\sim N_0,\qquad \log N/k\to s_*.
$$
These calculations use the unrestricted series defining $P_*$.

Take $D=\lfloor .168k\rfloor$ positions at either end of a proposed
independent $t$-set. Use the [end-list proof](ternary-ends.md)
and [variable stall argument](ternary-middle.md), with the finer
regularity cutoff $\alpha+k^{-4}$ in place of $\alpha+1/k$.
This changes the errors of the initial pattern and quadruple
exclusions by at most $O_q(k\log k)$ as in the matching count.
Their savings have fixed positive margins even at $\delta=.15$.
Also $s_*<.528$. Thus global exceptions can be discarded with
probability $o(1)$, and the initial pattern exclusions have
expected count $q^{-\Omega_q(k^2)}$.

In this note $b_i=D-h_i$ are the unnormalized end deficiencies,
$m_i$ the maximal sizes of disjoint minors, and $S$ the number of
middle stalls. Put $b=b_1+b_2$, $L=t-2D-S$ and $p=x/(3k)$.
The range requiring finer counting is
$$
 b_i/k=p+o(1),\qquad S=o(k),\qquad m_i=o(k).                    \tag{2}
$$
Indeed the end estimate absorbs the losses with fixed positive
slack times $k(m_1+m_2)$. Put $A=b_1/k-p$, $B=b_2/k-p$, and
write $E,Z$ for numbers of early and late middle stalls as in the
variable stall argument, here **without** dividing by $k$.
Its three surplus bounds in units $\lambda k$ are at least
$$
 p-.70 A+\xi,\quad p+\xi,\quad p-B+\xi,\qquad \xi=.00005,
$$
for large $k$. This uses $.70\cdot .168-.018>1.70\cdot.05$,
$.0501>.05$ and $.168-.065>2\cdot .05$.
For
$$
 \Phi=(A+B+S/k)^2+A^2+B^2-2A(.70E/k)-2B(Z/k)
$$
we have $\Phi\ge0$ by the [joint optimization](ternary-middle.md#joint-optimization).
Thus the cost beyond the threshold at the $k^2$ scale includes
$\lambda(\Phi/2+\xi S/k)$, vanishing only at $S/k=A=B=0$.
For every fixed tolerance in (2), paths outside it therefore have
expected count $q^{-\Omega(k^2)}$ when counting only the local
consequences of the uniform end restrictions. Use a tolerance
tending to zero sufficiently slowly so this remains
$q^{-\omega(k)}$, for instance by increasing the inverse tolerance
through successive integers only after the corresponding bound
is below $q^{-k^{3/2}}$.

## A weighted end estimate

We need one additional uniform property, separately on points and
forms. For every $1\le m\le .0067k$, choose $3m$ stream positions
and let $W$ be the span of their labels. In any other positions
count the entries zero modulo $W$, plus the excess above two per
nonzero projective direction modulo $W$. With high probability
this total is at most $4.24m$, simultaneously for all choices.

To see this repeat the [group count](ternary-ends.md#a-uniform-property-of-the-stream).
There are at most $q^{3m\cdot .528 k}$ initial choices.
We have $\dim W\le .0201k$. After charging position choices,
each zero costs at least $(.9799-.528)k-O_q(1)$, and a nonzero
group of size $n\ge3$ costs at least
$.375(n-2)k-O_q(n)$. Thus a total excess $e$ including zeros
costs at least $.375ek-O_q(e)$, with at most exponentially many
ordered size patterns in $e$. This suffices because
$.375\cdot4.24>3\cdot.528$. For $m=0$ the existing end assertion
excludes any triple of identical labels.

Consider one end with deficiency $b_i=b'$, chronological rank
$h=D-b'$ and minor parameter $m=m_i$. Let $r_l$ be the rank
at the $l$th dependent entry. Sum $\alpha^{\sum_l(r_l-1)}$ over
the chronological coefficient descriptions and rank patterns
obeying these local restrictions. We claim the bound
$$
 \alpha^{\binom{b'}2}G_{b'}\,
 q^{m(h+3b'+6.24\lambda b')+O_q(m\log k)}.                      \tag{3}
$$
At $m=0$ this is exactly the unrestricted matching bound,
since dependent entries repeat a previous basis direction
and no direction occurs three times.

For $m>0$ describe the selected $m$ rows of the
[two-minor argument](post-saturation.md#two-disjoint-minors)
and the $2m$ axis indices in $I\cup J$. This costs at most
$q^{mh+O(m\log k)}$ choices. The selected rows are dependent
entries since no coordinate axis can participate in both minors.
Use as $W$ their span together with those $2m$ axes, all given
by actual stream labels. Modulo $W$ each row is zero or lies in
a projected axis direction.

Mark all zero dependent entries, and all except the first
dependent entry of each nonzero direction. At most $5.24m$
entries are marked. Indeed the selected $m$ rows are zero,
the other zero entries are covered by the new uniform property,
and every nonzero direction has a basis entry somewhere in the
list. Hence all but its first dependent entry count against the
excess above two. Mark the indices and prescribe their projected
directions or zero in $q^{O(m\log k)}$ ways.

At rank $r_l$ every possible nonzero direction is represented
by an axis in the sum of the first $r_l$ coordinate space and
$W$. At most $r_l+3m$ axes lie there and $2m$ of them project
to zero. Earlier unmarked entries use distinct directions in
this same space. Hence at an unmarked entry at most
$r_l-l+1+\lfloor6.24m\rfloor$ choices remain. Even at a marked
entry $l\le r_l+\lfloor6.24m\rfloor$, by counting the marked
and distinct unmarked entries through this step. Each supplied
direction has at most $q^{3m}$ projective lifts, by normalizing
its quotient representative. This bound holds also for zero.

Put $J_0=\lfloor6.24m\rfloor$, $j_l=r_l-l+J_0$. These delays
are nonnegative and satisfy $j_{l+1}\ge j_l-1$. Each step
has at most $j_l+1$ choices before lifting, including marked
steps whose direction was prescribed. Summing therefore costs
at most
$$
 q^{mh+3mb'+O_q(m\log k)}
 \alpha^{\binom{b'}2-J_0 b'} G_{b'},
$$
which proves (3). The rank patterns follow from the $r_l$ since
all other steps are increases.

## Summing and deleting

Use the [basis cross tests and middle estimate](saturation-window.md#upper-bound-on-the-probability-of-typical-witnesses)
with (3). No sum over avoidance fractions is needed.
Each extra end loss $T_i\ge c_qm_i$ is paid $L$ times.
By (2),
$$
 L c_q-h_i-(3+6.24\lambda)b_i=\mu k+o(k).
$$
Consequently the minor factors after absorption are at most
$q^{-(\mu-o(1))k(m_1+m_2)}$.

The remaining probability at prescribed positions, for fixed
counts, is at most
$$
 (1+o(1))Q^{-b}
 \alpha^{\binom{t-b-S}2+\binom{b_1}2+\binom{b_2}2}
 G_{b_1}G_{b_2}
 q^{-kS-\lambda k[(p+\xi)S-.70AE-BZ]+O_q(S\log k)}.              \tag{4}
$$
The last term includes the stall masks and the three stall
types. Regular steps use the precise $1+O_q(k^{-4}+q^{1-k})$
per-step error from the matching count. At $S=0$ the bound
is the corresponding summand of $P_*$ up to $1+o(1)$.

For $S>0$, expand the logarithm of (4) relative to $P_*$.
The quadratic terms after centering at $x/3$ give
$$
 -\lambda k^2\Phi/2-\lambda k\xi S+O_q(S\log k)+o(k).
$$
Indeed the combined quadratic loss before the surplus terms is
$\lambda k^2[(A+B+S/k)^2+A^2+B^2-2pS/k]/2$.
The lower-order terms from the two matching sums and $Q^{-b}$
supply $c_q' b+o(k)=2c_q'x/3+o(k)$ after the leading $-kb$,
and the binomial linear correction for stalls is $O_q(S)$.
This proves an exponential saving in $kS$. Summing all counts
thus gives $(1+o(1))P_*$ per prescribed set, plus the earlier
negligible exceptions in total expected count. Since global
exceptions have probability $o(1)$, absence holds below
$(1-\epsilon)N_0$ for every fixed $\epsilon>0$.

Now count only witnesses with distinct points and distinct forms.
Both $b_i$ tend to infinity in (2). Above a sufficiently large
fixed minor count the existing saving $(\mu-o(1))m_i k$ per end
exceeds $\nu k$. For bounded $m_i$ apply the
[shared constraint estimate](distinct-alteration.md#many-distinct-dependences-cost-a-fixed-avoidance-factor).
Using (3), the saving per end divided by $k$ is at least
$$
 (r-.336)\big(\log(q-1)+c_q\max(0,m_i-2)\big)
      -m_i\gamma-o(1)\ge\nu-o(1).
$$
The last inequality follows since the expression decreases through
$m_i=2$ and thereafter increases with slope $\mu>0$.
Hence the bound per prescribed set falls to
$P_*q^{-2\nu k+o(k)}$. Fix $\epsilon>0$ and take
$$
 N=\left\lfloor N_0 q^{(s_*+2\nu)/r-\epsilon}\right\rfloor .
$$
Then $\binom Nt P_*q^{-2\nu k+o(k)}\le
q^{(s_*-r\epsilon)k+o(k)}=o(N)$.
With high probability the global restrictions hold and only
$o(N)$ such witnesses occur. Also the expected number of pairs
of equal points or equal forms is at most $N^2/Q=o(N)$.
Delete one position per equal pair and one per remaining witness.
This preserves clique exclusion and leaves $(1-o(1))N$ positions
with no independent $t$-set. Letting $\epsilon$ decrease proves (1).

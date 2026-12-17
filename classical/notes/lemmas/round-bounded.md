# A quadratic vertex cost for the bounded multiplier

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Last interval](moving-profile.md) · [Continuation on a small set](degree-profile.md) · [Lists](weighted-clock.md) · [Static tests](shared-clock.md)

**Mathematical draft for review, outside Lean.**
The [strongest version](#a-second-signed-continuation-reaches-the-full-power)
gives a bounded multiplier through $k-2\le t^{.467}/\log t$,
including $k-2=t^{7/15}$. Write $L=\log t$,
$m=k-2$, $b_0=L$, $b_{i+1}=b_i+L-\log b_i$. The claim is
$$
 \log R(k,t)\le b_m+O(\log(m+1)/L)\qquad
             (0\le m\le t^{.445}/L).                         \tag{1}
$$
The [extension below](#extension-using-the-second-private-column-estimate)
improves the exponent .445 to .463. A
[further continuation](#one-signed-continuation-on-a-link)
reaches $m\le t^{7/15}/L^9$.
The new step is to let the expected weight change depend on the weight
already carried by a surviving vertex. A quadratic cost cancels the
degree term in this adjustment. A short signed count through rank
four pays for the remaining correlations. The proof still uses
the existing information estimate on hypothetical continuations.

## Scales and policies

Use the [local problem](shared-clock.md#the-local-goal) with
$t^{.42}\le H\le t^{.445}$, $p=H/t$, $A=t/H^2$, input divisor
$D_0\le H-C-1$, and $q=(H-C)/t$ for a sufficiently large constant
$C$. Assume avoidance. Put
$$
 U=\min(H,c_* A p^{-1/2}L^{-5/2}),\quad
 K=t^{.06},\quad D=t^{.031},\quad \lambda=quD.
$$
Here $c_*$ is as in the [last interval](moving-profile.md#the-last-interval).
In this range $A\ge t^{.11}$, $A\le\sqrt H/L^2$, $U\ge t^{.383}$,
$H/U\le t^{.062}$ and $\lambda(H)K\le t^{-.019}$.
Use $n=N_0\exp(u-H)$, $N=\sum b_x$, $y=N/n$, $\mu_x=b_x/N$,
$R=\int b_x\,d\mu(x)$, where $b_x$ denotes the live vertex weight
locally. Initially the weights are one. Write $d_x$ for the open
weighted degree divided by $qN$, $d_x^*$ for its closed analogue
**also divided by** $qN$, $T$ for open adjacency divided by $q$,
$w=T^2$ for the operator square, $X_j$ for the ordered clique
density divided by $q^{\binom j2}$ and $\delta=1-X_2$.

The main policy runs down to $U-q\le u\le U$. Trim any vertex with
$$
 d_x^*\ge 1+\frac{1.55-(R+b_x)/2}{u}.                        \tag{2}
$$
Check again after every trim. At a clean state above $U$, put
$c={\bf1}_{y<1}$, $s_x=(b_x-c)/(2u)$. Select a pivot with law
$\mu$, delete its closed neighborhood, and multiply each surviving
weight by
$$
                  \frac{1-q-qs_x}{1-qd_x^*}.               \tag{3}
$$
Round independently below $t^{-2}$ to zero or $t^{-2}$ with the
correct expectation and decrease $u$ by $q$. These weights stay
below $2.1$. Indeed for $b_x\ge2.06$, (2) and $c\le1$ imply
$d_x^*\le 1+s_x$, and elsewhere a factor $1+O(q)$ suffices.
Stop outside $[1/D,3]$ in order factor or on excess future alarm
risk as specified below. At the final clock perform cleanup as well.

## Inherited bounds and the enlarged experiment

Keep the lists of the [shared clock](shared-clock.md#a-controlled-experiment),
with depth ten and short ranks through fourteen. Use the long ranks
through $c_0 A$. Allow the following alternative continuations from
the main path, each starting by dividing every weight by two.

* One may take up to two successive open links with arbitrary
  restrictions, perform the downward rate change
  $q_1=q(1-120L/u)$ of the [switch proof](one-rate-switch.md#one-permitted-change)
  and run the always-posterior continuation of the
  [profile proof](degree-profile.md#a-separate-bound-at-a-small-order-exit).
  Use floor $\tau=t^{-.27}$ and allow the link choices on the
  same move as the switch.
* At the final clock permit the unrooted
  [last interval](moving-profile.md#the-last-interval), including
  deterministic rate changes and trims before starting it.

Use floor $t^{-2}/2$ on these continuations, with no rounding
on entry.
Keep their upper ceiling two. The continuation weight alarm uses
moment order $a=20000L$ and powers $(b_x/1.1)^a$ instead of $b_x^a$
in the [moment proof](weighted-clock.md#weight-alarm-and-order).
At entry $b_x\le1.05$ and on calls used below $y\le 4$, measured
with the corresponding rooted reference. The normalized moment
sum uses the unrooted reference, so its initial value is at most
eight. Use threshold $t^{800}$. The lower rounding payment only
decreases, the cumulative cost $O(a^2/A)$ is $o(1)$, and mass
capable of crossing two has $b_x\ge1.9$, hence relative mass
at most $t^{-100}$ before the alarm even with two roots.
There is no weight alarm on the main part.

Here are the details for the list probability, to specify where
the nonconstant means in (3) matter. Multiply every reference
$B_s$ by a common factor initially one, increasing it at main
selections by $1+q/(2u(1-q))$ and freezing it on exit from the main
policy. It is at most $(H/(U-q))^{.51}\le t^{.032}$. For a
nonexceptional vertex divide its actual realized survival factor
by $1-qs_x/(1-q)$ in the page calculation. This virtual factor
has mean $1-q$, and actual mass relative to the enlarged reference
is bounded by the virtual update relative to the old reference.
The [signed page proof](weighted-clock.md#signed-page-estimate)
therefore applies by monotonicity. Indeed, outside
$d_x<1-C_1e$ with $e=1000L/\bar s$ at the largest active rank,
the factor on survival before rounding differs from one by $O(qe)$,
as $1/u=o(e)$. Rounding has conditional variance bounded by a
constant times the largest tuple atom in the signed hit average
and has the same Hoeffding tail. Delete the exceptional vertices
at every main selection with virtual factor $1-q$ in the lists.
This additional deletion, understood in (3), costs $O(t^{-5})$
relative mass by the static tests. The second moment of the
signed hit remains $O(q^2e)$ and the bad tuple and page bounds
are unchanged. Cardinalities are at most $2t^2$ times mass, only
adding $O(L)$ per root to log list sizes. The enlarged references
reduce the upper bound on order relative to a page reference.
The lower bound on a reference and all tuple atom estimates in
the list proof keep their exponential slack.

In particular the short caps are now $t^{.032+o(1)}n p^j$ at
total rank $j$ and the long caps at most $t^{11} n p^j$.
The long-rank test has $400L$ slack in its threshold. Converting
cardinalities by the factor $2t^2$, or requiring the exceptional
fraction smaller by this factor, fits that slack. The coarse
restart on a prescribed subset of mass $Nt^{-6}$ or larger uses
sampling with probabilities $b_x/3$ as in the
[weighted tests](weighted-clock.md#static-tests). The $20L$ slack
still covers $11L+6L+.27L+O(1)$. Thus the usual exceptional degree
and two-sided codegree conclusions apply. These arguments use the
coarse restart independently of the list probability. For the
switched and final finishes the short edge-link ratio is at most
$t^{-.555+.032+.27+o(1)}<t^{-1/5}$. The same proof of the
absolute clique count for fixed ranks through four works when
the order factor is at least $1/(20D)$, including in the links
used below. For example each successive absolute factor from
a short cap costs at most $O(Dt^{.032+o(1)})$, harmless on the
$t^{-40}$ exceptional sets.

Use the maximum future alarm probability in this enlarged tree.
The list and moment estimates give initial risk at most $t^{-100}$
and the probability of reaching risk above $t^{-40}$ is at most
$t^{-60}$. Restrict continuation calls to entry order factor at
most four. The risk cannot rise on deterministic calls. The
ordinary order exit above three on the main path has probability
at most $t^{-20}$, since when $y\ge1$ the mean order factor cannot
increase. More explicitly the upward increment is $O(q)$, with
second moment $O(q^2)$ including independent rounding, and an
upcrossing starts at $1+O(q)$. On each excursion use exponential
tilt $100L$, costing $O(L^2/A)=o(1)$, and sum over at most $t+1$
excursions. Deterministic trims can only reduce the order.

## Uniform information on the links

At any main state before a risk or order exit, the following holds
for the whole graph and also on any prescribed subset of a link
with up to two roots, of mass between $nq^r/(20D)$ and $4nq^r$
for $r$ roots:
$$
                       X_2\ge1-E,\qquad E=K/u.             \tag{4}
$$
Indeed the [small-order continuation](degree-profile.md#a-separate-bound-at-a-small-order-exit)
at rate $q_1$ above works from any initial order factor $z$
between $1/(50D)$ and three after halving. Each intervening link
can be taken large enough to keep above the floor, since in our
applications the intermediate links have these same bounds.
For the stated generality one can also pass directly to the
restricted two-root link on the single deterministic move. The
last clock has $q_1\alpha\le u_{\rm last}-100L$, sufficient
for two roots. Its proof of (3), summing from the current clock
or over the entire run, bounds the deficit at the original rate by
$$
 O(L/u+q H I+q^2 H+\tau^2/z^2),\qquad
 I=L^{3/2}/\sqrt{AH}.
$$
This is less than $K/u$, since $HqHI\le L^{3/2}H^{7/2}/t^{3/2}
\le L^{3/2}t^{.0575}$ and $H\tau^2D^2=o(1)$. No main-path
weight change occurs after taking this continuation.

For $j=3,4$ write $h_j=X_j-1$. On the main graph
$h_j\ge-O(E)$ even before cleanup. To see this, use the tangent
$x^{j-1}\ge 1+(j-1)(x-1)$ on normalized neighborhood sizes $x$,
and apply (4) recursively in the links. For $x<1/2$ the tangent
is nonpositive, so no link estimate is needed. A degree above one
may be treated by first restricting the link to factor one if
only a lower bound at that vertex is needed. For the averaged
tangent retain degrees up to $1+e$ and discard the exceptional
$t^{-40}$ mass, bounding its tangent by $O(1/q)$ there.
For nested links in this averaging one may restrict the original
graph to order factor at most three as assumed above, since
$3(1+e)^2<4$. In particular the same lower bound for $X_3$
holds on a restricted first link of factor at most $3(1+e)$
and at least $1/(2D)$.

At a clean main state $d_x\le1+2/u$, $|\delta|\ll E$. For
$Z_{j,x}$ the normalized completion of a prescribed vertex to
a $j$-clique, the same argument gives
$$
 \int(1-Z_{j,x})_+\,d\mu(x)\ll E,\qquad
 V=\iint T(w-1)^2\ll \min(e^2,h_4^++E).                    \tag{5}
$$
The first follows from $\int(1-d_x)_+\ll E$. For $V$, use the
[two-sided codegree test](predicted-triangles.md#a-static-triangle-estimate)
and $X_4=\iint T w^2 X_2(W_{xz})$, where $W_{xz}$ is the common
link. Off pair mass $O(t^{-5})$ we have $|w-1|\ll e$ and (4)
applies to this link. The exceptional contribution to $\iint T w^2$
is at most $t^{-5}/q^3$ up to constants. Thus
$V\le X_4-2X_3+X_2+O(E)$ as claimed.

## The cancellation

Use fixed large positive $a_3$, then $a_4$, and set
$$
 \begin{split}
 P&=y^2(u\delta+3/2-R)-1/4,\\
 B_j&=a_j u\lambda^{j-2} y^j h_j \quad (j=3,4),\\
 W&=P-B_3-B_4 .
 \end{split}                                               \tag{6}
$$
A trim removing mass $b_x=zn$ increases $P$ by
$$
 yz[2u(d_x^*-1)-3+R+b_x]+O(uz^2/q)\ge .09yz.
$$
For its signed counts use a subset of the open link of mass
$qN(1-O(1/u))$ with relative error $O(1/(qN))$ in rounding
to the target $qN(1-4/u)$. By (4) and its triangle consequence,
the corresponding $Z_{j,x}$ is at least $1-O(E)$.
The increase of $B_j$ is at most
$O(a_j u\lambda^{j-2} y^{j-1} z E)$, including the quadratic
baseline error. This is $o(yz)$ since $\lambda K=o(1)$.
Thus $W$ cannot decrease on a trim.

At a selection put $r=1-c$. We show
$$
 \mathbb E W'\ge (1-rq/u)W-
 O\left(q[\lambda K/u+u q\lambda^2 e^2+q+u q^2]\right).
                                                               \tag{7}
$$
All expressions are evaluated before any subsequent trim.
The key term comes from the second moment of vertex weights.
Writing $B=yR=\sum b_x^2/n$, (3) gives
$$
 \begin{aligned}
 \mathbb E(y'-y)&=-qy\int s+O(q^2),\\
 \mathbb E(B'-B)&=qy\int b_x(d_x-1-2s_x)+O(q^2).
 \end{aligned}
$$
Indeed the unrounded expected squared factor at $x$ is
$(1-q-qs_x)^2/(1-qd_x^*)$. Lower rounding changes the
normalized second moment by $O(t^{-2})=o(q^2)$.
The increments have second moments $O(q^2)$, since the pivot
removes $O(q)$ of the mass and the independent rounding noise
has exponentially small variance. Throughout these expansions,
deleting the $O(t^{-5})$ exceptional mass in place of (3)
costs $O(t^{-5})$ in normalized counts by the uniform fixed
vertex completion bound. For the latter, if the link is tiny
one can enlarge it to a subset of the graph of mass $qN$
and apply the same large-rank upper test there.

For clarity, the expected multiplier on each ordered clique of
rank $j=2,3,4$, including the factor $e^{jq}$ of the reference,
is bounded above by
$$
 1-jq^2/2-q\sum s_x+
 q^2\sum_{x<z}(w(x,z)-d_xd_z)
       +O\left(q^2/u+q^3(1+\sum_{x<z}w(x,z))\right).        \tag{8}
$$
The pairs here are among its vertices. Use the two-term
inclusion-exclusion upper bound on avoiding the closed masks
and multiply by (3)'s deterministic factors. The one-vertex
baseline $e^q(1-q)=1-q^2/2+O(q^3)$ gives an additional
$-jq^2/2$ which we **retain** on both clique and order sides
when taking their difference. The closed-mask atom corrections
are exponentially small. For order powers the lower bound is
Jensen on $y'$, retaining the same baseline, with first-order
term $-jq\int s$. These calculations require no assumption
$X_2\le1$.

Using $\iint T(w-d_xd_z)\le h_3+O(E)$, (8) gives
$$
 \mathbb E[(y')^2\delta']\ge y^2\delta+
  2qy^2\int s_x(d_x-1)
       -q^2y^2 h_3-O(q^2 E+q^3).
$$
In $P$ the change of $u$ gives $-qy^2\delta$, up to $O(q^2)$.
Combining with the two weight expansions, the first-order term,
apart from the clique correlation just displayed, is exactly
$$
 \frac{qy^2}{u}\left[
   (c-1)u\delta+\int(b_x-c)(b_x+R/2-3/2)
 \right].                                                   \tag{9}
$$
For $c=1$ the bracket is $\operatorname{Var}_\mu b+
3(R-1)^2/2$. For $c=0$, adding $qP/u$ to (9) leaves
$q y^2/u$ times
$$
 \operatorname{Var}_\mu b+3R^2/2-5R/2+3/2-1/(4y^2)>0
$$
since $y\ge1$ and the quadratic has minimum $11/24$ before
the last subtraction. Therefore
$$
 \mathbb E P'\ge(1-rq/u)P-uq^2 y^2 h_3
                          -O(q[qK+q+u q^2]).               \tag{10}
$$

## Paying for pair correlations

Here are details of the rank-three and rank-four bills. Write
$\langle f\rangle=\iint Tf$, $Z_3=w$,
$Z_4=w^2 X_2(W_{xz})$, so $\langle Z_j\rangle=X_j$.
We have
$$
 \langle Z_j(w-d_xd_z)\rangle
            \ll_{\rm upper} h_3^++h_j^++V+E .              \tag{11}
$$
In this display the bound is one-sided. The $1-d_xd_z$ term
costs $O(E)$ by the fixed-vertex upper completion bounds and
$\int (1-d_x)_+\ll E$. For $Z_3$ use
$\langle w(w-1)\rangle=X_3-X_2+V$. For $Z_4$ the negative
part of $Z_4-w^2$ integrates to $O(E)$ by the proof of (5),
hence its absolute integral is $O(h_4^++E)$ since
$\langle w^2\rangle\ge 2X_3-X_2$. On $w\le2$ this handles
the replacement of $Z_4$ by $w^2$, leaving
$\langle w-1\rangle+O(V)$ there, up to exceptional errors.
On $w>2$ the upper test on ordinary neighborhoods gives pair
mass $O(t^{-40})$: if $d_x<1/2$, enlarge the neighborhood to
mass $qN$, and otherwise use its actual mass. Even
$T,w,X_2(W_{xz})\le1/q$ costs negligibly on that set.

For the nonconstant means in (8), (5) yields
$$
 -j\int s_x(Z_{j,x}-1)
 \le \frac{j c}{2u}h_j+O(E/u).
$$
Use $b_x\ge0$ on the positive part and its upper bound on the
negative part. Combining with (8), (11), and the change from
$u^{j-1}$ to $(u-q)^{j-1}$ in $B_j$ gives
$$
 \mathbb E B_j'-(1-rq/u)B_j
 \le a_j q\lambda^{j-2} y^j
 \left[-\tfrac13 h_j^++O(E)+
        O(uq)(h_3^++V+q)\right].                \tag{12}
$$
Here all implied constants are absolute.
Indeed the release on the positive part before the $O(uq)$
terms is $j-1-jc/2-r\ge1/2$, and $uq=o(1)$ absorbs the
$h_j^+$ error. The negative part costs $O(E)$ by (4).

Use $\lambda y\ge uq$ in (12) at rank three to pay the
positive $h_3$ loss in (10) by taking $a_3$ large. Its negative
part costs $O(q^2 K)$. In the rank-three variance term use
$V\ll h_4^++E$ and then $\lambda y\ge uq$ to pay with rank
four by choosing $a_4$ large. The remaining rank-four
$h_3^+$ term is absorbed at rank three since $uq\lambda=o(1)$.
For its variance term use $V\ll e^2$. This proves (7), using
$q\le\lambda/u$ and $E=K/u$.

## Stopping

Multiply $W$ at each step by the running product of
$(1-rq/u)^{-1}$ over previous selections, leaving the factor
unchanged on trims. This product is at most $H/u$ by telescoping.
Summing (7) with that factor gives total expected loss
$$
 O\left(L\lambda(H)K+H^2q\lambda(H)^2\sup_{u\ge U-q} e^2
                   +LHq+H^2q^2\right)=o(1).                \tag{13}
$$
Indeed $\lambda K/u$ is constant and $\sum q/u=O(L)$.
The variance term is at most
$t^{.445-.11-2(.11-.031)-.22+o(1)}=o(1)$ since
$e\ll L/A+L^{3/2}/\sqrt{U-q}$.

At an order exit below $1/D$ the new factor is at least
$1/(2D)$ except with probability $t^{-30}$ by conditional
Hoeffding and a union bound. On such an exit of ordinary risk
use (4) and the lower count estimates also with this halved
factor. Their proof still applies since two successive factors
$1/2$ leave at least $1/(8D)$ before the weight division.
Hence $W\le O(K/D^2)-1/4<0$. On the upper exit, excess risk,
or an exceptional large downward move the positive part of $W$
is $O(H)$ without any estimates, by nonnegativity of counts
and bounded child order factor. Their entire contribution after
the product factor is $o(1)$.

At the last clean clock with ordinary risk, choose a sufficiently
small fixed $\epsilon>0$ and then choose $C$ sufficiently large.
If $y\ge\epsilon$, halve the weights and apply the
[last interval](moving-profile.md#the-last-interval) with
base rate $q_0=q(1+2/u)$. The starting closed degrees satisfy
its hypothesis and the budget costs at most two extra units.
One may use $q_0$ itself as the original rate in that argument:
the starting discrepancy from $p$ is $O(1/U)$, all active
ranks satisfy $s\ll\sqrt{u/L}$, and the original order and
codegree estimates are unchanged. The condition (3) there follows
from $q\alpha\le u-C$ and $\log(y/2)\ge\log(\epsilon/2)$.
This is impossible.

If $y<\epsilon$, use the same division by two and reduce the
base rate instead. Start at $z=y/2$; first multiply $q$ by
$1-4(1+|\log z|)/u$. Trim at the new rate whenever a closed
degree reaches the rate times current mass. Each time the order
factor crosses $z2^{-i}$ for $i\ge1$, further multiply the
rate by $1-4/u$. Stop if below $8\tau$ or clean. There are
$O(L)$ changes. A clean exit above the floor is impossible by
the same last interval, since the reduced rate times $\alpha$
is at most $u-C-1-|\log z|-i$ after $i$ further changes.
Thus only the lower exit is possible. The edge credit
$(q_0N^2-C_2-4N)/(q_0 n^2)$ at the current rate $q_0$
does not decrease on trims. Each change costs at most a
constant times the square of the current order factor times
the relative change, by the absolute count bound for rank two
above the floor. Equivalently this bound follows directly
by averaging the upper degree test with the $t^{-40}$ exceptions.
Summing the geometric series and undoing the division by two
gives
$$
 u y^2\delta\le O\big(y^2(1+|\log y|)+u\tau^2\big).
$$
The constants here do not depend on $C$ or $\epsilon$.
The negative parts of the signed debts cost $O(\lambda K)=o(1)$,
so this exit has $W<0$ for small enough $\epsilon$.

Finally the initial order factor is one, $R=1$, and the
initial degree cap implies $\delta\ge0$. The initial rank caps
give $X_j\le1+O(C/H)$ for $j=3,4$ by successive clique
exposures. Thus $W\ge1/4-o(1)$ initially, contradicting (13)
and the exit estimates. The tree is finite because every
selection or trim removes a vertex.

## Row comparison

Use heights $H_j=b_j+C_2\log(j+1)/L$, where $C_2$ is a large
absolute constant. For $H_j<t^{.42}$ use the
[constant-price rows](../targets/degree-extend.md#constant-price-and-handoff),
whose correction is bounded by a constant times $\log(j+1)/L$
in this range. Above it $b_j\ge (j+1)L/2$ and
$$
 H_j-t\exp(H_j-H_{j+1})
 =H_j-b_j\exp[-C_2\log(1+1/(j+1))/L]\ge C_2/8 .
$$
Take $C_2$ large enough for the local contradiction.
The initial link caps follow as in the
[uniform row induction](constant-profile.md#uniform-induction-through-the-join)
by monotonicity of the correction. All necessary $H_j$ stay
below $t^{.445}$ since $b_j\le (j+1)L-j\log L$.
This proves (1).

## Extension using the second private-column estimate

The [extra-rank proof](round-private.md#a-second-use-of-the-larger-ranks)
allows a larger range in (1), namely
$$
                 0\le m\le t^{.463}/L.                      \tag{14}
$$
This application only needs the integral of its **signed**
estimate (12) along an auxiliary continuation, so the cutoff
$H/A^4$ in the earlier use of that estimate can be lowered.
Here are the details, using the second private-column argument
as an input.

For $t^{.445}\le H\le t^{.463}$ use instead
$$
 K=t^{.048},\quad D=t^{.025},\quad
 A\ge t^{.074},\quad U\ge t^{.342},\quad H/U\le t^{.121}.
$$
In particular $\lambda(H)K\le t^{-.001}$ and
$H\tau^2D^2\le t^{-.027}$. The common list factor is now
at most $t^{.062}$, giving short edge-link ratio
$t^{-.537+.062+.27+o(1)}<t^{-1/5}$. The long caps still fit
$t^{11}$, and the rank-four absolute estimates only need a fixed
number of factors $O(Dt^{.062+o(1)})$ on exceptional sets.

Add the [extra lists](round-private.md#extra-lists) for dyadic
$h=H2^{-j}$ down through
$$
                       v_1=A^3 L^5
$$
including the block that contains $v_1$. At rank
$s=\lfloor h/(AL^2)\rfloor$ use the same additional doublings
as (2) there. The extra factor in the reference and the change
to the lower mass bound here cost $O(L)$ in logs, absorbed by
$D'=sL/A\gg A L^4$. The log number of entry marks is still
$O(h_b s)$ because the support size is at most $2t^2$ times
its mass. The virtual updates used above keep the same signed
hit estimates. In particular $sL=o(u)$ and the old hit variance
is $O(p^2 L/A)$ through the target block because $v_1\gg A^2L$.
The good tuple atom numerator changes by at most a fixed factor.
All the sums of squared rates and the crossing cost in the
extra-list proof remain unchanged in order, regardless of
whether a continuation is taken. On the continuation after
the downward switch the rate discrepancy is $O(L/u)$, which
is $o(L/A)$ for $u>v_1$. Thus its current clique cardinality
bound (4) and the weighted test (5) there hold in that range.

For clarity, the [small-set restart](round-private.md#two-sided-tests-after-a-longer-run)
there uses $v_1\gg A^2L$, $D'\gg L^B$ for every fixed $B$,
$a=s-r\gg L$ and $aL^2=O(u/A)$, all valid here.
Its initial log orders differ from $u$ by at most $2D'$.
The sampling probabilities in its transfer to a dominated law
are at most $2\exp(-D'/4)$ on our continuations.
The [private-label argument](round-private.md#averaging-the-deficits-with-the-labels-private)
uses $D'\asymp u/(A^2 L)$ to shorten the transcript.
In particular shortening is allowed even if
$D'\ll\sqrt{uL}$. Use its deficit predictor on these auxiliary
selections. On $u\le v_1$ use the ordinary posterior estimate
of the original continuation. The signed pair calculation for
the edge credit uses only $\langle K_{\rm res}\rangle$ with
$K_{\rm res}$ the inner product of residuals. No absolute-value
bound on that inner product is required. Thus the normalized
edge bill per selection after removing $O(q_1^2 z_{\rm current}^2)$
as a factor is bounded by a constant times $q_1+I(v)$ with
current clock $v$ and
$$
 I(v)=
 \begin{cases}
 L^{5/2}/(A^{3/2}\sqrt v)+A L^3/v,&v>v_1,\\
 L^2/\sqrt{Av}+L^{9/4}v^{-3/4},&v\le v_1 .
 \end{cases}
$$
The continuation order second moment argument is unchanged.
Replacing $HqHI$ in the proof of (4) by the integrated bound
therefore costs at most
$$
 O\left(Hq\int_{L^9/2}^{H} I(v)\,dv\right)
 \ll L^{O(1)}
 \left(\frac{\sqrt H}{A^{5/2}}+1+
       \frac{\sqrt{v_1}}{A^{3/2}}+\frac{v_1^{1/4}}A\right)
 \le L^{O(1)}(1+t^{.0465})=o(K).
$$
Both pieces may be summed separately by monotonicity, extending
the lower endpoint of either integral by one if necessary.
Thus (4) holds with the new $K$.

Finally use $V\ll h_4^++E$ at rank four as well as rank three.
In (12) at rank four the coefficient $O(uq)$ is $o(1)$,
so the positive part is absorbed by its own release. The
remaining cost is $O(q\lambda^2 E)$. This deletes the variance
term from (7) and (13). The other payments are $o(1)$ with
the new parameters, including the signed trim error
$O(\lambda K)$, and $K/D^2=t^{-.002}$. The stopping proof
and row comparison now give (14). This improvement does not
require a change to the last-interval deficit tracker.

## One signed continuation on a link

A further step reaches
$$
 \boxed{\log R(k,t)\le b_m+O(\log(m+1)/L)
                  \quad(0\le m\le t^{7/15}/L^9).}          \tag{15}
$$
The logarithmic restriction in (15) is deliberate. The obstruction
in (14) is paying $\lambda K$ for the negative triangle terms.
The negative terms at ranks four and five already have the
smaller price $O(\lambda^2 K)$. Apply a signed estimate only
on first links to reduce the price at rank three as well.

Take $t^{.463}\le H\le t^{7/15}/L^8$ and set
$$
 K=L^{10}(1+\sqrt H/A^{5/2}),\qquad D=L\sqrt K,\qquad
 \lambda=quD,\qquad E=K/u,\qquad \tau=t^{-.26}.
$$
We have $K/A\le 2L^{-50}$ eventually by $\sqrt H/A^{7/2}
=H^{15/2}/t^{7/2}$. In particular
$$
  \lambda D\le L^2 K/A,\qquad
  \lambda^2 K\le L^2(K/A)^2 .
$$
Also $H/U\le t^{.134}$, the common factor on the lists is
at most $t^{.069}$ and the short-link ratio is at most
$t^{-8/15+.069+.26+o(1)}<t^{-1/5}$. The larger floor still
satisfies $H\tau^2 D^2=o(K)$, the needed comparison in (4).
The proof of (14) yields (4) with these parameters. To specify
the logarithms, integrating the two pieces of $I(v)$ there
costs at most $O(L^4(1+\sqrt H/A^{5/2}))$ after multiplying
by $Hq$, using $v_1=A^3L^5$. At clocks in $[U-q,U]$ we have
the stronger lower bound with $E$ replaced by $O(L/u)$.
Indeed use the original positive-part predictor throughout
that continuation, integrating only up to $U$. Its cost
after multiplication by $Uq$ is
$O(qL^2 U^{3/2}/\sqrt A+qL^{9/4}U^{5/4})=O(1)$ by the
[last interval inequalities](moving-profile.md#the-last-interval).
Here $U\tau^2 D^2=o(1)$ also.

Allow direct posterior calls through three roots. Use (4) on
all prescribed subsets of such links with order factor between
$1/(10^4D)$ and $40$. Enlarge the allowed call sizes by this
fixed factor, with upper exit at twice the initial order factor
in the continuation and the same floor. These changes do not
affect the proof: the switched initial factor after halving is
between $1/(3\cdot10^4D)$ and 30, the order estimate is relative
to that factor, and the extra root fits $120L$. The initial
weight alarm has bounded initial expectation. The three-root
short cap includes the appropriate three powers of the rate,
so the terminal comparison in a link still uses the same ratio.
All references for $r$ roots use $nq^r$ at the original rate
and $n q_1^r$ after a switch, a relative $1+O(L/u)$ change.
Consequently the tangent and absolute estimates above apply
through rank five in the main state, through rank four in a
first link, and through rank three in a second link. Only
normalized neighborhood sizes at least $1/2$ are needed in the
tangent argument. For example $1/(2D)$ times three factors
$1/2$ is still above $1/(10^4D)$.

Add the following intervening policy before any halving.
On the main graph, a prescribed first link or a restriction thereof, of initial
factor $1/(10D)\le z_0\le4$ at clock $u_0\ge U-q$, immediately
reduce the rate to $q'=q(1-120L/u_0)$. Keep this rate for the
entire continuation and its descendants, including any subsequent
posterior calls. Use its coordinates and trim at $d_x^*\ge1$.
When clean use (3) with
$s_x=0$, keeping all the same exceptions, rounding and list
rules. On this part the fixed upper ceiling $2.1$ still holds
and the common reference multiplier freezes. Use $z$ for the
current order relative to $n(q')^r$ with $r=0$ or $1$ roots.
Allow the same direct posterior
calls on descendants, including at entry and at the end.
No further intervening policy is needed. This adds no cost to
the list proof since the new virtual update has exact constant
mean. From a main state of risk at most $t^{-40}$, stop this
run at risk above $t^{-20}$ or above order $2z_0$, each costing
probability at most $t^{-20}$. The order estimate follows by
scaling order by $z_0$. Also stop at $z<1/D$ or $u\le U$,
including immediately on entry. At the small-order exit
$z\ge1/(10D)$ except on a negligible rounding event. Thus all
the tests just stated are available on the ordinary exits too.

With $h_j$ now the rank excesses **in the starting link**
at the original rate, we claim
$$
 z_0^2\delta\le C_3\left[
  \frac{L^5}{u_0}+L\lambda_0 E_0 z_0^2+
  \lambda_0 z_0^3 h_3^++\lambda_0^2 z_0^4 h_4^+\right],       \tag{16}
$$
where $\lambda_0=q u_0 D$, $E_0=K/u_0$. To prove this use
$q'$ in place of $q$ throughout the following calculation,
including in the definition of $\lambda$, and track
$$
 z^2\delta-\sum_{j=3,4} c_j\lambda^{j-2} z^j h_j
                       -C_4\lambda E z_0 z .
$$
Here $c_3$ is large, then $c_4$ large depending on $c_3$,
then $C_4$ large depending on both. The last coefficient
$\lambda E=qDK$ is constant during the run. At a trim removing
order $dz>0$ the signed terms cost at most
$O(\lambda E z_0^2 dz)$ by (4) and the link tangent bounds,
with $z\le 2z_0$ and $z_0\le4$. This is paid by the last term.
For exact monotonicity of the edge term subtract also the
negligible linear correction $6N/(q(nq^r)^2)$,
as in the weighted credit proof. Its exponentially small selection
cost is absorbed below.

At a selection apply (8) with $s=0$. The edge payment is
$q^2 z^2 h_3+O(q^2 z^2(E+q))$. The last linear term cannot
hurt in expectation. In (12) for the present rank weights the
release coefficient is $j-2$ instead of $j-1-jc/2-r$,
since the factor $u$ is absent and the means are constant.
Thus the rank payments have upper bounds
$$
 c_j(q/u)\lambda^{j-2} z^j
 \left[-\tfrac12 h_j^++O(E)+O(uq)(h_3^++V+q)\right].
$$
The same absorptions as in (14) use $\lambda z\ge uq$ and
$V\ll h_4^++E$. The total expected loss at this selection is
at most $O((q/u)\lambda E z_0^2)$, because $q\le E$ and
$z\le 2z_0\le8$. Thus the integrated loss is at most
$O(L\lambda_0 E_0 z_0^2)$ since $\sum q/u=O(L)$.

On either ordinary exit apply the direct posterior bound with
**no further rate decrease**. This point is important because
a fresh decrease would cost $L/u$ at the later clock. The
budget $q'\alpha\le u-100L$ persists throughout. The direct
continuation is therefore permitted at $q'$ itself. All
posterior calls from this part have $|\log(p/q')|=O(L/u_0)$,
sufficient for the extra lists and the switched comparison.
For this argument allow initial factors up to ten after halving
on the first link, as covered above. The positive edge credit
on the small-order exit is at most
$$
 O(z^2 K/H+\tau^2)=O(1/H),
$$
using the full integrated information bound of (14) and
$K/D^2=L^{-2}$. At $u\le U$ integrate the signed estimate of
(14) only up to $U$. The corresponding cost after multiplication
by $H$ is at most
$$
 O\left(L^4+L^{5/2}\sqrt U/A^{5/2}\right)=O(L^4),
$$
since $U\le A\sqrt{HA}$ and $H\le A^7$. The floor term
$H\tau^2=o(1)$ is harmless. On both exits the negative parts
of the signed counts cost $O(\lambda_0 E_0 z_0^2)$ by the
constant product $\lambda E$. Exceptional exits cost at most
$O(t^{-20})$ in expectation. Thus finite stopping gives (16)
in the reduced coordinates. Converting back costs $O(L/u_0)$
by the absolute bounds on $X_2,X_3,X_4$ at entry and changes
the order and the weights by relative $O(L/u_0)$. This proves
(16) as stated.

### Paying the negative triangle terms

On the main run include $B_5=a_5 u\lambda^3 y^5 h_5$ in the
subtracted debts. Take $a_3$ large and then $a_4,a_5$
sufficiently large depending on the earlier constants and
$C_3$ in (16). The auxiliary constants are chosen first and
are independent of these three. Write
$$
 J=\frac{L^5}{u y^2}+L\lambda E.
$$
For a clean state let $M_j=\int(1-Z_{j,x})_+$. We still have
$M_j\ll E$ for all three ranks, but now also
$$
 M_3\ll J+\delta_++\lambda y h_4^++\lambda^2 y^2 h_5^+.      \tag{17}
$$
The contribution from the variation of $d_x$ to $M_3$ is
$O(\delta_++1/u)$. Indeed if $d_x<1/2$ the unit
bound is at most $2(1-d_x)$. Otherwise use (16) with $z_0=y d_x$
and $Z_{3,x}=d_x^2 X_2(N_x)$. Its last two terms, after
multiplication by $d_x^2/z_0^2$, are bounded by a constant times
$$
 \lambda y (Z_{4,x}-1)_+ +\lambda^2 y^2 (Z_{5,x}-1)_+
                        +O(\lambda y |1-d_x|).
$$
Integrate using $\int(Z_{j,x}-1)_+=h_j+M_j$ and
$\int|1-d_x|\ll\delta_++1/u$. The terms $O(\lambda y E)$
fit $J$.

To remove this extra edge deficit term apply (16) also on
the **main graph** as an auxiliary with no roots. Exactly
the same run is available after its rate decrease, with the
same proof and more rank slack. Thus
$$
                \delta_+\ll J+\lambda y h_3^+
                                     +\lambda^2 y^2 h_4^+ .
$$
Consequently we use the following version of (17):
$$
 M_3\ll J+\lambda y(h_3^++ h_4^+)+\lambda^2 y^2 h_5^+.       \tag{18}
$$
On an ordinary exit before cleanup it suffices to use
$h_3^-\ll E$: the lower exit has $y\le1/D$, and the only
other ordinary exit is at $U$, where the stronger $O(L/u)$
deficit estimate on the graph and on all its links gives
$h_3^-\ll L/u$ directly by the tangent proof.

For a trim, on its restricted open link of normalized size
$1-4/u+O(1/(qN))$ use (16) directly. If $Z_j^*$ denote the
fixed-vertex completions using only that link, this gives
$$
 (1-Z_3^*)_+\ll J+\lambda y(Z_4^*-1)_+
                            +\lambda^2 y^2(Z_5^*-1)_+ .
$$
Here $1/u$ is included in $J$. In the trim gain, after
dividing by $yz$ in the notation of (6), the signed terms are
bounded below by
$$
 \sum_{j=3}^5 j a_j u (\lambda y)^{j-2}(Z_j^*-1)-o(1).
$$
The positive terms at four and five pay the corresponding
terms of the last bound. Their own negative parts cost
$O(\lambda^2 K)$ using (4). The remaining term is
$O(u\lambda y J)\ll L^5\lambda D+L\lambda^2 K=o(1)$.
Thus trims remain favorable.

For selections, (11) holds also at rank five with
$Z_5=w^3X_3(W_{xz})$. On $w\le2$ the proof uses
$\langle(w^3-Z_5)_+\rangle\ll E$ by the tangent result on
two-root links, with bad pairs of mass $O(t^{-5})$ charged
trivially for the negative part there. Also
$\langle w^3\rangle\ge 3X_3-2X_2$ by convexity and
$w^3(w-1)=(w-1)+O((w-1)^2)$ on that interval. The $w>2$
exception bound covers even the trivial $X_3(W_{xz})\le q^{-3}$.
Thus (12) applies at rank five too, with release at least
$1/2$ before the small errors. At rank three the $O(E)$
outside the $O(uq)$ term in (12) can be replaced by
$O(M_3+1/u)$: it came only from the negative part of $h_3$,
the nonconstant-mean correction and the negligible pair
expansion errors. Use (18), absorbing the $h_3^+$ term into
the rank-three release and paying the other positive terms
by ranks four and five. The $O(uq)$ terms at all ranks are
handled as in (14) with $V\ll h_4^++E$, using the old $E$
there. This leaves errors in (7), after the factor $q$, of
order at most
$$
 O\left(\lambda y^3 J+\lambda^2 E+qK+q+u q^2\right).
$$
Here $qK$ covers the edge error and the $O(uq)E$ terms with
their bounded weights. Multiplying by the stopping factor
$H/u$ and summing gives at most
$$
 O\left(L^6\lambda(H)+L^2\lambda(H)^2 K+
     L K/A+L/A+A^{-2}\right)=o(1).
$$
The small-order exit costs $O(K/D^2)$ before the subtraction
of $1/4$. At the last clock the ordinary exit estimates above
give signed cost $O(\lambda L)=o(1)$. The same initial and
terminal comparisons prove (15).

## A second signed continuation reaches the full power

One more use of the same estimate and a linear cost in the
principal run give the following stronger claim:
$$
 \boxed{\log R(k,t)\le b_m+O(\log(m+1)/L),
                   \qquad 0\le m\le t^{.467}/L.}           \tag{19}
$$
This includes the exact power $7/15$. The proof below explains
how to avoid both occurrences of $K/A$ in (15). We can work
throughout $t^{.463}\le H\le t^{.467}$ with
$$
 K=t^{.070},\quad D=t^{.0355},\quad B=t^{.003},\qquad
 E=K/u,\quad \lambda=quD,\quad \tau=t^{-.255}.
$$
Then $A\ge t^{.066}$, $\lambda(H)\le t^{-.0305}$,
$\lambda(H)^3 K\le t^{-.0215}$ and $K/D^2=t^{-.001}$.
The old comparison $\lambda(H)K=o(1)$ is not used.
We have $H/U\le t^{.135}$, the common reference loss is at
most $t^{.069}$ and $-.533+.069+.255<-.2$ for the short
edge-link ratio. The direct test (4) still holds, since
$\sqrt H/A^{5/2}\le t^{.0685}$ and $H\tau^2D^2=o(K)$.
The exit at $U$ in its unswitched version still has error
$O(L/U)$, since $U\tau^2D^2=o(1)$. In (16) replace $L^5$
by $B$: the signed integral at $U$ times $H$ is at most
$O(L^4+L^{5/2}\sqrt U/A^{5/2})=o(B)$, using
$(H/A^7)^{1/4}\le t^{.00125}$.

### Admissible calls

Use the same lists, allowing four roots and the counts through
rank six. All deterministic and randomized moves were described
above. Permit up to two successive runs of the type proving (16),
with the inner run always proving (16) and the outer run proving
(22) below. The outer call for (22) can use the same graph or
a restricted first link. For (16) one may call directly on any
restricted link with at most two total roots, including a
two-root restriction taken in a single deterministic move.
Each call reduces the incoming rate by a factor $1-120L/u_s$
at its starting clock $u_s$. Direct posterior calls on an already
switched path do not need any new reduction. All rate comparisons
above remain valid with twice the implied constant. In particular
the changes cost $O(L)$ when converting an input estimate at the
call clock, the active-rank discrepancy is $o(1)$, and on the
extra ranks through $v_1$ it remains $o(L/A)$. Each switched
continuation retains at least $100L$ budget slack. The budget
uses the **last** switch and the bound at its input, so no
accumulation of errors is needed.

Allow direct tests on factors in $[1/(10^6 D),10^4]$ and
signed calls starting in $[1/(100D),100]$ with at most twice
the input order factor in each run. These fixed enlargements
only affect absolute constants, as for (16). Tests on a link
of normalized size below $1/2$ are again unnecessary.
The two nested signed runs stop respectively above risks
$t^{-28}$ and $t^{-16}$, and direct posterior calls stop on
actual alarms. Their exceptional probabilities conditional on
entry are at most $t^{-12}$, sufficient against the bounded
credits even after all polynomial charges. The counts and
signed-mean estimates now use the tangent bound on up to four
successive links. In the absolute upper bounds the $t^{-40}$
exceptions are harmless even against the elementary
$q^{-15}$ bound for six vertices. In the pair argument (11)
at rank six use $Z_6=w^4 X_4(W_{xz})$ and
$\langle w^4\rangle\ge4 X_3-3 X_2$. The proof through rank
five applies verbatim with exponent four and the lower test
on $X_4$ in a two-root link. In particular $V\ll h_4^++E$
always suffices in the pair terms.

### Transferring an estimate on links

Here are the transfer details, including the signs at unclean
calls. Write $a=\lambda y$ in this subsection, and
$$
 J_1(y)=B/(u y^2)+L\lambda E,\qquad
 J_2(y)=LB/(u y^2)+L^2\lambda^2 E.
$$
All comparisons use the caller's rate. For $h_2=X_2-1$,
(16) gives
$$
 h_2^-\ll J_1+a h_3^++a^2 h_4^+ .
$$
On the same graph or an eligible first link we have
$$
 h_3^-\ll J_1+a(h_3^++h_4^+)+a^2 h_5^+.                    \tag{20}
$$
Indeed expose the first vertex, writing $x$ for its normalized
degree. On $1/2\le x\le1+e$ apply the last estimate on its
link and multiply by $x^2$. The baseline $x^2$ is bounded
below by $2x-1$, also a valid lower bound for the full
completion if $x<1/2$. Ignore $x>1+e$ at negligible tangent
cost. To average the positive terms use
$$
 \int_{1/2\le x\le1+e} x^{j-1}h_{j-1}(N_x)^+
                    \le h_j^++O(E)\qquad (j=4,5,6).         \tag{21}
$$
Here $N_x$ denotes the open link of the exposed vertex.
Indeed the integral of the uncentered completion on this
set is at most $X_j$, and the negative part of its excess
costs $O(E)$ there by (4). For the baseline integral, on
$x<1/2$ the tangent $1+(j-1)(x-1)$ is nonpositive. Thus the
integral of $x^{j-1}$ on the indicated set is at least
$1-O(E)$ by (4) and the negligible high exception.
This proves (21) without requiring a maximum degree bound.
The factors $a E$ fit $J_1$ since $y$ is bounded.
At a clean state the same right side in (20) bounds $M_3$
by the argument of (17), or by using $\int(1-x)_+\le
\delta_++O(1/u)$ in place of the averaged tangent.

### Iterating the signed estimate

We claim
$$
 h_2^-\ll J_2+a h_3^+ + a^2 h_4^++a^3 h_5^+.             \tag{22}
$$
Run the outer signed continuation exactly as in (16) with the
extra subtracted term $c_5\lambda^3 z^5 h_5$ and replace the
last subtracted linear term by
$$
 C_5\left[\lambda B/u+L\lambda_0^2 E_0 z_0\right]z .
$$
Here $z$ plays the role of $y$, and $\lambda B/u=q'DB$
is constant. Pick the $c_j$ successively large after the
constants in (16), then $C_5$ large. At a trim use (16)
on the restricted link in place of the direct lower edge
bound. As in the trim proof after (18) this costs, per unit
removed order, at most
$$
 O(\lambda z^2 J_1(z)+\lambda^2 z^3 E)
  \ll \lambda B/u+L\lambda_0^2 E_0 z_0
$$
after the positive terms at four and five pay their respective
link terms. We used $z\le2z_0=O(1)$ and
$\lambda^2 E\le\lambda_0^2 E_0$. This justifies the linear
term even when $z$ is small.

At a selection use (20) on the current graph in the negative
rank-three term. Because $s=0$ there is no other first-order
variation of vertex means. Its positive terms are absorbed by
the existing releases at ranks three through five. All pair
errors use the crude $E$ and $V\ll h_4^++E$, with $uq'\le
\lambda z$. The edge error $O((q')^2 z^2 E)$ itself needs
the sharper estimate. In (8) its signed cost uses
$\langle w-d_xd_z\rangle\le h_3+O(\delta_++1/u)$ and
the baseline times $\delta$. Apply (16) to the present graph
for $\delta_+$, again absorbing its positive terms by the
rank releases. Since $uq'\le\lambda z$, the total unpaid
amount at a selection is at most
$$
 O\left(\frac{q'}u
   [\lambda z^3 J_1(z)+\lambda^2 z^4 E+\lambda z^3 q']\right).
$$
In particular the $O((q')^3 z^2)$ remainder in the edge
calculation fits the last term. The linear term is favorable
up to the negligible vertex correction. Integrating costs at
most
$$
 O\left(LB/u_0+L^2\lambda_0^2 E_0 z_0^2\right).
$$
For this inequality use $\lambda/u\le 1/u_0$,
$z\le2z_0=O(1)$ and $\sum q'/u=O(L)$.

The unsigned edge credit on ordinary exits still costs
$O(B/H)$ by the proof of (16). For the signed exit correction,
at $z<1/D$ use $O(\lambda E z^3)=O(1/H)$, since
$H\lambda E/D^3\le K/(A D^2)$. At $u\le U$ the direct
estimate without a fresh switch costs $O(B/H)$ for every
link whose factor is bounded below by a constant, with
the extra floor term $O(\tau^2/z^2)$ for smaller factors.
Alternatively the uniform $O(L/U)$ test on these links
gives $O(\lambda L/U)=O(L/H)$ in the signed exit correction.
This proves (22) by stopping and converting back, absorbing
the $O(L/u_0)$ switch price in the first summand of $J_2$.

### Final transfers and the principal run

The two consequences we need are
$$
 \begin{aligned}
 h_4^- &\ll J_1 + a(h_3^++h_4^++h_5^+)+a^2 h_6^+,\\
 h_3^- &\ll J_2 + a(h_3^++h_4^+)+a^2 h_5^+ +a^3 h_6^+ .
 \end{aligned}                                             \tag{23}
$$
At a clean state the same bounds hold for $M_4,M_3$ respectively.
For the first expose one vertex and use (20) in its link
together with (16) on the graph. When applying (21) to
a term with one extra degree factor, use $x\le1+e$ on the
integration region. Every $O(aE)$ error fits $J_1$.
For the second expose one vertex and apply (22) both to the
graph and to its link. The $a^2 E$ and $a^3 E$ errors fit
$J_2$. In the $a$ term of this last calculation, (21) for
$j=4$ needs improvement. The negative part on the link is
bounded by (20), then (21) for the resulting positive terms.
The tangent baseline now costs $O(h_2^-)$ by (16). Hence the
error beyond $h_4^+$ in (21) here is
$O(J_1+a(h_3^++h_4^++h_5^+)+a^2 h_6^+)$.
Multiplication by $a$ proves the second line. For $M_j$
use again $\int(1-x)_+\le\delta_++O(1/u)$ at the tangent
step. This proves (23).

In the main run use the signed debts through six and subtract
one more term from $W$:
$$
                         C_6 L B\lambda y .
$$
At a trim, put $a=\lambda y$. In the restricted link use
(22) for the negative edge term and (20) for the negative
triangle term. All positive terms are absorbed by the higher
rank contributions exactly as after (18), taking the $a_j$
successively large. The remaining cost after dividing by
removed order and by $y$ is at most
$$
 O\left(u a J_2+u a^2 J_1+u a^3 E\right)
 \ll LB\lambda/y+B\lambda^2+L^2\lambda^3 K .
$$
The first term is paid by the new linear term and the rest
are $o(1)$. This avoids the need for $\lambda D$ to be small.

At a selection that linear cost has favorable drift relative
to $1-rq/u$, since $\mathbb E y'\le y(1+qc/(2u))$
and $r=1-c$. Use (23) in the first-order costs and negative
parts at ranks three and four. The terms involving a higher
rank have at least the needed power of $a$, and those involving
the same or a lower rank carry an extra $a=o(1)$. Thus the
successive choices of constants absorb all positive terms.
In the rank-three pair error the factor $uq E$ is small
enough directly since $uq\le a$ but, for this application,
more precisely $uq\lambda(H)K\le\lambda(H)K/A=o(1)$.
At ranks four through six the crude pair bounds suffice as
well. In (10) replace the edge error $q^2 u E$ by
$O(q^2 u y^2(\delta_++1/u))$ as in (22), and use (22)
on the main graph. The $h_3^+$ payment and this error's
positive parts fit the releases by $uq\le a$.

In detail the remaining error, divided by $q$, is at most
$$
 O\left(\lambda y^3 J_2+\lambda^2 y^4 J_1+\lambda^3 E+
       uq\lambda E+q+u q^2\right).
$$
After the $H/u$ stopping factor the sum is at most
$$
 O\left(L^2 B\lambda(H)+L^3\lambda(H)^3 K+
        L\lambda(H)K/A+L/A+A^{-2}\right)=o(1).
$$
The new initial linear term is $o(1)$. The low-order and
last-interval exits are unchanged, using $K/D^2=o(1)$
and the $O(L/U)$ error at the last clock. Thus the same
contradiction and row calculation prove (19).

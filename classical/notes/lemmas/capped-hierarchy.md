# A single error bound through the four-ninths boundary

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Pointwise argument](pointwise-hierarchy.md) · [Fixed-depth estimate](centered-hits.md) · [Row comparison](centered-factor.md)

**Mathematical draft, outside Lean.** Let $L=\log t$, $m=k-2$,
$b_0=L$, $b_{i+1}=b_i+L-\log b_i$, $v_i=\log(i+1)/L$ and
$c(v)=(v+(1-v)\log(1-v))/2$. There is an absolute constant $C$ such
that eventually, simultaneously for $0\le m\le\sqrt t/L^{5000}$,
$$
 R(m+2,t)\le
 \left\lceil\exp\left(b_m+Lc(v_m)+C\log L+
                       L^{12010}m^9/t^4\right)\right\rceil . \tag{1}
$$
The large log powers leave slack in every uniform estimate. Their
numerical values have no practical significance.

* At $m\le t^{4/9}/L^{1335}$ the last term is $o(1)$. This retains
  the polynomial profile with an explicit approach to the endpoint.
* At $m\sim t^{4/9}$ the log error is polylogarithmic. This does **not**
  give a polynomial factor in the order at equality.
* For $m\sim t^\beta$, $4/9<\beta<1/2$, the log error is
  $O(t^{9\beta-4}L^{12010})$. For example the power is $.05$ at
  $.45$ and $.32$ at $.48$. Each previous fixed depth $d$ gave a
  power larger by $2(1-2\beta)(2/3)^{d-2}$ up to logarithms.
  The [adaptive bound](../../../off-diagonal/Discard/AdaptiveBound.lean)
  and the [renewed marks estimate](renewed-marks.md) can still be
  used wherever they are smaller.

The earlier hierarchy already allows every fixed power below four
on $m^2L^2/t$. Passing to a growing depth requires a uniform
replacement for the nested minimum clocks. We use the one-rank
restart directly on short runs and cap all weights with a common
scale. The proof below uses the finite graph lemmas of the
[centered process](pointwise-hierarchy.md#common-run), with new
choices of parameters. All estimates below are uniform in depth.

## Local assertion and scales

Suppose $t^{1/10}\le H\le\sqrt t/L^{4000}$ and put
$$
 p=H/t,\qquad R=t/(H^2 L^{3000}),\qquad
 r(u)=\min(u^{1/4},R),\qquad B_a=4-2(2/3)^{a-2}\quad(a\ge2).
$$
In particular $R\ge L^{5000}$. We claim the local implication
LocalDiv at any
divisor
$$
 2\le D<H-f-2H/r(H)^4,\qquad f=\tfrac12\log H+20000\log L. \tag{2}
$$
Thus a graph on $\lceil e^Ht/D\rceil$ vertices with every
$(s+1)$-clique link of order at most $e^Hp^s$ when $2(s+1)L\le H$
has an independent $t$-set.

Take $d=2+\lceil3\log L\rceil$. Then $r(u)^{4-B_d}=1+o(1)$ for
$u\le2H$ since $(2/3)^{d-2}L=o(1)$. Set
$M=100(d+2)^3$, $C_i=10+(M+20)i$, $Y_i=100^{i-d}$.
For levels $0\le i\le d-2$ use $a=d-i$ clique counts through rank
$a$ and order factor $0<y_0\le Y_i$. In particular $Y_0\ge L^{-16}$
eventually, while $8Y_i<1/16$ at every level. Interior inputs
($i>0$) have

* order $e^h$, $L^{400}\le h\le H+C_i L$, independence number
  $\alpha\le t$, rate $v$ with $v\alpha\le h+C_iL$ and
  $1\le p/v\le1+2^i/r(h)$,
* every clique link of rank $s$ bounded by $e^{h+C_iL}p^s$ for
  $\lceil L^2\rceil\le s\le r(h)/(2^i L)$.

Use the [same statistics](pointwise-hierarchy.md#statement-and-parameters)
$X_j=C_j/(q^{\binom j2}N^j)$ with ordered counts on the current
$N$ vertices, $D_j=y^j(X_j-1)$, zero on empty states. Set
$$
 w_j(u)=L^{-800}r(u)^{B_{a-j+2}}\qquad(2\le j\le a).
$$
On an interior input we will prove, at rate $v$, $y=y_0$,
$$
 w_2(h)D_2^-\le L^{-200}
 \left(1+\sum_{j=3}^a w_j(h)D_j^+\right). \tag{3}
$$
The positive and negative parts are nonnegative. Level zero uses
$h=H$, $y_0=Y_0$, $q=(H-f)/t$ and the graph in (2), assumed to
avoid the independent set. The required ranks are available since
$r(H)L=o(H)$. Its order lies between $e^H$ and $t e^H$.

## One cutoff for all levels

For an interior input with $h\le t^{1/10}$, apply
restart on the
input itself at rank $s_0=\lceil L^2\rceil$ and rate
$v'=v(1-L^6/h)$, for $\alpha+1$ steps. Use scale parameter
$c=L$, order floor $t^{-1/4}$ and cap $e^{h+C_i L}p^{s_0}$.
The remaining clock is at least $L^6/2>1000s_0^2L$. The ratio
of the threshold to $p$ is at least $1.4$ eventually, so raising
it to $s_0$ pays $e^{(C_i+22)L}$ since $C_i=O((\log L)^4)$.
The remaining scale tests follow from $v'\asymp H/t$,
$h v' L^5 s_0=o(1)$ and $\log h\le L$.
The resulting relative edge deficit at $v$ is at most
$$
 O(L^6/h+t^{-1/2}+hvL+e^{-h/2}).
$$
Multiplication by $w_2(h)\le h L^{-800}$ proves (3) immediately.
This shortcut avoids a sequence of depth-dependent clock cutoffs.

On all other interior inputs use $q=v(1-L^{500}/r(h)^{B_a})$
for $\alpha+1$ steps. Here $r(h)\ge L^{5000}$ eventually.
The last clock is at least $L^{500}/2$ because $r(h)^{B_a}\le h$.
At level zero use $\lfloor(H-3L^{400})/q\rfloor$ steps.
At step $\ell$ put $u=h-\ell q$, $n=|S|e^{-\ell q}$ for starting
set $S$, and $y=y_0N/n$. Use floor $\tau=t^{-1/4}$ in the interior,
$\tau=H^{-1/2}L^{-4}$ at the top. Thus $3L^{400}\le u\le2H$.
Always $1/t\le q\le t^{-1/2}$ and $p/q-1\le (2^i+1/2)/r(h)$.

## Monitor checks

Use the finite session
and [scale](../../../off-diagonal/Discard/CenteredScale.lean) at each
integer rank $s_0\le s\le r(h)/(2^i L)$, with $c=L$. Track the
whole set and the link caps at that rank, with the edge common
neighborhoods added at level zero using their own allowance $e^H p$.
As in the [pointwise setup](pointwise-hierarchy.md#common-run)
each such larger allowance dominates the rank allowance.
Here are the uniform checks.

1. The number of marks is at most $e^{9hs}$ by counting root sets.
   The main allowance lies between $e^{h-10sL}$ and $e^h$.
   We have $hq r(h)\le 2L^{-3000}$, hence
   $10^{10} L^5hqs=o(1)$ and $32Kq^2=o(1)$ for the run length $K$.
   For any active rank, $s\log(p/q)=O(1)$, and for $c\ge L/10$
   $$
     s\log((q+cqL/(2s))/p)\ge .03 L^2 .
   $$
   Use $s\ge L^2$ and $\log(1+z)\ge z/(1+z)$. This covers the
   floor, cap constants and all factors $t^{O(Md)}$.
2. The largest active rank $s$ is at least
   $\lfloor r(u)/(2^i L)\rfloor$ since $1000s^2 L\le u$ at the
   latter rank. Put $e=L^2/(10s)\le L^7/r(u)$. In particular
   $d^3 e=o(1)$. The [upper test](../../../off-diagonal/Discard/CenteredParameters.lean)
   on every prescribed subset of size at least $Nt^{-M}$ gives
   at most $Nt^{-4M}$ centers above density $q(1+e)$ there.
   For this stronger exceptional fraction one can use the
   [weighted clique test](clique-crossing.md#a-weighted-clique-test)
   directly with $\lceil4s^2\rceil$ draws. The atom cost is
   at most $20s^2L$ since the subset has log size $u-O(ML)$.
   The ratio of the current link cap to $Nt^{-4M}(q(1+e))^s$
   is at most $e^{-.02 L^2}$, enough after raising to the draw
   count to beat $\exp(-O(s^2L))$.
3. On a clean state the exception test
   with discrepancy $qe$ removes at most $2q^4N$ low vertices.
   Indeed use the same rank-$s_0$ restart as above on every set
   of order $2\lceil q^4N\rceil$ at log size $u+O(L)$, with
   incoming rate $q$ and inherited cap $4e^{u+C_iL}p^{s_0}$.
   The remaining budget times $q$ is at most $u+C_iL$. The loss
   $O(L^6/u+t^{-1/2}+uqL+e^{-u/2})$ is $o(e)$ since
   $s\le\sqrt u$ and $uq s\le 2L^{-3000}$. Also $q\le e$,
   $1/(q^4N)\le e^{-20s^2L}$, and $t^{-4M}\le q^8$.
   This allows the centered flags and forced deletions at every
   active rank.
4. Every subset of size at least $Nt^{-M}$ has log size
   $h'=u+O((M+3)L)$, receives the next input with rate $q$, and
   retains the necessary ranks. Indeed $h'\ge L^{400}$,
   $r(h')/r(u)=1+O(ML/u)$, the rank limit halves, and the
   inherited caps are at most $4e^{u+C_iL}p^s$. The next $C_{i+1}$
   pays for these and the independence budget. The new rate
   condition follows from $r(u)\le r(h)$ and the preceding rate
   bound. The same checks apply to immediate children before
   cleanup when their order is at least $Nt^{-2}$, with their
   links using the original live parent's caps.

## Uniform transfer of the signed terms

Assume (3) at all later levels. Here and below all weights on one
state use its clock $u$. Put
$$
 P=\sum_{j=3}^a w_jD_j^+,\qquad Q=\sum_{j=3}^a w_jD_j^-,
 \qquad S_*=1+P+Q .
$$
For $a\ge3$ we need
$$
 Q+w_3D_2^-\le L^{-100}(1+P). \tag{4}
$$
For $a=2$ take $P=Q=0$. Only the estimate on $Q$ is required on
immediate children. We detail the constants because a bound with
arbitrary dependence on $d$ would not suffice.

Use the [link identities](pointwise-hierarchy.md#transferring-the-signed-estimates)
on the current set and its descendants. Passing to the neighborhood
of a vertex with relative degree $x=\deg/(qN)$ gives factor $yx$
and measure $y$ times uniform vertex measure. Write $A_j,B_j'$ for
the integrals of the positive and negative parts at rank $j$ there.
Then
$$
 A_j-B_j'=D_{j+1}-y^{j+1}(\operatorname{avg}x^j-1)
 \le D_{j+1}+j y^{j-1}D_2^- . \tag{5}
$$
At any one link retain fractions at least $t^{-3(d+2)}$ with
$x\le2$. On smaller fractions,
$x^j(1+X_j)\le 2t^{-j(3(d+2)-1)+\binom j2}$ for $1\le j\le d$.
The upper test bounds the fraction with $x>1+e$ by
$t^{-4M}N/|W|$ in a prescribed descendant $W$ of the original
live set. Use the trivial bound $2t^{j+\binom j2}$ there.
Two successive passages with a tiny first link cost at most its
$x^{j+1}$ times $2t^{j+\binom j2}$ for a rank-$j$ absolute error.
Thus all these omissions cost less than $t^{-3}$ per list, even
with weights at most $2H$. The same proof allows an initial child
of relative size at least $t^{-2}$. A smaller child has total
weighted negative part at most $2dHt^{-4}$. Up to $3d$ consecutive
retained fractions fit in $t^{-M}$, meaning their product with
$t^{-2}$ is at least $t^{-M}$. The starting order factors are at
most $8Y_i$ and each passage multiplies them by at most two.
For an application at the same set use level $i+1$, and after
$j\ge1$ links level $i+j$. These factors are within the relevant
$Y$ bounds. At each passage the weights with the same index in
the shortened list differ by a factor $1+O(ML/u)$ from those
evaluated at the log order of the subset.

For specificity, at a later level on a descendant, relabel the
weights from rank two there. Relative to the common clock the
edge negative term is at most $3 L^{-200}$ times one plus its
positive higher sum, by (3). Suppose a shortened list on vertex
links has full negative sum bounded by $\delta$ times one plus
the full positive sum. Write $P_*$ for the current positive sum
including rank two, and $B_*=\sum_{j\ge2}w_{j+1} B_j'$ for the
integrated negative sum on links, with indices ending at $a-1$
in a list of length $a$. By (5), weights decreasing in the rank,
and $\sum_{j\ge2}j y^{j-1}\le1$ for $y\le1/16$,
$$
 B_*\le\delta\big(1+P_*+B_*+w_2 D_2^-\big)+t^{-3}.
$$
The full negative sum on the parent is at most
$B_*+2w_2 D_2^-$. Hence one can use $10(\delta+L^{-200})$
at the parent when $\delta\le1/10$. Start at rank two and iterate
at most $d$ times. The bound is below $L^{-180}$ eventually.
At the current level obtain $w_3D_2^-\le 3L^{-200}(1+P)$ by
applying (3) at the next level on the same set, since the other
weights there are smaller. In (5) use $w_3$ in the tangent error
instead of $w_2$. This proves (4) and bounds the sum of integrated
absolute link errors by $5S_*$. Repeating the argument on the
vertex links gives the two-link bound, with
$w=\operatorname{co}(x,z)/(q^2 N)$ the normalized codegree and
$\langle\cdot\rangle$ the sum over oriented edges divided by $qN^2$,
$$
 w_j y^j\langle w^{j-2}|X_{j-2}(W_{xz})-1|\rangle
 \le 40 S_*,\qquad 4\le j\le a . \tag{6}
$$
Here $W_{xz}$ is the common neighborhood. Indeed the new measure
is $y^2$ times the oriented edge measure and the new order factor
is $yw$. All transfer arguments involve only the current graph.

## Checking drift with a capped scale

We give the details of the dependence on the rank in the
[trim and selection calculation](pointwise-hierarchy.md#trims-fluctuations-and-selections).
On a trim put $\Delta=y_0/n$. Use the exact deletion inequality
$D_j'-D_j\le j\Delta y^{j-1}(1-x^{j-1}X_{j-1}(W_v))$ for the
trimmed vertex $v$. Decrease $x$ to $\min(x,1)$ in this upper
bound, retaining the whole neighborhood. This changes the baseline
by at most $j^2\Delta/(qN)$ since $x\ge1-1/(qN)$. The full-list
negative estimate on this link at the decreased factor, with
$j\le d$, gives $\sum_{j\ge3} w_j(D_j'-D_j)\le\Delta$.
This use needs no upper restriction on the degree of the trimmed
vertex.

On each prescribed set used for the moment estimates the upper
test, iterated in the identity
$X_{j+1}=\operatorname{avg} x^j X_j(W_v)$, gives
$X_j\le1+O(d^2 e)$. The product is at most
$(1+e)^{\binom j2}=1+O(d^2e)$ apart from the omissions above.
In particular on a clean state $X_2\le1$, and $w\le1+e$
apart from at most $N^2t^{-4M}$ pairs, by testing each neighborhood
separately (tiny neighborhoods satisfy this directly).
For $a\ge3$ we obtain $X_2\ge1-O(e)$ on the set and on retained
vertex links from the last level, where $Y_{d-2}=10^{-4}$.
Use (3) for large clocks and the direct restart for small clocks,
as detailed below. The tangent inequality for $x^2$ then gives
$X_3\ge1-O(e)$ and
$$
 V=\langle(w-1)^2\rangle\ll e.
$$
For $a\ge4$ the stronger bound $w_4 y^4 V\le 100 S_*$
follows from
$V=X_4-2X_3+X_2+\langle w^2(1-X_2(W_{xz}))\rangle$,
(4), (6), and $X_2\le1$.

To verify the last-level lower bound without any clock exception,
if the subset log size exceeds $t^{1/10}$ then
$r(u)\ge L^{5000}/2$ and $L^{600}/r(u)^2=o(e)$.
For smaller subsets use the unscaled restart estimate from the
small-clock case, $O(L^6/u+t^{-1/2}+uqL)=o(e)$, directly.
All these subset checks use $v=q$.

For clarity, write $Z_j=w^{j-2}X_{j-2}(W_{xz})$.
The fractional pair bound
gives, with expectations taken before cleanup,
$$
 \frac{\mathbb E C_j'}{q^{\binom j2} N^j}
 \le (1-jq+\tbinom j2q^2)X_j+
 \tbinom j2q^2\langle Z_j(w-1)\rangle+
 O\left(d^3(q^2(1-X_2)+q^4+1/N)\right).
$$
Indeed each pair charge is at most
$q^2w+2/N+\pi_x+\pi_z$, where
$\pi_x=2q(q-(1+\deg x)/N)+q^2{\bf1}_{x\in X}$, with $X$ the
forced set. Its mean is at most $2q^2(1-X_2)+2q^6$.
The normalized completion count at a vertex is at most two
by cleanliness, the preceding upper bound and the tiny-link bound.
The average surviving fraction is $(1-q)(1-|X|/N)$, giving the
corresponding lower bound on the expected order power by Jensen.
After normalization, $e^{jq}\le2$,
$|e^{jq}(1-q)^j-1|=O(d^2q^2)$ and the omitted binomial terms
cost $O(d^3q^3)$. Use the identity
$$
 Z_j(w-1)=(w-1)+(w-1)^2\sum_{l=0}^{j-3}w^l
                        +(w-1)(Z_j-w^{j-2}).
$$
The first mean is $X_3-X_2$, the second at most
$2dV+O(t^{-3})$, and (6) controls the third, zero for $j=3$.
Consequently
$$
 w_j(\mathbb E D_j'-D_j)
 \le O(d^5 q^2)\big(S_*+w_j y^j V+w_j q\big),\quad j\ge3.
$$
For rank three with $a\ge4$, interpolate
$y^3V=(y^4 V)^{2/3}(yV)^{1/3}$. The exponent identity
$B_b=1+(1+2B_{b-1})/3$ gives
$w_3 y^3V\le O(L^4 r(u))S_*$, using $e\le L^7/r(u)$.
For $a=3$ use $w_3=L^{-800}r(u)^2$ directly.
Also $w_jq\le uq=o(1)$. With the new clock weights this proves
$$
 \sum_{j\ge3} w_j(u-q)(\mathbb E D_j'-D_j)
 \le O(q^2 L^{12} r(u))S_* . \tag{7}
$$
The edge cost from CenteredCredit
times $y_0^2$ is bounded above by
$O(q^2)(y^2(X_3-1)_++q)$. Interpolate the first term as
$(D_3^+)^{2/3}((X_3-1)_+)^{1/3}$, using the upper bound on
$X_3$ and $w_3$ in the first factor. At $a=2$ use the upper
bound alone. Since $q r(u)^4\le qu=o(1)$, the result is
$$
 y_0^2\,\mathrm{cost}\le O(q^2 L^{600}r(u)^{1-B_a})S_* . \tag{8}
$$

## The account and the terminal state

Use the following budget, with $P,Q$ as in (4),
$$
 g(u)=\frac{L^{-100}}{r(h)^{B_a}}(u/h)^{1/4},\qquad
 F=g(u)(1+y+P-Q).
$$
Use debt $2\tau^2+\max(F,0)/y_0^2$ in
Account.density.
By (4) and its child version the maximum is inactive on all
relevant sets, including before a child alarm. Trims do not increase
debt. Holding $y,D_j$ fixed, the clock change alone releases at
least $(q/(8u))g(u)S_*$. Indeed the weights including $g$ have
logarithmic slopes between $1/4$ and $5/4$, even across the cap
by integration. The negative part in (4) is negligible.
Since $\mathbb E y'\le y$ by the order estimate, (7) is paid
by a vanishing fraction of this release using $qu r(u)\le2L^{-3000}$.
For (8) the ratio is bounded by a constant times
$$
 L^{700} q h r(h)
 (u/h)^{3/4}\left(\frac{r(h)}{r(u)}\right)^{B_a-1}
 \le 2L^{-2300}. \tag{9}
$$
The inequality uses $r(h)/r(u)\le (h/u)^{1/4}$ and $B_a\le4$.
It is the reason the same cap works in every subproblem.

Interior terminal states are impossible by the independence
budget. At the top the final clock $Z$ is in
$[3L^{400},3L^{400}+1]$. If still live and clean, put
$Y=\log(qN)$. The initial order and floor give
$$
 Z-\tfrac12\log H-4\log L\le Y\le Z+2L
$$
since $q|S|\ge e^H$. The surviving two-link bound
$4e^H p e^{-\ell q}$ is at most $qN e^{-L/5}$ by
$4p/\tau\le t^{-1/5}$. We have $X_3\le2$ by the upper test,
$L/2\le-\log q\le L$, $200\log Y\le L$, and
$q\alpha(W)\le Z-f\le 2Y$. Thus the
split terminal estimate
gives $q\alpha(W)\ge Y-24\log Y>Z-f$, a contradiction.

The account therefore gives at the starting set, at rate $q$,
$$
 D_2^-\le L^{-100}r(h)^{-B_a}(1+y_0+P)
 +y_0^2\big(2\tau^2+2/(q|S|)+256Ht^{-2}\big). \tag{10}
$$
The alarm count is at most $2H$. In the interior, returning to
$v$ costs at most $O(d^2\delta)$ in $D_2^-$ and each higher
positive term before weighting, plus a factor $1+O(d^2\delta)$
on the positive terms, where $\delta=L^{500}/r(h)^{B_a}$.
This follows by scaling each normalized count by the rate ratio
to power $\binom j2$ and using $y_0\le1$.
All weights are at most $w_2$, and $w_2\delta=L^{-300}$.
Multiplying (10) by $w_2$, the floor term costs at most
$2h t^{-1/2}L^{-800}$. These estimates prove (3).

At level zero the initial caps give
$X_j\le(p/q)^{\binom j2}$ by successive exposures. Thus
$P=O(d^3 L^{-800}H f/H)=o(1)$.
Divide (10) by $Y_0^2\ge L^{-32}$, using
$r(H)^{4-B_d}=1+o(1)$ and $\tau^2=H^{-1}L^{-8}$.
We obtain $1-X_2\le 1/r(H)^4$ eventually. But the degree
cap gives $X_2\le D/(H-f)$ in contradiction to (2).

## Summing the row losses

Take the proposed log envelope
$$
 H_i=b_i+Lc(v_i)+C\log L+E_i,\qquad E_i=L^{12010}i^9/t^4 .
$$
Through $i\le t^{1/8}$ start with the
[centered row induction](centered-factor.md#from-a-local-loss-to-a-uniform-bound)
in a fixed band such as $1/5$. Its row envelope
uses the same $v_i$ and gives $b_i+Lc(v_i)+O(\log L)$ there. Increase $C$
to cover its constant. For subsequent rows $i+1\le m$,
$t^{1/10}\le H_i\le2(i+1)L\le\sqrt t/L^{4000}$, since
$E_i/i\le L^{12010-40000}$. All backward divisors
$t\exp(H_{l-1}-H_l)$ are at most $b_{l-1}\le H_i$ for $l\le i+1$
by monotonicity of the two extra terms. Consequently every needed
link has the cap in (2), by adjoining the clique and applying
the corresponding earlier bound. The active ranks used in the
proof are below $i$, and for the full local statement
$H_i/(2L)<i$ eventually in this range.

For the next divisor put $s(v)=-\tfrac12\log(1-v)$. Convexity
and $\log(1+1/(i+1))\ge1/(i+2)$ give
$$
 D=t e^{H_i-H_{i+1}}\le b_i/(1+s(v_i)/(i+2)).
$$
Also $D\ge2$ eventually since $E_{i+1}-E_i=o(1)$.
Using $b_i\ge(i+1)(L-\log(i+1)-\log L)$ and
$c(v)+(1-v)s(v)=v/2$, we get
$$
 H_i-D\ge\tfrac12\log(i+1)+(C-2)\log L+E_i .
$$
Here $2H_i/r(H_i)^4=\max(2,2H_i^9 L^{12000}/t^4)
\le 2+E_i$ eventually. Since $\log H_i\le\log(i+1)+\log(2L)$,
increasing $C$ once more makes the divisor admissible in (2).
Induction proves (1). Ceilings introduce no loss in link caps
since the avoiding orders are strictly below the unrounded bounds.

## Scope of the checks

The exact diagnostic
passed in job `capdepth17a`. It checks 198 depths,
24 capped clock triples, three row differences and the link and
variance identities on a cycle, a complete graph minus a perfect
matching and an irregular graph. The growing-depth estimates
and the use of the finite graph lemmas above still need review.
The result keeps the original $4/9$ power for polynomial accuracy
and leaves the leading divisor at $t\sim k^2$ open.

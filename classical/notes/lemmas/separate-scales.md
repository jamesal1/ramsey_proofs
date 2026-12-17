# Separate scales for the clique tests and the signed counts

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Preceding proof](capped-hierarchy.md) · [Regime guide](../../README.md)

**Mathematical draft outside Lean.** Use natural logs. Put
$L=\log t$, $\ell=\log L$, $m=k-2$, $b_0=L$,
$b_{i+1}=b_i+L-\log b_i$, $v_i=\log(i+1)/L$ and
$c(v)=(v+(1-v)\log(1-v))/2$. For an absolute $C$ the proposed
uniform bound is
$$
 R(m+2,t)\le\left\lceil\exp\left(
 b_m+Lc(v_m)+C\ell+\ell^{600}L^{12}m^9/t^4\right)\right\rceil,
 \qquad 0\le m\le\frac{\sqrt t}{L^3\ell^{101}}. \tag{1}
$$
The improvement is in the logarithms and the width of the interval.
The fourth power and the polynomial-accuracy exponent $4/9$ stay fixed.

* Through $t^{4/9}/(L^{4/3}\ell^{70})$ the last term is $o(1)$.
  Through $t^{4/9}/(L^{11/9}\ell^{70})$ it is $o(L)$, so the
  ceiling of $e^{b_m}t^{.06}$ still suffices since $c(4/9)<.06$.
* At $m\sim t^{4/9}$ the log error above $b_m$ is bounded by
  $L^{12+o(1)}$. Polynomial accuracy at equality remains open.
* If $t\sim k^2(\log k)^\gamma$ with fixed $\gamma>6$, the log
  error is $O(L+k(\log k)^{12-4\gamma+o(1)})$. The corresponding
  cubic allowance has power $2-\gamma$ in the logarithm.

We modify the [capped hierarchy](capped-hierarchy.md). The monitor
can test ranks up to order $\sqrt{u/L}$ at remaining clock $u$.
The signed counts can use weights almost as large as $u/L$. The
latter needs a way of ending a run with a relative rate loss close
to $L/h$ at starting clock $h$. We keep the common neighborhoods of
short cliques as extra marked sets, so the terminal estimate works
in the interior too. A very small order factor pays for a larger
rate loss directly.

## Local parameters

Take $t^{1/10}\le H\le\sqrt t/(L^2\ell^{100})$. Write
$$
 p=H/t,\quad A=t/H^2\ge L^4\ell^{200},\quad
 X=L^4H/A^4,\quad f=\tfrac12\log H+20000\ell .
$$
We prove the same local implication
as in the preceding proof for
$$
 2\le D<H-f-2-\ell^{190}(X+L^{2/3}X^{1/3}). \tag{2}
$$
Suppose the graph on $\lceil e^H t/D\rceil$ vertices avoids an
independent $t$-set and every $(s+1)$-clique link has size at most
$e^Hp^s$ for $2(s+1)L\le H$. Use
$$
 d=2+\lceil3\ell\rceil,\quad M=100(d+2)^3,\quad C_i=10+(M+20)i,
 \quad K_i=100^i,\quad Y=10^{-5},\quad Z=L^3\ell^{30}.
$$
For $0\le i\le d-2$ put $a=d-i$, $s_0=\lceil L\ell^8\rceil$ and
$$
 s(u)=L\ell^8\min\{A/(L^4\ell^{40}),\sqrt{u/(L^3\ell^{25})}\},
 \qquad s_i(u)=(1-i/(2d))s(u).
$$
An interior input at $i>0$ consists of a graph on $S$ of size $e^h$,
with $2Z\le h\le H+C_iL$, order factor $0<y_0\le Y$ and rate $v$.
Require $\alpha\le t$, $v\alpha\le h+C_iL$,
$1\le p/v\le1+i/s(h)$, and the two link bounds
$$
 \begin{array}{ll}
 e^{h+C_i L}p^s &s_0\le s\le s_i(h),\\
 K_i|S|p^r/y_0 &2\le r\le a .
 \end{array}
$$
Here $\alpha$ denotes the independence number of the input graph.
The rank counts the vertices of the rooting clique. At level zero
use $h=H$, $y_0=Y$ and the graph in (2). Both bounds hold there
since $|S|p\ge e^H$ and $s(H)L=o(H)$.

For $b\ge2$ set
$$
 B_b=4-2(2/3)^{b-2},\qquad
 W_b(u)=\ell^{-240} L^{-4}\min\{uL^3,A^{B_b}\},\qquad
 w_j=W_{a-j+2}.
$$
Use the [ordered counts](pointwise-hierarchy.md#statement-and-parameters)
$X_j=C_j^{\rm ord}/(q^{\binom j2}N^j)$, $D_j=y^j(X_j-1)$,
zero on empty states. Put $P=\sum_{j=3}^a w_jD_j^+$,
$Q=\sum_{j=3}^a w_jD_j^-$ and $S_*=1+P+Q$. The claim on each
interior input at rate $v$, clock $h$ and factor $y_0$ is
$$
 w_2D_2^-\le\ell^{-30}(1+P). \tag{3}
$$

## Runs and tests

Use the finite session
with $T=t-1$ at the top and $T=\alpha$ in the interior.
At step $j$ write $u=h-jq$, $n=|S|e^{-jq}$, $y=y_0N/n$.
Use floor $\tau=H^{-1/2}L^{-4}$ at the top and $t^{-1/4}$ otherwise.

* At the top use $q=(H-f)/t$ down to clock $[3Z,3Z+q)$.
* In the interior with $y_0\ge t^{-.01}$ use
  $q=v(1-\delta)$, $\delta=L\ell^8/h$. Run down to $[3Z,3Z+q)$
  for $h>t^{1/10}$ and to $[Z,Z+q)$ for $h\le t^{1/10}$.
* For $y_0<t^{-.01}$ and $h>t^{1/10}$ use
  $\delta=L^3\ell^{40}/h$ and $\alpha+1$ steps. The last clock
  exceeds $3Z$ since $v\alpha\le h+C_iL$. For smaller $h$ in
  this case just use the direct restart below.

Here $1/t\le q\le p\le t^{-1/2}$ and
$p/q\le 1+(i+1/2)/s(h)$, since $s(h)\delta=o(1)$ in the
indicated ranges. At all integer ranks $s_0\le s\le s_i(h)$
use [Scale](../../../off-diagonal/Discard/CenteredScale.lean) with
coefficient $\ell^8$, clock height $h$ and usual activation
$1000s^2L\le u$. Its room test follows from
$hqsL^3\ell^{16}=O(\ell^{-16})$. The initial main cap lies in
$[e^{h-10sL},e^h]$. Include all short links in the first
[mark family](../../../off-diagonal/Discard/CenteredTrial.lean).
There are at most $e^{9hs_0}$ marks, and each short allowance
dominates the first main cap. As in
terminal_cap,
the live short allowances are therefore $4K_i n p^r/y_0$.
The live long caps are $4e^{u+C_iL}p^s$ at active ranks.

The largest active rank $\bar s$ is at least $\lfloor s_i(u)\rfloor$
as $1000s(u)^2L\le1000u/\ell^9$ and $s_i(Z)/s_0\to\infty$.
Write
$$
 e=\ell^8L/(10\bar s),\qquad
 e_*(u)=\ell^{40}L^4/\min\{A,\sqrt{uL^3}\}.
$$
Then $d^3 e=o(1)$, $e\ll e_*(u)$ and
$e\gg\ell^8 L^{3/2}/\sqrt u$. At any active rank,
$s\log(p/q)=O(d)$, hence for $c'\ge\ell^8/10$
$$
 s\log((q+c'qL/(2s))/p)\ge .03 L\ell^8 .
$$
This pays every $t^{O(Md)}$ factor. The [weighted test](clique-crossing.md#a-weighted-clique-test)
as in the [previous monitor checks](capped-hierarchy.md#monitor-checks)
with $\lceil4\bar s^2\rceil$ draws bounds the number of centers
above density $q(1+e)$ on any prescribed subset of size at least
$Nt^{-M}$ by $Nt^{-4M}$. Indeed its log size is $u-O(ML)$ or
larger, so the atom allowance $e^{-20\bar s^2L}$ suffices, and
the ratio of the link cap to $Nt^{-4M}(q(1+e))^{\bar s}$ is
at most $\exp(-.02 L\ell^8)$. This gives the full
[Light condition](../../../off-diagonal/Discard/CenteredTail.lean)
as well. For a subprobability of mass $b$ and maximal atom
$\exp(-20\bar s^2L)$ there is nothing to prove if $b\le qe$.
Otherwise divide by $b$. This loses at most $t^2$ in the atom
test because $qe\ge q^2$, and the normalized threshold for
violations is $q+qe/b\ge q(1+e)$. In (2) of the weighted test,
$\log M_0\le2\bar sL$ and the draws cost at most $5\bar s^2L$
in the atom hypothesis. Its required lower ratio after powering
is at least $\exp(-4\bar s^2L)$, contradicting the cap ratio
above if the exceptional set has size at least $Nt^{-4M}$.

For a lower test at incoming rate $q$ on such a subset of log
size $h'=u+O(ML)$, use restart
at rank $s_0$ with coefficient **$4\ell^8$**, rate
$q(1-L^3\ell^{20}/h')$, floor $t^{-1/4}$ and one more step
than its independence number. The coefficient gives excess
at least twice the reduced rate. The last clock is at least
$L^3\ell^{20}/2>1000s_0^2L$ since the independence budget times
$q$ is at most $u+C_iL$. The same room and threshold tests hold
at this rank (the extra rate reduction is $o(1)$). Consequently
$$
 1-X_2\le O(L^3\ell^{20}/u+t^{-1/2}+uq)=o(e).
$$
For the first term divide by the lower bound on $e$ and use
$u\ge Z$, giving $O(\ell^{-3})$. For the last use the room
test at $\bar s$. The same restart applies to an initial interior
input with $q$ replaced by $v$. For $h\le t^{1/10}$ and
$y_0<t^{-.01}$ this proves (3) by $w_2\le h/(L\ell^{240})$.

On a clean state these tests give the exception bound
with discrepancy $qe$ by restarting on sets of order
$2\lceil q^4N\rceil$. We have $q\le e$, $4e\le1$,
$1/(q^4N)\le e^{-20\bar s^2L}$ and $t^{-4M}\le q^8$.
Thus at most $2q^4N$ forced deletions suffice for all active ranks.

## Ending the interior runs

When the horizon exceeds $\alpha$, no state can be live at the
end. Otherwise, in the interior the last clock is in $[Z,3Z+1]$.
If live and clean, then
$$
 u-2L\le\log(qN)\le u+2L,\qquad
 q\alpha(W)\le u-L\ell^8+C_iL\le u-20L .
$$
Every adjacent pair has at most $4K_i n p^2/y_0$ common neighbors.
Dividing by $qN$ gives at most $4K_i p^2/(q\tau y_0)\le t^{-1/5}$
as $K_i=L^{O(1)}$ and $y_0\ge t^{-.01}$. This contradicts
finish_path
with parameter $u-L$. At the top the previous
[split terminal proof](capped-hierarchy.md#the-account-and-the-terminal-state)
works unchanged with last clock $u\in[3Z,3Z+1]$. In particular
$\log(qN)\ge u-\tfrac12\log H-4\ell$, the rank-two cap divided
by $qN$ is at most $4p/(\tau Y)$, and $24\log(u+2L)<2000\ell$.

For the remaining small inputs $h\le t^{1/10}$, $y_0\ge t^{-.01}$,
use only the edge account. The upper test gives $X_3\le2$
on clean states by testing neighborhoods (or use
Test.triangles).
The edge cost
is $O(q^2)$ since $N/n\le4$. Use debt $2\tau^2$ plus a sufficiently
large constant times the remaining step count times $q^2$.
Account.density
and conversion to $v$ give deficit
$O(L\ell^8/h+t^{-1/2}+hq)$. Multiplication by
$w_2\le h/(L\ell^{240})$ proves (3). This ends all small inputs
without calling the next level.

## Transferring short links and signed errors

Now $u\ge3Z$. Assume (3) at later levels. In the
[previous transfer proof](capped-hierarchy.md#uniform-transfer-of-the-signed-terms)
keep relative degrees $x=\deg/(qN)$ up to **$1+e$** in ordinary
link averages. Keep the same lower fraction $t^{-3(d+2)}$.
Discarded contributions are still below $t^{-3}$ per list by
the preceding upper test and the same trivial bounds there.
As before an immediate child below fraction $t^{-2}$ has weighted
negative sum at most $2dHt^{-4}$. In a trim use the actual
neighborhood with its factor reduced by taking $\min(x,1)$.

All needed subsets of size at least $Nt^{-M}$ have log size
$h'=u+O((M+3)L)\ge2Z$. The later level has the required long
ranks since $s(h')/s(u)=1+O(ML/u)$ and the rank multiplier drops
by at least $1/(2d)$. The same comparison and $s(u)\le s(h)$
give the new rate condition at rate $q$. The allowance $C_{i+1}$
covers both the inherited long caps and the independence budget.
These checks use the live parent's caps even for an immediate child.

For the short ranks start at the live set or an immediate child,
of size $N_0$ and factor $y=y_0 N_0/n'$ for $n'=n$ or $ne^{-q}$.
Here $y\le8Y$. After $r$ links the size is
$N'=N_0 q^r\prod x$ and the factor is $z\le y\prod x$.
The roots form a clique. A rank-$b$ link here with $b+r\le a$
is contained in the corresponding original rank-$(b+r)$ link.
Thus its cap is
$$
 4K_i n p^{b+r}/y_0
 \le 8K_i(p/q)^r N'p^b/z\le K_{i+1}N'p^b/z .
$$
Use this for $r=0$ at level $i+1$ and $r\ge1$ at level $i+r$
when at least two ranks remain. Smaller $z$ only relaxes the cap.
In particular a trim needs no upper degree bound. Along an ordinary
chain $z\le8Y(1+e)^d\le16Y$. Apply (3) at $\min(z,Y)$
and multiply by $(z/\min(z,Y))^2$. The additive term costs at
most $256$ and every positive term has degree at least three.
There is no repeated rescaling of the integrated estimates.

Here are details of the constants in the recursion. Comparing
weights at clocks $u,h'$ costs $1+O(ML/u)$ since their log slopes
are between zero and one. Write $\epsilon=1000\ell^{-30}$.
For a shortened list the edge negative term is at most
$\epsilon(1+P_*)$ with $P_*$ its full positive sum. If the
negative sum on the next links is at most $\eta$ times one plus
their full positive sum, the integrated negative sum $B_*$ satisfies,
by (5) of the previous proof,
$$
 B_*\le\eta((1+\epsilon)(1+P_*)+B_*)+t^{-3}.
$$
The full negative sum is at most $B_*+2\epsilon(1+P_*)$.
For $\eta\le1/10$ the new coefficient can therefore be taken as
$(\eta+10\epsilon)/(1-\eta)+10\epsilon$. Starting at rank two,
each step increases the bound by at most $30\epsilon$ while
$\eta\le 30d\epsilon$ since $d^2\epsilon=o(1)$. On the current
set use the next level at the same set to bound $w_3 D_2^-$,
as its higher weights are smaller. The same tangent inequality
with $w_3$ then yields, for $a\ge3$,
$$
 Q+w_3D_2^-\le\ell^{-25}(1+P). \tag{4}
$$
This includes the needed child bound on $Q$. The integrated
absolute bounds (including (6) of the previous proof) and the
trim calculation there follow with the same constants, since
$d\ell^{-25}=o(1)$ and $16Y<1/16$.

## Paying for changes in the counts

Put $J_2=e_*$ and $J_b=e_*^{1/3}W_{b-1}^{-2/3}$ for $b\ge3$.
Two inequalities do the work for $2\le b\le d$:
$$
 W_b(u)J_b(u)\le A\ell^{-66},\qquad
 J_b(u)/J_b(h)\le(h/u)^{5/6}. \tag{5}
$$
For the first let $x=\log_A(uL^3)$. For $b\ge3$ the power of
$A$ after cubing is
$3\min(x,B_b)-2\min(x,B_{b-1})-\min(1,x/2)\le3$.
Up to $B_{b-1}$ it is $x-\min(1,x/2)$, thereafter it increases
to $3B_b-2B_{b-1}-1=3$ and stays there. The remaining factor
before cubing is $\ell^{-200/3}$. At $b=2$ use
$\min(x,2)-\min(1,x/2)\le1$ with factor $\ell^{-200}$.
The second inequality follows by adding log slopes $1/6+2/3$.
Also $q\le J_b$ since $W_b\le u$, $e_*\ge u^{-1/2}$ and
$u\le2H$.

Use the [previous drift calculation](capped-hierarchy.md#checking-drift-with-a-capped-scale)
through its bound for each rank. For clarity the normalized
codegree variance $V$ is $O(e)$ by the **unscaled** lower restart
on the current set and on retained vertex links, and the upper
test on neighborhoods. This avoids any lower bound on $y_0$.
For $a\ge4$, (4) and the two-link estimate again give
$w_4y^4V\le100S_*$. Interpolating with $yV\ll e_*$ gives
$w_3y^3 V\ll W_{a-1}J_{a-1}S_*$. At $a=3$ this last inequality
follows directly from $V\ll e_*$. Thus the two drift bounds become
$$
 \sum_{j=3}^a w_j(u-q)(\mathbb E D_j'-D_j)
 \le O(d^7q^2)(1+W_{a-1}J_{a-1})S_*,
 \qquad
 y_0^2\,\mathrm{cost}\le O(d^3q^2)J_a S_* . \tag{6}
$$
At $a=2$ omit the first inequality since the sum is empty.
For the second, interpolate
$y^2(X_3-1)_+$ using $(D_3^+)^{2/3}$ and
$((X_3-1)_+)^{1/3}\ll e_*^{1/3}$ when $a\ge3$.
At $a=2$ use the triangle upper test alone.

Use the previous debt $2\tau^2+\max(0,g(1+y+P-Q))/y_0^2$ with
$$
 g(u)=\ell^{12} h q J_a(h)(u/h)^{1/6}.
$$
Trims do not increase it. At a clock change the release in the
numerator is at least $qg(u)S_* /(12u)$ by (4) and the log slopes
in $[1/6,7/6]$. As before $\mathbb E y'\le y$. The first cost
in (6) times $g(u-q)$ uses a vanishing fraction of this release
since $uq\le2/A$ and (5) holds. The second uses a fraction
$O(d^3\ell^{-12})(u/h)^{5/6}J_a(u)/J_a(h)=o(1)$.
The alarm count is at most $2H$. Hence at the initial rate $q$
$$
 D_2^-\le g(h)(1+y_0+P)+y_0^2(2\tau^2+2/(q|S|)+256Ht^{-2}).
 \tag{7}
$$
In the interior $w_2g(h)\le2\ell^{-54}$ by (5).
Returning to $v$ increases the edge deficit by at most $y_0^2\delta$.
For the higher terms use
$P(q)\le(1+O(d^2\delta))P(v)+O(d^3w_2 y_0^2\delta)$ by
scaling each count. In both cases
$w_2 y_0^2\delta\le\ell^{-232}$ eventually, using
$y_0^2<t^{-.02}$ in the larger reduction. The floor and other
terms after weighting are $O(\ell^{-240})$. This proves (3).

## The top cost and the row difference

At the top $P=o(1)$ at entry by $X_j\le(p/q)^{\binom j2}$,
$w_j\le H/(L\ell^{240})$ and $f=O(L)$. Since
$(4-B_{d-1})\log A=o(1)$, expanding $J_d$ gives
$$
 Hg(H)\ll \ell^{186}\left(X+L^{2/3}X^{1/3}\right)+o(1).
$$
Indeed, apart from $O(\ell^{186})$ the expression is
$$
 \frac{HL^4}{A\min(A,\sqrt{HL^3})^{1/3}
                     \min(HL^3,A^4)^{2/3}}.
$$
The first two branches $A^4\le HL^3$ and
$A^2\le HL^3<A^4$ give respectively $X$ and $L^{2/3}X^{1/3}$.
When $A^2>HL^3$ it is $L^{3/2}H^{1/6}/A\le H^{-1/3}$.
Divide (7) by the fixed $Y^2$ and use $H\tau^2=L^{-8}$.
The result contradicts $X_2\le D/(H-f)$ in (2).

For the row induction set
$$
 U_i=L^{12}i^9/t^4,\quad
 E_i=\tfrac12\ell^{600}U_i+\ell^{200}U_i^{1/3},\quad
 H_i=b_i+Lc(v_i)+C_1\ell+E_i .
$$
Use the [previous row comparison](capped-hierarchy.md#summing-the-row-losses)
through $i\le t^{1/8}$ and its backward link argument thereafter.
Indeed $E_i/i=o(1)$ uniformly since $i^2/t\le L^{-6}\ell^{-202}$
and $E_{i+1}-E_i=o(1)$ in the induction range. Thus
$t^{1/10}\le H_i\le2(i+1)L\le\sqrt t/(L^2\ell^{100})$
there, and the active ranks are available. The backward divisors
are still at most $b_{j-1}$ since the extra terms are increasing.

Keep the factor $e^{-(E_{i+1}-E_i)}$ in the forward divisor.
Before that factor the divisor is $\asymp iL$, and both powers
in $E_i$ give $E_{i+1}-E_i\ge E_i/i$. Thus for an absolute $c_1>0$,
$$
 H_i-t e^{H_i-H_{i+1}}
 \ge\tfrac12\log(i+1)+(C_1-2)\ell+E_i+c_1 L E_i.
$$
At $H=H_i$ we have $X=O(LU_i)$, so the final term dominates
$\ell^{190}(X+L^{2/3}X^{1/3})$ even when $U_i$ is small.
Take $C_1$ large enough to pay $f+2$ with the first two terms.
This proves the induction. Finally $z^{1/3}\le 1+z/2$ at
$z=\ell^{600}U_i$ gives $E_i\le1+\ell^{600}U_i$, yielding (1).

## Checks and limits


The rational diagnostic
passed in jobs `splitcaps17a` and `splitcaps17b`.
The extended check sampled 2,976 points
on the affine pieces of the cap inequalities, checked the transfer
majorant and row powers, and reused the small-graph identities
from the earlier diagnostic. These checks do not verify the
asymptotic proof. In particular the inherited short marks, signed
transfer and use of the finite session at growing depth need
independent review. At the upper end, the present room test costs
$hq\,sL^3$ before powers of $\ell$, with $s\ge L$. This explains
the remaining restriction near $t=k^2(\log k)^6$.

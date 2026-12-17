# One clock for all clique links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Centered blocks](centered-blocks.md) · [Signed counts](capped-hierarchy.md#uniform-transfer-of-the-signed-terms)

**Mathematical draft outside Lean.** Put $L=\log t$, $\ell=\log L$,
$m=k-2$, $b_0=L$, $b_{j+1}=b_j+L-\log b_j$,
$v_j=\log(j+1)/L$ and $c(v)=(v+(1-v)\log(1-v))/2$.
The proposed endpoint has absolute constants $a,C>0$. Eventually,
simultaneously for $0\le m\le a\sqrt{t/L^3}$,
$$
 \boxed{\log R(m+2,t)\le b_m+C(L+L^9m^9/t^4).}            \tag{1}
$$
The proof gives a more precise version with the same range,
$$
 \log R(m+2,t)\le b_m+Lc(v_m)
          +O\left(\ell\log\ell+L^9m^9/t^4\right).        \tag{2}
$$
The [one-switch refinement](one-rate-switch.md) replaces
$\ell\log\ell$ by $\ell v_m$ uniformly, including the small rows.

* For $t\ge K k^2(\log k)^3$ with one sufficiently large absolute
  $K$, (1) gives $O(L+k/L^3)$ above the ideal log order. At the
  lower end this is $O(k/(\log k)^3)$, with no accuracy parameter
  in the cutoff. The earlier fixed-depth proof lost a power
  $L^\epsilon$ and needed $K_\epsilon$.
* For $m\le t^{4/9}/L$, (2) gives the profile with overhead
  $\exp(O(\ell\log\ell))$. Through any fixed multiple of
  $t^{4/9}/L^{8/9}$ we retain a polynomial factor. For a
  sufficiently small absolute multiple, $t^{.06}$ suffices since
  $c(4/9)<.06$. At $m\sim t^{4/9}$ the error is $O(L^9)$ in
  the logarithm. Polynomial accuracy at equality remains open.

The issue in the [fixed-depth proof](centered-blocks.md#reaching-the-cubic-log-boundary-at-fixed-depth)
was starting a new collection of tests in each neighborhood.
Instead, permit an adaptive change to a link in the original
experiment. Every later marked set has an earlier description
obtained by adding the intervening roots. The probability of a
future alarm, maximized over these changes, controls which
subgraphs may use the next estimate. A second change is to make
the constants in the signed count estimates depend on the distance
from the **top** of the induction. This keeps the first coefficient
bounded as the length of the list increases.

## The local goal

Take
$$
 t^{.44}\le H,\quad A=t/H^2\ge C_0L,\quad p=H/t .
$$
All constants below are absolute. Choose $C_0$ sufficiently large.
For clarity use the following scales, with $B\ge10^9$ a sufficiently
large fixed constant,
$$
 \begin{aligned}
 b_i^*&=B(5/4)^i,\qquad d=\min\{i:b_i^*\ge6\log_2 A\},\\
 W_i&=(A^4/L)2^{-b_i^*},\quad
 \eta_i=2^{-30(i+10)^2},\quad \delta_i=\eta_i^2,\quad Y_i=16^i,\\
 F&=(d+30)L,\qquad q=(H-F)/t,\qquad \tau=t^{-.27}.
 \end{aligned}                                             \tag{3}
$$
Here $d=O(\log\log A)$, so $\exp(O(d^2))=A^{o(1)}$ and $d=O(\ell)$.
We may assume $d\ge3$. We have $W_i\le t^{.48}$, $q\asymp p$,
$Hq\le1/A$, $A^2L=o(H)$ and $s\log(p/q)=o(1)$ for $s=O(A)$.
The basic coefficient identities are
$$
 \frac{W_{i+1}}{W_i}=2^{-b_i^*/4},\qquad
 \frac{W_i}{A W_{i+1}^{2/3}}\left(\frac LA\right)^{1/3}
                         =2^{-b_i^*/6}.                     \tag{4}
$$
In particular the second expression can pay any fixed constant
times $2^{O(i)}\delta_i^{-1}$ by choosing $B$ large enough.

As in LocalDiv,
suppose the order is $N_0=\lceil t e^H/D\rceil$, $2\le D<H$,
and each $(s+1)$-clique has at most $e^Hp^s$ common neighbors
when $2(s+1)L\le H$. We claim that avoidance of an independent
$t$-set implies
$$
 H-D\le C_1(F+HL/A^4).                                      \tag{5}
$$
It suffices to treat $D\le H-F$. In particular all the initial
clique links used below have size at most $N_0p^s$ at rank $s$
(counting all roots). All initial ranks are $O(A)$.

## A controlled experiment

A state has a vertex set $W$ of size $N$, a count $j$ of independent
selections and a count $r\le d$ of link changes. Use
$$
 u=H-jq,\quad n_r=N_0e^{-jq}q^r,\quad y=N/n_r,\quad
 J=\lfloor(H-L^9)/q\rfloor .
$$
Always $\alpha(W)+j\le t-1$. There are three allowed moves.

1. Pass to a proper subset at the same $j,r$.
2. Pass to any subset of the open neighborhood of a vertex in $W$
   and increment $r$, if $r<d$. All roots chosen since any earlier
   state form a clique in that state.
3. When clean ($1+\deg v\le qN$ for all vertices) and $j<J$, use
   the [centered selection](../../../off-diagonal/Discard/CenteredMove.lean)
   and increment $j$. Select a uniform vertex, delete its closed
   neighborhood, delete the forced set and use independent flags
   on the other vertices to give each total deletion probability $q$.
   The forced set is prescribed below with deterministic tie breaking.

Stop at an alarm or below $y=\tau$. At $j=J$ deterministic moves
are still permitted. Every move shrinks the set, and stopping early
is allowed. Only the third move is random.

Use the lists and doublings of [centered blocks](centered-blocks.md#parameters-and-exits)
with the following convention. The rank $s$ of a list counts
**all** roots, including the $r$ already used. Its current test
concerns links of rank $s-r$ in $W$ for $s\ge r$, including the
whole set for rank zero. Its base size is
$B_s(j)=N_0e^{-jq}p^s$. No reference size changes at a deterministic
move.

* For $0\le s\le d+4$ allow $D_*=\lceil L^{4/5}\rceil$ doublings
  on one list for the whole run.
* For $\lceil K_0L\rceil\le s\le\lfloor c_0 A\rfloor$ use the
  blocks $H_b/2<u\le H_b$, $H_b=H2^{-b}$, and
  $D_b=\lceil L2^{-b/4}\rceil$ additional doublings in block $b$.
  A rank is active for $1000s^2L\le u$. There are at most $2L$
  blocks with total allowance below $10L$ doublings.

At block entry with $r_0$ roots list the links of all
$(s-r_0)$-cliques in the entry set. Within the block track their
remaining portions even if their roots disappear. Indeed every
currently tested link is the intersection of the current set with
one such mark, by adding the $r-r_0$ intervening roots. This holds
for any deterministic choices made after seeing earlier selections.
At a change of blocks use the previous end cap before resetting.
An alarm is a violation of a current link bound, tested at the
cumulative allowance including the present block. For the probability
proof one may stop sooner at the first crossing by **any** entry
mark, even a mark no longer used. At a deterministic restriction
all the tracked portions can only decrease.

The constants can be chosen in order. Use a large fixed $K_0$
(for instance $10^6$), a sufficiently small fixed $c_0$, then
$C_0$ sufficiently large that $c_0 A\ge 4K_0L$ and the estimates
below hold. At all unalarmed states
$$
 N\le n_r\exp(O(L^{4/5})),\qquad
 |\mathrm{link}_a|\le n_{r+a}\exp(O(L^{4/5}))
                 \quad(0\le a\le d+4-r).                  \tag{6}
$$
Here and below $n_{r+a}$ uses the same formula even beyond $d$.
For active long ranks the corresponding bound is $n_s t^{10}$
since $(p/q)^s=1+o(1)$. At $y\ge\tau$ the log order is
$u+O((d+3)L)$.

## Uniform tests and the cost of one alarm

At the largest active total rank $\bar s$ let
$e=1000L/\bar s$. Then $e<1/10$ and
$$
 e\ll \frac L{\min(A,\sqrt{u/L})}
       \ll (L/A)(H/u)^{1/2}.                               \tag{7}
$$
The [weighted clique test](clique-crossing.md#a-weighted-clique-test)
at actual rank $\bar s-r$ gives at most $t^{-40}N$ centers
above $q(1+e)$ for any prescribed law on $W$ with largest atom
at most $2t^{50}\exp(-.6u)$. It also gives the Light test with
atom cutoff $\exp(-20\bar s^2 L)$ as in
[separate scales](separate-scales.md#runs-and-tests).
Indeed $(\bar s-r)\log(q(1+e)/p)>400 L$ pays the factor
$t^{40+10}/y$ and the weighted-test slack. Use
$\lceil4\bar s^2\rceil$ draws. Both atom bounds, even after
a factor $t^2$ for normalizing subprobabilities of mass at least
$qe$, pay for the draws and the squared binomial factor.

We detail the unscaled lower test so its use does not depend on
the alarm estimate being proved. On a subset of size at least
$Nt^{-6}$, with log order $h'$, use the
[one-rank coarse restart](centered-blocks.md#verifying-the-tests-without-circularity)
at actual rank $s_0=\lceil K_0L\rceil$ with incoming rate $q$,
reduction $L^4/h'$, floor $t^{-1/4}$ and one more selection
than its independence number. The inherited cap uses active total
rank $s_0+r$ and is at most $e^{h'+20L}p^{s_0}$.
The budget times $q$ is at most $u\le h'+O((d+3)L)$, so the
last clock exceeds $L^4/2$. The threshold $2q(1-L^4/h')$
pays the cap and the additional $10L$ doublings.
The block cost divided by $D_b$ in that separate restart is
$O(K_0/C_0+K_0/\sqrt{C_0})+o(1)$ since $h'q\le2/A$.
The order-exit estimate costs $O(L/C_0)$ in log moment.
Choose $C_0$ large enough for both. Thus on each such subset,
at the original rate,
$$
 1-X_2\le O(L^4/u+t^{-1/2}+uq)=o(e).                       \tag{8}
$$
Here $X_a=C_a/(q^{\binom a2}N^a)$ for $C_a$ ordered
$a$-cliques on the set of order $N$ being tested. Use
$u\ge L^9$, $e\gg L^{3/2}/\sqrt u$ and $uq\le1/A$.
These restarts are separate deterministic implications about
individual graphs. No union of their alarm events is taken.

Apply [few_low](../../../off-diagonal/Discard/CenteredExceptions.lean)
with gap $qe$, sample size $\lceil q^4N\rceil$ and exceptional
fraction $q^8$. The atom cutoff is larger than $1/(q^4N)$,
$q^2\le qe\le q/4$, and (8) supplies the lower bound on every
set of twice the sample size. This gives at most $2q^4N$ forced
vertices with ordinary flag means $O(qe)$. In the terminology
of (2) of centered blocks,
the hit has mean $q$, upper tail at most $t^{-30}$ beyond
$q(1+O(e))$ and variance $O(q^2e)$. This follows by restricting
the tested law to the ordinary vertices, applying the weighted
test and Hoeffding's inequality for their flags, and counting
each forced vertex with constant charge $q$.

For any adaptive policy the probability of any alarm from the
initial graph is at most $t^{-10(d+1)}$. To verify this stronger
precision apply the [single-list calculation](centered-blocks.md#a-block-estimate-for-a-single-list)
with target probability $P\ge t^{-20(d+1)}$. At the short ranks
use the common size parameter $s'=10(d+4)$ in that calculation
regardless of actual rank, including rank zero. At long ranks use
$s'=s$. The following details account for the changes.

* At each entry the log list size is $O(H_b s')$ (use $H$ for
  the short lists). The extra $\log(1/P)$ is negligible beside
  $H_b s'$. For the moving reference $B_s$ with previous doublings,
  $N/B_s\le e^{10s'L}$, $\log B_s\ge u-O(s'L)$. In particular
  the short-list size parameter also covers the change of order
  from taking links.
* For $\rho=e^{-20s'L}$, the omitted page mass costs at most
  $O(tq e^{-10s'L})=o(P)$. Bad tuples cost $O(te^{-L^9/5})=o(P)$.
  Exceptional hits cost $O(tPt^{-30})$ because the pre-move
  integrated page mass is at most $2.2P$ in expectation and the
  hit bound holds conditionally on every good tuple. Deterministic
  moves reveal no new randomness and can only lower the page
  potential. The clock sums still count each selection time once.
* For a long list take $E=1000L/s$. Its two costs are
  $O(c_0 L2^{-b}+\sqrt{1000c_0}L2^{-b/2})$, below $D_b$ for
  sufficiently small $c_0$. For a short list take $E=1$, paying
  $O(s'(1+\sqrt L))=o(D_*)$. Thus no list reaches the target
  probability. There are fewer than $t^2$ lists.

Since every policy can be followed up to the first earlier crossing
as well, the bound applies to the stated current-link alarms.

## Which graphs can use the induction?

Let $R_*$ at a state be the maximum probability of reaching an
alarm by any future policy. A current alarm has value one.
Finite backward induction shows this value cannot increase at
a deterministic restriction or link change, and cannot increase
in conditional mean at a selection. This uses the ability to
choose a different continuation at each outcome. Put
$$
 \rho_i=t^{-10(d+1-i)} .
$$
From $R_*\le\rho_i$, under any policy the probability of ever
having $R_*>\rho_{i+1}$ is at most $t^{-10}$ by stopping this
nonnegative supermartingale. In particular the estimate applies
when a vertex or a smaller set is chosen after inspecting the
current graph. No factor for the number of possible links occurs.

For $0\le i\le d$ consider states with $r\le i$, $y\le Y_i$ and
$R_*\le\rho_i$. Set $D_j=y^j(X_j-1)$, zero for the empty graph
(here the subscript denotes rank). Use $w_j=W_{i+j-2}$ for
$2\le j\le d-i+2$, and put
$$
 P_i=\sum_{j\ge3}w_jD_j^+,\qquad Q_i=\sum_{j\ge3}w_jD_j^- .
$$
All rank sums end at the indicated list length. We prove
$$
 W_iD_2^-\le\delta_i(1+P_i).                              \tag{9}
$$
If $y<\tau$, the left side is at most $t^{-.06}$, negligible
even compared with $\delta_d=A^{-o(1)}$. At $i=d$ use
$W_dY_d^2\le A^{-2}16^{2d}/L=o(\delta_d)$.

For the downward induction assume (9) at all later levels.
At level $i<d$ run the following policy from an input of (9).
Stop on $y<\tau$, $y>4Y_i$ or $R_*>\rho_{i+1}$. Otherwise trim
one vertex with closed degree at least $qN$, if available, and
select when clean. The probability of exiting above $4Y_i$
before the other stops is at most $t^{-10}$ by the
[order estimate](centered-blocks.md#parameters-and-exits)
applied to $y/Y_i$, which starts at most one. The log moment
cost is $O(L/C_0)$ as in the coarse restart. A child before
cleanup has $y'\le8Y_i$.

A clean last state at $j=J$ is impossible before these exits.
Indeed $\log(qN)\ge u-(r+1)L$ since $qN_0\ge e^H$,
while $q\alpha(W)\le u-F$. The upper log size is at most
$u+2L$, and the edge common-neighbor cap divided by $qN$
is at most $q\exp(O(L^{4/5}))/\tau\le t^{-1/5}$ by (6).
Apply finish_path
with parameter $u-(r+1)L$. The $dL$ in $F$ pays for all
intervening roots, even in the last subproblem.

## Absolute counts and transfer

Here are details needed because a link can be much smaller than
the starting set. In an unalarmed state, for every prescribed
subset $U$ of the link of an additional $b$-clique put
$z=|U|/n_{r+b}$. We use only $r+b+j\le d+4$.
Uniformly for $1\le j\le d+2$ within this range,
$$
 z^j X_j(U)\le 2^{\binom j2}z^j+t^{-10}.                  \tag{10}
$$
First, successive exposures using (6) give the crude bound
$z\exp(O(d L^{4/5}))=z\,t^{o(1)}$ for the left side.
If $z<t^{-20}$ this suffices. Otherwise the uniform measure
on $U$ has atom below $e^{-.6u}$. Thus except on at most
$t^{-40}N$ vertices of the original state, the next link has
size at most $(1+e)q|U|$. For the exceptional fraction relative
to $U$, one must account for its being a link. Apply the weighted
test **inside the link** using the active total rank $\bar s$
and actual rank $\bar s-r-b$. Its cap is still $n_{\bar s}t^{10}$,
its ratio to $|U|p^{\bar s-r-b}$ is at most $t^{30}$, and the
same threshold pays this ratio and $t^{40}$. This gives at most
$t^{-40}|U|$ exceptions in $U$ itself. Equivalently one may
apply the test directly in $U$. At the next exposure use the
absolute factor $z'=z\,\deg_U(v)/(q|U|)$. The exact recursion is
$z^j X_j=z\,\operatorname{avg}_v (z')^{j-1}X_{j-1}(U_v)$.
The exceptional contribution is $t^{-40+o(1)}$ by the crude
bound. The accumulated small-set and exceptional errors are
$t^{-20+o(1)}$, since every factor $z$ along a chain is at most
$\exp(O(L^{4/5}))$, and the ordinary product is bounded by
$2^{\binom j2}z^j$. This proves (10). For uses inside a single
additional vertex link, $\bar s-r-b$ is positive since $d=o(L)$,
as it is throughout the calculation.

We spell out the negative-part transfer. Write $P_i^*=P_i+W_iD_2^+$.
At an input of (9) where (9) is already proved, the companion
estimate is
$$
 \sum_{j\ge2}(i+j)w_jD_j^-\le\eta_i(1+P_i^*).              \tag{11}
$$
It holds trivially below the floor and at the last level by the
bounds following (9). At a running state $y\le4Y_i$,
$R_*\le\rho_{i+1}$, we first show
$$
 W_{i+1}D_2^-\le\delta_{i+1}(1+P_i),\qquad
 \sum_{j\ge3}(i+j)w_jD_j^-\le\eta_i(1+P_i).               \tag{12}
$$
The first uses (9) on the same state at $i+1$, where all higher
weights are smaller. The second and (11) use the following
common calculation.

Integrate over vertex links with measure $y$ times uniform
vertex measure and new factor $yx$, $x=\deg(v)/(qN)$.
For $x\le2$ the factor is at most $8Y_i\le Y_{i+1}$ and the
risk cannot increase. For $x>2$ the exceptional fraction is
at most $t^{-40}$, with all absolute weighted contributions
below $t^{-30}$ in total by (6) and the crude count above.
Use the identity
$$
 \int D_{j-1}(\mathrm{link})=
 D_j-y^j(\operatorname{avg}x^{j-1}-1)
 \le D_j+(j-1)y^{j-2}D_2^- .                             \tag{13}
$$
Let $B_-$ be the integrated left side of (11) at $i+1$.
The coefficients there are exactly $(i+j)w_j$ on rank $j-1$.
If $G$ is either $W_i$ for (11) or $W_{i+1}$ for (12), then
$$
 \sum_{j\ge3}(i+j)(j-1) w_j y^{j-2}/G\le 2^{10(i+2)}=:T_i .
$$
Indeed the first term is at most $8(i+3)16^i$, and each
successive weight ratio is $2^{-b^*_{i+j-2}/4}$, enough for
a geometric tail even at $4Y_i$. Hence
$$
 B_-\le\eta_{i+1}(y+P_i+B_-+T_i G D_2^-)+t^{-30}.
$$
This follows by bounding the unweighted positive sum integrated
on the links by (13) plus their negative sum. The negative sum
on the left of (12) is at most $B_-+T_i G D_2^-$, again by
(13). For (11) include also $(i+2)W_iD_2^-$.
Use the first part of (12) or (9), respectively. The ratios
$\eta_{i+1}/\eta_i=2^{-30(2i+21)}$ and $\delta_i=\eta_i^2$
leave both conclusions with slack. Thus (12) is available
before proving (9) at $i$, and (11) follows after it.

The same calculation bounds the integrated absolute sum on links
by $O(1+P_i)$ using (12). Repeating on ordinary links with (11)
also gives, for $j\ge4$,
$$
 w_j y^j\left\langle w^{j-2}|X_{j-2}(W_{xz})-1|\right\rangle
 \le 2^{O(i+1)}(1+P_i).                                  \tag{14}
$$
Here $w=\mathrm{co}(x,z)/(q^2N)$, $W_{xz}$ is the common
neighborhood, and brackets sum on oriented edges divided by
$qN^2$. Indeed the composed measure is $y^2$ times that edge
measure, with order factor $yw$. The first integration of a
constant costs $y\le4Y_i$. Links below the floor contribute at
most $t^{-.06+o(1)}$ to the second integrated absolute sum
by (10) and (13), or directly by counting the absolute
clique term and the baseline separately. For the latter,
$\operatorname{avg}x^{j-1}$ on the small link is bounded
after scaling by using the same ordinary and exceptional split
as in (10). For $z<t^{-20}$ use $zx\le\exp(O(L^{4/5}))$
and keep the outside factor $z$. A first exceptional vertex
costs $t^{-40+o(1)}$ before the weights by (6).

## Drift with the same weights at every time

During the level-$i$ run put $S=1+P_i$ and use
$$
 g_i(u)=\frac{\delta_i}{100 Y_i W_i}\sqrt{u/H},\qquad
 \mathcal D=g_i(u)(1+y+P_i-Q_i).
$$
Use the signed expression even on exit children. Subtract it
from the edge credit
$$
 \mathcal C=\frac{qN^2-C_2-2N}{q n_r^2(1-16jq^2)}
$$
where $C_2$ counts oriented edges and $j$ here is the selection
time. Its denominator factor lies in $[1/2,1]$ since $tq^2\le1/A$.
The use of the absolute reference $n_r$ just rescales the credit
by a constant during the run. The time factor uses the global
selection time. The finite one-step proof only needs its current
value and the next one.

Before selecting at a clean state, also stop if
$\mathcal C\le0$. This is a free exit because (12) implies
$1+y+P_i-Q_i\ge0$. Thus the positivity hypothesis of
credit drift
always holds at a selection. The same free stop at nonpositive
credit applies to the coarse restart used in (8), where there is
no signed debt. Neither stop is needed in the larger tree used
to define the maximum alarm probability.

For a trim choose a subset of the removed vertex's neighborhood
of size $\lfloor qN-1\rfloor$. Its factor is $y'=y(1-O(1/(qN)))$.
It is a permitted link change. The deletion inequality of the
[trim calculation](pointwise-hierarchy.md#trims-fluctuations-and-selections)
bounds the increase of $P_i-Q_i$ by
$$
 \frac1{n_r}\left[-\sum_{j\ge3}j w_jD_{j-1}(\mathrm{subset})+o(1)\right].
$$
Indeed using the subset lowers the subtracted clique count,
and $qN$ dominates the rounding error even after all weights
and powers of $y$. In (11) on that link the coefficient $i+j$
dominates $j$ on negative terms. The positive terms have
coefficient at least three in the displayed sum. The bracket
is therefore at most $\eta_{i+1}+o(1)<1$. The decrease of $y$
pays for this and the edge credit cannot fall.

Hereafter use $j$ for clique rank. At a clean state $X_2\le1$,
$X_3\le1+O(e)$ by the weighted test on neighborhoods, and
$X_3\ge1-O(e)$ by (8) on the whole set and vertex links and
$\operatorname{avg}x^2\ge X_2^2$. Links smaller than $Nt^{-6}$
cost $o(e)$ in these estimates by the trivial edge-density bound.
Also $w\le1+e$ outside $t^{-40}N^2$ pairs by the same test.
Thus $V=\langle(w-1)^2\rangle\ll e$, since
$\langle w\rangle=X_3$, $\langle1\rangle=X_2$ and $w\le1/q$.
If the list reaches rank four then
$$
 w_4 y^4 V\le 2^{O(i+1)} S.                               \tag{15}
$$
Indeed use $V=X_4-2X_3+X_2+\langle w^2(1-X_2(W_{xz}))\rangle$,
(12), (14), $X_2\le1$, and $y\le4Y_i$.

We specify where dependence on the full depth is harmless.
For the selection before cleanup the required estimates are
$$
 \begin{aligned}
 \mathrm{cost}_{\rm edge}
   &\le O(q^2)\big[e^{1/3}W_{i+1}^{-2/3} S
                            +q(4Y_i)^2\big],\\
 \sum_{j\ge3} w_j(\mathbb E D_j'-D_j)
   &\le q^2\big[\exp(O(d^2)) S+C w_3 y^3 V\big].           \tag{16}
 \end{aligned}
$$
The first follows from the edge bill,
the forced-set bound and
$y^2(X_3-1)_+\le(D_3^+)^{2/3}O(e^{1/3})$. In the normalized
bill the vertex correction is $O(y^2/(qN))$ and the forced term
is $O(y^2q^4)$, both covered by the $q^3(4Y_i)^2$ term.
For the second use the [fractional pair estimate](capped-hierarchy.md#checking-drift-with-a-capped-scale).
We give the bounds that replace its assumption $d^3e=o(1)$.

* The normalized completion at any vertex, multiplied by $y^{j-1}$,
  is at most $2^{\binom{j-1}2}y^{j-1}+t^{-10}$ by (10) and
  cleanliness. Thus the nonnegative pair corrections with mean
  at most $2q^2(1-X_2)+2q^6$ contribute after weighting at most
  $q^2\exp(O(d^2)) S$, using $w_3y^2(1-X_2)\le S$.
  In this step the additional factor $y$ comes from normalizing
  the fixed vertex. The $2/N$ term is negligible.
* With $Z_j=w^{j-2}X_{j-2}(W_{xz})$ the remaining pair term,
  before multiplying by $w_j y^j\binom j2 q^2e^{jq}$, is the
  mean of
  $$
   Z_j(w-1)=(w-1)+(w-1)^2\sum_{l=0}^{j-3}w^l+
                         (w-1)(Z_j-w^{j-2}).
  $$
  Its first mean is $X_3-X_2$, controlled by (12) and $P_i$.
  On ordinary pairs the last term is controlled by (14), and
  the middle term costs at most $2^j V$. At rank three the
  last vanishes and the middle is exactly $V$, with an absolute
  coefficient. At higher ranks use (15). Exceptional pairs cost
  $o(1)$ after weighting inside this estimate. Indeed
  $yw\le\exp(O(L^{4/5}))$ by (6), the absolute completion
  $(yw)^{j-2}X_{j-2}$ is $t^{o(1)}$, and the remaining factors
  cost at most $w_j O(1/q)$ against exceptional edge mass
  at most $t^{-40}/q$.
* The baseline survival terms are bounded as in the same pair
  estimate. Jensen gives the order power at least
  $(1-q)^j(1-2q^4)^j$. The difference from the pair truncation
  costs $O(j^3q^3)$, and $|e^{jq}(1-q)^j-1|=O(j^2q^2)$
  multiplies $D_j$. Apply (10), (12) and $qW_i=o(1)$.
  Summation over all ranks is included in $\exp(O(d^2))$,
  except for the single displayed rank-three variance term.

Since $\mathbb E y'\le y$, the clock change alone releases at
least $q g_i(u) S/(4u)$ by (12). For the edge cost in (16),
the ratio of its first term to this release is at most
$$
 C' Y_i\delta_i^{-1}
 \frac{W_i}{A W_{i+1}^{2/3}}(L/A)^{1/3}(u/H)^{1/3}.
$$
Here and below $C'$ may depend on the fixed monitor constants,
all chosen before $B$. The ratio is below $1/10$ by (4) with
large enough $B$. The extra $q$ term costs $o(1)$ of the
release by $qW_i\le t^{-.02}$ and $\delta_d^{-1}=t^{o(1)}$.

Multiply the second line of (16) by $g_i(u-q)\le g_i(u)$.
The first term costs a fraction $O(\exp(O(d^2))/A)=o(1)$.
When rank four is present, (15) gives
$$
 w_3 y^3V=w_3(y^4V)^{2/3}(yV)^{1/3}
 \le 2^{O(i+1)} W_{i+1} W_{i+2}^{-2/3} e^{1/3} S .
$$
Its release fraction is at most
$2^{O(i+1)} C' 2^{-b_{i+1}^*/6}(u/H)^{5/6}$, again below
$1/10$. If the list ends at three then $w_3=W_d\le A^{-2}$
and the crude variance bound suffices. These estimates use
$qu\le(u/H)/A$ and (7). Thus $\mathcal C-\mathcal D$ cannot
fall in conditional mean before the exit tests.

At the floor the signed net is at most $2\tau^2$ because
$Q_i\le dW_i\tau^3=o(1)$. At either of the other exits use
$y\le8Y_i$ and $Q_i\le W_i\exp(O(d^2))$ to bound the net above
by $\exp(O(d^2))$ even without the next graph's link tests.
Both exit probabilities are at most $t^{-10}$. Finite stopping
and the initial credit formula therefore give
$$
 W_iD_2^-\le
 \frac{\delta_i}{100Y_i}(1+Y_i+P_i)+
 O\left(W_i[\tau^2+t^{-10}\exp(O(d^2))+Y_i/(qn_r)]\right)
 \le\delta_i(1+P_i).
$$
For this inequality we need only consider an initial deficit.
The denominator discount then helps the main term and costs
at most two on the vertex correction. Since $u\ge L^9$, the
vertex correction is negligible. This proves (9), then (11),
and completes the downward induction.

## From the top level to the rows

At the initial graph $y=1$, $R_*\le\rho_0$ and the original
caps imply $X_j\le(p/q)^{\binom j2}$ by successive exposure.
Hence $P_0\le O(W_0 F/H)$ by summing
$j^2 W_{j-2}/W_0$ and using $d^2 F/H=o(1)$.
Applying (9) at zero gives $1-X_2\le O(L/A^4+F/H)$.
The degree cap gives $X_2\le D/(H-F)$, proving (5).

Let $m_0=\lfloor t^{4/9}/(L\ell^{70})\rfloor$.
Through $m_0$ use [centered blocks, (1)](centered-blocks.md).
The extra term there is at most $\ell^{-30}$ in this range.
For all rows use heights
$$
 H_j=b_j+Lc(v_j)+C_2\ell+
 C_3\left[\ell\log^+(j/m_0)+U_j\right],\qquad
 U_j=L^9j^9/t^4 ,
$$
where $\log^+(x)=\max(0,\log x)$ for $x>0$, zero at zero.
Increasing the early heights is harmless. For $j\ge m_0$,
$j+1\le a\sqrt{t/L^3}$, we have
$t^{.44}\le H_j\le2(j+1)L$ and $H_j\asymp jL$.
Indeed $U_j/j\le a^8/L^3$ and all added increments are $o(1)$.
Take $a$ small enough that $t/H_j^2\ge C_0 L$.
The forward divisor $D=t\exp(H_j-H_{j+1})$ is at least two
and at most $b_j$. By the [row difference](small-row-profile.md#the-local-price)
or directly from $1-e^{-z}\ge z/2$ at small $z\ge0$,
$$
 H_j-D\ge c_* C_3 L(\ell+U_j)
$$
for absolute $c_*>0$, since
$\log(1+1/j)\ge1/(2j)$ and $U_{j+1}-U_j\ge9U_j/j$.
This pays (5) strictly for sufficiently large $C_3$, as
$F=O(\ell L)$ and $H_j L/A^4=O(LU_j)$.
All earlier backward divisors are at most $b_{l-1}\le H_j$,
by monotonicity of the additions. Thus all required clique links
have the local caps by adjoining their roots and using the earlier
rows. The ranks actually tested are $O(A)=o(j)$. For the
full local hypothesis, $2(r+1)L\le H_j$ implies $r\le j$
by the same height bound.
Integer avoiding orders are strictly below the real orders
before rounding. This proves the row induction.

Finally, $m_0\sim t^{4/9}/(L\ell^{70})$ and
$m/(t^{4/9}/L)=U_m^{1/9}$. Thus
$\ell\log^+(m/m_0)=O(\ell\log\ell+U_m)$ by maximizing
$\ell\log x-x$ for $x\ge1$. This proves (2) and (1), absorbing
the negligible rounding error. Since $t/(\log t)^3$ is eventually
increasing, a single sufficiently large $K$ in
$t\ge K k^2(\log k)^3$ ensures the range, and
$L^9m^9/t^4\le a^8m/L^3$.

## Checks and remaining questions

The exact diagnostic
passed in job `shclock17a`. It checked 3,409 root and
mark identities, a 1,197-state adaptive example with initial alarm
risk $1/2$, 648 overlapping-mark credits, the two coefficient
ratios and clock comparisons, and three earlier graph identities.
The finite example tests the risk argument on a synthetic alarm.
These checks do not establish the asymptotic theorem. The shared
lists, absolute weighted estimates and signed induction need
independent review. The constants are asymptotic and have not been
optimized. Neither polynomial accuracy at $m=t^{4/9}$ nor the
ideal leading coefficient at $t\sim k^2$ follows.

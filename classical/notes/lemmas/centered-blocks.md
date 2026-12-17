# Centered tests with several doublings per block

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Proof flow · [Separate scales](separate-scales.md) · [Renewal](renewed-marks.md) · [Signed crossing](centered-hits.md#signed-crossing-calculation)

**Mathematical draft, outside Lean.** Let $L=\log t$, $\ell=\log L$,
$m=k-2$, $b_0=L$, $b_{i+1}=b_i+L-\log b_i$, $v_i=\log(i+1)/L$,
$c(v)=(v+(1-v)\log(1-v))/2$. The proposed bound for an absolute $C$ is
$$
 R(m+2,t)\le\left\lceil\exp\left(
 b_m+Lc(v_m)+C\ell v_m+\ell^{600}L^9m^9/t^4\right)\right\rceil,
 \qquad m\le\frac{\sqrt t}{L^{3/2}\ell^{101}}. \tag{1}
$$
This reaches every fixed $\gamma>3$ at $t\sim k^2(\log k)^\gamma$,
with log error $O(L+k(\log k)^{9-4\gamma+o(1)})$. At the fourth-power
transition the last term is $o(1)$ for $m\le t^{4/9}/(L\ell^{70})$,
and $o(L)$ for $m\le t^{4/9}/(L^{8/9}\ell^{70})$. In the latter
range the factor $t^{.06}$ suffices. At $m\sim t^{4/9}$ the
allowance is still $L^{9+o(1)}$ in log order.

The key issue is to use both improvements on the same histories.
Charging all doublings at once gives room for a loss of order
$L$ in the log of a clique-link cap. Subtracting the mean hit
probability before the sampling estimate lets us take rank
nearly $t/H^2$. Renewing the list every time the clock halves
avoids an additional harmonic sum. We give the probability argument
explicitly since the old single-alarm Lean package does not include
this change.

## Parameters and exits

Use the [local setup](separate-scales.md#local-parameters), with
$t^{1/10}\le H\le\sqrt t/(\sqrt L\,\ell^{100})$,
$p=H/t$, $A=t/H^2\ge L\ell^{200}$. Retain $d,M,Y,Z,s_0$,
the levels $i$ with $a=d-i$, input height $h$, rates $v,q$, order
floor $\tau$, and the same horizons. Write $u=h-jq$,
$n=|S|e^{-jq}$ at step $j$, $N$ for the current order.
In the input caps and rank limits replace
$$
 C_i=10+(M+200)i,\quad K_i=\exp(3iL^{4/5}),\quad
 s(u)=\min\{A/\ell^{32},\sqrt{u/(L\ell^9)}\},\quad
 s_i(u)=(1-i/(2d))s(u).
$$
Thus $K_i=t^{o(1)}$, $C_i=O(\ell^4)$,
$s_i(Z)/s_0\to\infty$ and $s(H)L=o(H)$. Use the same
$\alpha v$ and $p/v$ conditions. In particular
$p/q\le1+(i+1/2)/s(h)$, since the old rate adjustments times
$s(h)$ are $o(1)$. Require $N\le4n$ and use the following live caps.

* Each integer long rank $s_0\le s\le s_i(h)$ is active while
  $1000s^2 L\le u$. At the beginning of each block
  $h_b/2<u\le h_b$, $h_b=h2^{-b}$, list the links of all live
  $s$-cliques and keep following the sets until block exit or
  deactivation, even if their roots disappear. Their allowance
  starts at $e^{h+C_iL}p^s$ times the order decay and all previously
  allowed doublings. In block $b$ allow
  $D_b=\lceil L2^{-b/4}\rceil$ more doublings. There are at most
  $2L$ blocks and $\sum D_b<10L$. Consequently the current
  caps are at most $e^{u+(C_i+10)L}p^s$.
* For each rank $2\le r\le a$ use **one list for the run** and
  $D=\lceil L^{4/5}\rceil$ doublings, starting at
  $\min(|S|,K_i|S|p^r/y_0)$. The live caps are at most
  $2^D K_i n p^r/y_0$.

Track reference sizes with decay $e^{-q}$ per selection. At an
exit step test against the old block's end allowances before
resetting. A surviving clique in the next list belonged to the
preceding list, so passage between blocks is deterministic.
Stop at the first exceeded allowance, with fixed tie breaking.
Selections and flags are as in the [centered move](../../../off-diagonal/Discard/CenteredMove.lean),
with independent flags. Trims delete one vertex at a time.
At a selection let $f_v$ be the deletion indicator on ordinary
vertices and the constant $q$ on forced deletions. Then
$\mathbb E f_v=q$ and survival is bounded by $1-f_v$.

The order exit $N>4n$ has probability below $t^{-10}$.
Indeed the stopped ratio $N/n$ is a supermartingale. Before exit
its upward increment is at most $8q$ and the conditional second
moment of the increment is $O(q^2)$, since the closed center
removes at most $qN$, the forced set at most $2q^4N$, and the
independent flags have means at most $2q$ and $Nq\gg1$.
Trims only lower the ratio. For $\lambda=10L$ use
$e^x\le1+x+2x^2$ for $x\le1$ on each scaled increment, then
iterate up to the stopped time. The log moment cost is
$O(\lambda^2 hq)=o(L)$ since $hq\le2/A$. This proves the assertion,
including an overshoot. A child before cleanup has order at most
$8n'$ with $n'=ne^{-q}$.

## A block estimate for a single list

Suppose a list with rank parameter $s$ starts in a block of
height $h_b$, log list size $O(h_b s)$ and relative reference
size $B$ satisfying $B\ge\exp(u-O(sL))$, $N/B\le e^{10sL}$.
For short ranks take $s=r$ and $h_b=h$ for this paragraph,
allowing the entire remaining clock. These size bounds follow
from the preceding allowances and $N\le4n$.
Suppose for laws $\nu$ on the current set with largest atom
$\le e^{-.6u}$ the random hit $F=\sum_v\nu_v f_v$ satisfies
$$
 \mathbb EF=q,\qquad
 \Pr(F>q(1+C_* E))\le t^{-30},\qquad
 \mathbb E(F-q)^2=O(q^2 E),                         \tag{2}
$$
where $0<E\le1$ is fixed for the list and $C_*$ absolute.
All hypotheses are pre-move tests. Other exits can stop the list
at any time.

Let $P$ be the probability the list records the first alarm, and
$D$ its allowed number of doublings. For $P\ge t^{-6}$ we claim
$$
 D\ll h_b q s L+s\sqrt{h_b q L E}+o(1).              \tag{3}
$$
For a single list spanning the whole clock replace the second
term by $s\sqrt{h q L^2 E}$. The constants are absolute.

Use the [recorded mark](renewed-marks.md#paying-for-all-doublings-with-one-label)
with prior and posterior probabilities $\pi_e,\pi'_e$ at a move,
and null if no record in this list. Lists depend on the entry
history. Conditional entropy at entry for conditional probability
$z$ is at most $z(1+\log(1/z)+O(h_b s))$. Averaging and using
$h_b\gg L$ gives the entropy budget
$I=\sum_*\mathbb E\sum_e\pi_e\Phi(\pi'_e/\pi_e)=O(Ph_b s)$,
where $\Phi(x)=x\log x-x+1$ and $\sum_*$ includes active histories
weighted by their probabilities. Each mark has weight $w_e$
starting at one. Halve it whenever $w_e|S'_e|\ge2B'$ with
$B'=Be^{-q}$, including at an alarm before cleanup. One halving
suffices per move, since sizes cannot grow and $e^q<2$.
Before an alarm no mark has had $D$ halvings, and a recorded
mark has exactly $D$ including the last move. A cap may be
tested with equality counted as an alarm.

Set $h_v=\sum_{e:v\in S_e}w_e\pi_e$, and use **the old weights**
also for $h'_v$ with the posterior and pre-move page sets.
Use the [signed page potential](centered-hits.md#signed-crossing-calculation)
$\sum_v\Psi(h_v)/B$ with $\rho=e^{-20sL}$,
$\Psi(0)=0$, $\Psi'(x)=1+\gamma\log((1+\rho)/(x+\rho))$,
$\gamma=1/(400sL)$. Its derivative is between one and $1.1$.
Each halving drops the potential by at least $\pi'_e$ since
$w_e|S'_e|/(2B')\ge1$, even for overlapping marks. Conditional
expectation therefore credits $DP$ in total. Initial potential
is at most $1.1P$ in expectation, terminal potential at least $P$
after the record's last halving. Use $1-q\le e^{-q}$ to telescope
the tangent inequality, keeping the terminal state before cleanup.
As in (5) of the signed proof this bounds $.8DP$ above by
$$
 \mathcal E\left[f_v(1-h'_v/h_v)
       -(\gamma/128)(1-f_v)Y_v^2\right]+o(P),\qquad
 Y_v=\min(1,|1-h'_v/h_v|).
$$
Here $\mathcal E$ integrates over the moves and eligible pages
$h_v\ge\rho$ of mass $\Psi'(h_v)h_v/B$. The omitted positive
contribution is $O(tq\rho e^{10sL})=o(P)$. The integrated mass
per step is at most $2.2P$ from $w_e|S_e|<2B$.

Sample $k_u=\lfloor u/(1000sL)\rfloor$ marks through this page
with probabilities $w_e\pi_e/h_v$ on incident marks. The tuple
argument applies unchanged, since $w_e\le1$. In detail the page
density given the tuple is proportional to $\Psi'(h_v)h_v^{1-k_u}$
on common eligible pages. Normalizers below $B e^{-u/5}$ cost
at most $e^{-u/5}$ mass. The other atom bounds are
$1.1\rho^{-k_u}e^{u/5}/B\le e^{-.6u}$.
Use the signed sample mean $G$ of $1-\min(\pi'_e/\pi_e,2)$,
its through-page mean $m_v$ and mean clipped excess $Z_v$
as in (6) of the signed proof. The same identities give
$$
 \mathcal E Z_v=O(I),\quad \mathcal E k_u(G-m_v)^2=O(I),\quad
 \mathcal E f_v(1-h'_v/h_v)\le\mathcal E(F-q)G+q\mathcal E Z_v .
$$
In the last expression $F$ uses the tuple's conditional page law.
The weight in both entropy bounds is controlled by
$w_e|S_e|/B\le2$ and the same weights occur on both sides of
the posterior update. Drop bad tuples and exceptional hits at
cost $o(P)$. On the rest $|F-q|\ll q$, so the
[finite page inequality](../../../off-diagonal/Discard/CenteredHits.lean)
with $\delta=\gamma/128$ absorbs the $m_v$ term by the negative
quadratic plus $O(qI+P h_b q sL)$, exactly as in the signed proof.
For the noise $G-m_v$, Cauchy costs
$$
 O\left(\sqrt{I\,P q^2 E\sum_j 1/k_u}\right).
$$
The sum of $q/k_u$ is $O(sL)$ within a block and $O(sL^2)$
over the whole clock by integrating $1/u$. This proves (3).

## Verifying the tests without circularity

First prove the coarse restart on a subset of log size
$h'=u+O(ML)$, incoming rate $q$, using only the inherited rank
$s_0=\lceil L\ell^8\rceil$ cap. As in
[separate scales](separate-scales.md#runs-and-tests), use rate
$q'=q(1-L^3\ell^{20}/h')$, horizon $\alpha+1$ and floor $t^{-1/4}$.
The last clock is at least $L^3\ell^{20}/2>1000s_0^2L$.
The rank stays active throughout. Use **no forced set** and the
independent flags on all vertices of the clean graph. The
[weighted test](clique-crossing.md#a-weighted-clique-test) with
$\lceil4s_0^2\rceil$ draws gives density at most $2q'$ for
all but a fraction $t^{-40}$ of centers at the laws in (2).
Indeed $s_0\log(2q'/p)\gg L\ell^8$ pays the inherited
$O((M+C_i+100)L)$ log loss and the whole run's doublings.
The atom inequality holds since the log order exceeds $1000s_0^2L-O(L)$
at the current clock and the tested atoms are at most its
$e^{-.6u_{\rm current}}$ bound. Adding the closed center costs
one atom. The flags have means at most $2q'$ and their weighted
sum exceeds its conditional mean by $q'$ with probability
at most $\exp(-2(q')^2e^{.6u_{\rm current}})$ by Hoeffding.
This proves (2) at $E=1$ with $q'$ in place of $q$, since
$F\in[0,1]$ has mean $q'$.

The right side of (3) is $o(D_b)$ uniformly. Indeed
$h'q's_0=o(1)$ and $s_0\sqrt{h'q'L}=o(L)$ from
$h'q'=O(1/A)$. The two terms decay like $2^{-b}$ and $2^{-b/2}$.
Thus the order and link exits together have probability below
$t^{-4}$. Testing neighborhoods gives $X_3=O(1)$ on clean states
at rate $q'$ (neighborhoods smaller than $Nt^{-5}$ are negligible).
Use the [edge credit](centered-closure.md#process) with cost
$O((q')^2)$ each step, floor cost $2t^{-1/2}$, and at most
$128$ times the exit probability. No terminal state can reach
$\alpha+1$. Converting to $q$ gives
$$
 1-X_2\le O(L^3\ell^{20}/u+t^{-1/2}+uq).       \tag{4}
$$
This also works
on an initial interior input at rate $v$. The estimate uses
only the long cap, independence budget and order of the input.

In the main runs let $\bar s$ be the largest active rank and put
$$
 e=\ell^8L/(10\bar s),\qquad
 e_*=\ell^{40}L/\min(A,\sqrt{u/L}).
$$
We have $\bar s\ge\lfloor s_i(u)\rfloor$, $d^3e=o(1)$,
$e\ll e_*$ and $e\gg\ell^8 L^{3/2}/\sqrt u$.
The upper test on large subsets and the full Light test of
[separate scales](separate-scales.md#runs-and-tests) still hold,
since $\bar s\log(q(1+e)/p)\ge .03L\ell^8$ pays all new cap
constants. The same test holds at atoms $\le 2t^{40}e^{-.6u}$.
The right side of (4) is $o(e)$ by $u\ge Z$ and
$uq\bar s=O(\ell^{-32})$. Thus the same exception lemma gives
a forced set of size at most $2q^4N$ and ordinary flag means
$O(qe)$. For the law in (2) restrict to ordinary vertices and
normalize if their mass exceeds $t^{-40}$, ignoring their
contribution otherwise. Forced vertices contribute $q$ times
their mass. The upper test, the closed-center atom and Hoeffding
for the flags at tolerance $qe$ now give $F\le q(1+O(e))$
outside probability $t^{-30}$. Using $F^2\le q(1+O(e))F$
on that event and $\mathbb E F=q$ gives variance $O(q^2e)$.

For each long rank $s$ use $E=L\ell^8/s$ in (2). Since
$hqs\le2\ell^{-32}$, (3) costs at most
$$
 O(L\ell^{-32}2^{-b}+L\ell^{-12}2^{-b/2})+o(1)=o(D_b).
$$
For each short rank $r\le d$ take $E=1$ over the whole clock,
paying $O(hqrL+r\sqrt{hqL^2})+o(1)=o(L^{4/5})$.
Thus (3) rules out probability $\ge t^{-6}$ for any list.
Even counting every integer rank at every block, the total
probability of order or link exits is below $t^{-4}$.

## Returning to the signed counts

Use the [short-link transfer](separate-scales.md#transferring-short-links-and-signed-errors).
The long cap now loses an additional $10L$ in its logarithm,
covered by $C_{i+1}-C_i$. On $r$ consecutive links the factor
$8K_i(p/q)^r$ in that proof becomes $2^{D+1}K_i(p/q)^r$,
which is below $K_{i+1}$. The terminal codegree estimates lose
$t^{o(1)}$, absorbed by the slack in the exponent $1/5$.
At the top, for example, $2^D p/(\tau Y)\le t^{-1/5}$
since $H^{3/2}/t\le t^{-1/4}$. The small runs and terminal
arguments apply with (4) as the unscaled restart.

For the weights use $B_b=4-2(2/3)^{b-2}$ as before and
$$
 W_b=\ell^{-240}L^{-1}\min\{u/R_b,A^{B_b}\},\qquad
 R_b=\begin{cases}
 L & b=2\text{ or }A<L^2,\\
 1 & \text{otherwise}.
 \end{cases}
$$
Keep $w_j=W_{a-j+2}$, $J_2=e_*$,
$J_b=e_*^{1/3}W_{b-1}^{-2/3}$ for $b\ge3$. The weights are
ordered, have log slopes in $[0,1]$ and are at most
$u/(L\ell^{240})$. The needed estimates are
$$
 W_bJ_b\le A\ell^{-66},\qquad
 J_b(u)/J_b(h)\le(h/u)^{5/6}.                         \tag{5}
$$
The second follows from the slopes. To see the first, put
$x=\log_A u$, $v=\log_A L\le1$, $z_b=\log_A R_b$.
For $b=2$ use $\min(x-v,2)-\min(1,(x-v)/2)\le1$.
After cubing at $b\ge3$ the power of $A$ is
$$
 3\min(x-z_b,B_b)-2\min(x-z_{b-1},B_{b-1})
                       -\min(1,(x-v)/2).
$$
It is nondecreasing until $x=B_b+z_b$ and nonincreasing
thereafter. At this point the other two minima are saturated.
For $v>1/2$ all shifts equal $v$. For $v\le1/2$ use
$B_3=8/3>2+v$ and only the rank-two shift can be nonzero.
Thus the peak is $3B_b-2B_{b-1}-1=3$. The remaining factor
before cubing is $\ell^{-200/3}$.

Consequently (3) through (7) of
[separate scales](separate-scales.md#paying-for-changes-in-the-counts)
hold with these weights and $g(u)=\ell^{12} h q J_a(h)(u/h)^{1/6}$.
In detail, the signed transfer uses only ordering and log slopes,
the trim bound uses the same shortened chain, the variance uses
(4) on all retained links, and the two drift terms are paid using
(5) and $uq\le2/A$. The interior rate change and floor use only
$W_b\le u/(L\ell^{240})$. For the modified exits apply the finite
credit inequalities directly along the stopped tree. On trims
the credit minus debt cannot fall, and on selections its conditional
mean cannot fall before cleanup. At the order floor it is nonpositive
by the debt $2\tau^2$ and the lower bound on the credit denominator.
A child on any alarm has credit at most $128$ by its order bound
$8n'$ and $32hq=o(1)$. Keeping that child before cleanup therefore
adds at most $128t^{-4}$ at entry. This requires no extension of the
Lean single-rank stopping theorem.

## Local and row conclusions

The top calculation is as in
[separate scales](separate-scales.md#the-top-cost-and-the-row-difference)
with $X=LH/A^4$. Since $A^{4-B_{d-1}}=1+o(1)$, apart from a
factor $O(\ell^{186})$, $Hg(H)$ is bounded by
$$
 \frac{HL}{A\min(A,\sqrt{H/L})^{1/3}
             \min(H/R_{d-1},A^4)^{2/3}} .
$$
For $A<L^2$, $H\ge t^{1/10}$ ensures both minima take the
$A$ branch. For $A\ge L^2$, $R_{d-1}=1$. The three branches
$A^4\le H$, $A^2\le H/L$ with $A^4>H$, and $A^2>H/L$
give respectively $X$, $L^{2/3}X^{1/3}$ and
$L^{7/6}H^{1/6}/A\le L^{5/3}H^{-1/3}$. The last is negligible.
The initial positive terms are still $o(1)$ and $H\tau^2=L^{-8}$.
Thus the same contradiction to the degree bound holds for
$$
 2\le D<H-\tfrac12\log H-20000\ell-2
                 -\ell^{190}(X+L^{2/3}X^{1/3}).
$$

Use the [small-row profile](small-row-profile.md) through
$i\le t^{1/8}$. Use its heights plus
$$
 U_i=L^9 i^9/t^4,\qquad E_i=\tfrac12\ell^{600}U_i+\ell^{200}U_i^{1/3}
$$
throughout, including the earlier rows where enlargement is free.
Here $E_i/i=o(1)$ since $i^2/t\le L^{-3}\ell^{-202}$, so the
increments are $o(1)$ and $H_i\le2(i+1)L$ for the height in
the forward step. For $i+1\le m$ after the initial segment this
gives the required local range. All backward divisors are at most
$b_{j-1}$ as before. Since $E_{i+1}-E_i\ge E_i/i$, the extra
room in the forward step is $\Omega(LE_i)$, while $X=O(LU_i)$.
This pays the two additional charges even for small $U_i$.
The earlier profile pays the rest with a sufficiently large $C$.
On the later rows $v_i\ge1/9$, so $E_i\le1+\ell^{600}U_i$
is absorbed by enlarging $C$ once. On the earlier rows use the
small-row result directly. This proves (1).

## Reaching the cubic-log boundary at fixed depth

There is a version with no iterated logarithm in the range.
For each fixed $d\ge3$ there are constants $a_d>0$ and $C_d$ such
that for $m\le a_d\sqrt{t/L^3}$,
$$
 \log R(m+2,t)\le b_m+O_d\left(L+
             mL(m^2L^2/t)^{B_d}\right),\qquad
 B_d=4-2(2/3)^{d-2}.                                  \tag{6}
$$
In particular, for every $\epsilon>0$ there is a sufficiently
large constant $K_\epsilon$ such that for
$t\ge K_\epsilon k^2(\log k)^3$ the error is
$O_\epsilon(L+k/L^{3-\epsilon})$. If
$t/(k^2(\log k)^3)\to\infty$ this holds eventually for each
fixed $\epsilon>0$. At the exact boundary the required constant
can depend on the desired accuracy.

Here are details of uniformity for this assertion. Fix $d$, then
replace $\ell$ by a sufficiently large **constant** $R$ in the
monitor parameters, $s_0,Z$, weights, $e,e_*$, transfer tolerances,
rate adjustments and $g$. Keep $20000\log L$ in the actual top
fee and keep the powers of $L$ in the short caps. Work only at
$t^{.45}\le H\le\sqrt{t/(LR^{200})}$, so $A\ge LR^{200}$.
The following checks replace uses of divergent $\ell$.

* $s_i(Z)/s_0\ge R^{5/2}/3$ eventually,
  $1000s(u)^2L/u\le1000/R^9$ and $d^3 e\ll d^3/R^{5/2}$.
  The threshold exponent $.03LR^8$ pays all losses depending on
  $d$. In (4) the first error divided by $e$ is $O(R^{-3})$,
  the last is $O(R^{-40}/L)$ using $uq\bar s\le2/R^{32}$.
  These suffice for the finite exception test.
* Instead of little-oh in (3), the ratio of its right side to
  $D_b$ is at most an absolute constant times
  $R^{-12}+R^{-32}+o(1)$ for the long lists, and
  $O(R^{-92}+R^{-192})+o(1)$ at the coarse restart.
  Choose $R$ to make these strictly below one, including the
  implicit constant in (3). Short list cost is $O_d(\sqrt L)$.
  The order bound costs $O(L/R^{200})$ in log moment,
  sufficient against the $30L$ exponent.
* The weight proof (5) is unchanged. The signed transfer needs
  $d^2 R^{-30}$ small and $30000dR^{-30}\le R^{-25}$.
  The release fractions in the two drift estimates are at most
  $O(d^7)(2/A+2R^{-66})$ and $O(d^3 R^{-12})$.
  The entry payment $W_ag(h)\le 2R^{-54}$ and the conversion
  $W_2^{\rm edge}y_0^2\delta\le R^{-232}$, where
  $W_2^{\rm edge}=W_a$, give the required tolerance $R^{-30}$.
  Thus fixing $R$ after $d$ suffices throughout.

Now $A^4\le t^{.4}<H/R_{d-1}$ eventually, and $A^2<H/L$.
Do **not** replace $A^{B_{d-1}}$ by $A^4$ here. Instead (5)
or direct substitution gives
$Hg(H)=O_R(LH/A^{B_d})$, since $3B_d=4+2B_{d-1}$.
Consequently the local fee beyond $f+2$ is at most
$C_R LH/A^{B_d}$. Use heights from the small-row comparison
with added $E_i=C'_R i L(i^2L^2/t)^{B_d}$. At
$t^{1/8}\le i\le t^{.46}$ this term dominates the extra term
in (1), since $(t/(i^2L^2))^{4-B_d}\gg\ell^{600}$ there.
Below that interval the small-row result suffices. For the
remaining rows $H_i\le 2(i+1)L$ and $\Delta E_i=o(1)$ because
$E_i/i=O_R(L^{1-B_d})$. Choosing $a_d\le1/(3R^{100})$
puts these rows in the local range. The forward gain
$\Omega(LE_i)$ pays the local fee by choosing $C'_R$ large.
This proves (6). The assertion in terms of $k$ uses that
$t/(\log t)^3$ is increasing eventually and
$\log(K_\epsilon k^2(\log k)^3)\sim2\log k$ at the lower end.

## Scope

The diagnostic
passed 10,332 weight checks, 648 overlapping-mark credits, block
and row payments and three graph identities in job
`cenblocks17a`.

This does
not certify the new crossing argument or growing-depth induction.

At the extreme $A\asymp L$ the requirement $s_0\ll A/\ell^{32}$
fails. At $m\sim t^{4/9}$ the cost $LH/A^4$ is still too large.
In this calculation (3) charges order $hqsL$ against order $L$
allowed log growth. Consequently the test reaches $s$ of order
$1/(hq)$ and its accuracy is of order $L/s$, up to powers of
$\ell$. Removing the remaining loss needs a different inequality.

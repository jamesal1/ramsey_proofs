# Reserving the cost of roots at the first link

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Shared clock](shared-clock.md) · Proof flow

**Mathematical draft outside Lean.** There are absolute $a,C>0$
such that for all sufficiently large $t$ and every integer
$0\le m\le a\sqrt{t/L^3}$ the proposed bound is
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)+C(v_m\ell+U_m),\qquad
 U_m=\frac{L^9m^9}{t^4}.}                                   \tag{1}
$$
Here $L=\log t$, $\ell=\log L$, $b_0=L$,
$b_{j+1}=b_j+L-\log b_j$, $v_j=\log(j+1)/L$ and
$c(v)=(v+(1-v)\log(1-v))/2$.

In particular $m\le t^{4/9}/L$ gives the multiplier
$t^{c(v_m)}L^{O(1)}$ on the ideal order. The same holds up to
$m=O(t^{4/9}\ell^{1/9}/L)$. At $m=o(t^{4/9}/L^{8/9})$
it is $t^{c(v_m)+o(1)}$. Through a sufficiently small absolute
multiple of $t^{4/9}/L^{8/9}$ it is at most $t^{.06}$.
The cubic-log conclusion of [the first proof](shared-clock.md)
remains unchanged.

The first proof pays $(d+30)L$ at every row when the remaining
graph might lie in a link of $d$ vertices. A path can only enter
such a graph by making a first link choice. We lower the rate
once at that choice, retaining the old tests. This leaves a mixed
term that is small enough to sum through the transition.

## One permitted change

Use the notation, local hypotheses and numbered estimates of
[the shared clock](shared-clock.md#the-local-goal). In place of
its (5) we prove, with $F=(d+30)L$ and $X=HL/A^4$,
$$
 H-D\ll L+X+F^{2/3}X^{1/3}.                                \tag{2}
$$
We can assume $D\le H-20L$. Begin at $q_0=(H-20L)/t$.
Write $u=H-\sum q$ with the sum over selections at their
respective rates. Allow selections for $u>L^9+1$.
There is one optional deterministic move, allowed even at the
end, which replaces $q_0$ permanently by
$$
 q_1=q_0(1-h),\qquad h=3F/u_s,
$$
where $u_s$ is the clock at the switch. It changes no set or
clock. Link choices require that this move has already occurred.
Restrictions and selections are allowed on either side. There
are finitely many histories since the switch is irreversible
and every other move decreases the order.

Before the switch $q_0\alpha\le u-20L$. At the switch
$(1-h)(u_s-20L)\le u_s-F$ as $u_s\ge L^9$. After it,
$q_1\alpha\le u-F$ persists because each selection consumes
at least one unit of independence number. Use reference sizes
$$
 n_r=N_0e^{u-H}q^r,\qquad B_s=N_0e^{u-H}p^s
$$
at the current rate $q$. At the switch $r=0$, so neither size
changes. At the terminal clock $L^9\le u\le L^9+1$ use the same
finish with parameter $u-(r+1)L$. Indeed $qN_0\ge e^H/2$ and
$y\ge\tau$ give $\log(qN)\ge u-(r+1)L$.
Before the switch $r=0$ and the smaller reserve suffices.
At every active rank $s$,
$$
 s\log(p/q)\ll sL/H+sF/u_s=o(1)
$$
after the change, since $s\ll\sqrt{u/L}$ and $u\le u_s$.
Before it only the first term occurs. Thus the weighted tests,
including the restart at the incoming rate, still apply.

For clarity the [list argument](centered-blocks.md#a-block-estimate-for-a-single-list)
also permits this random switch time. Each rate is known before
its selection. Keep the factor $e^q$ from $B_s/B'_s$ inside
the signed page integral, multiplying both the hit and the
negative square. It lies between one and two, so the mass,
entropy and variance estimates change by absolute factors only.
The conditional hit is centered at the current $q$. To bound
the sums with posterior mass, number the selections from entry
into each block. At each such index the expected posterior mass
on active histories is at most the record probability $P$, by
conditioning on that history. There are at most $2H_b/q_0+1$
indices in the block, $q\le q_0$ and
$1/k_u=O(s' L/H_b)$ there, with the same list parameter $s'$
as before. Thus the bounds on sums of $q^2$ and $q^2/k_u$
against that mass are $O(PH_b q_0)$ and $O(Pq_0 s'L)$.
Sum the latter over $O(L)$ blocks for a short list. The switch
costs no entropy or page potential. The alarm bound and maximal
future risk argument therefore hold on this enlarged tree.

## The weights and the conversion at a call

Set
$$
 T=A^4/L,\quad M(u)=\min(T,u/F),\quad
 a_i=2^{-b_i^*},\quad W_i(u)=a_iM(u).
$$
All weights at a given time have the old ratios. The second
identity of (4) becomes an upper bound. Prove (9) and (11)
at levels $1,\ldots,d$ on switched states with these weights.
Their proof uses only other switched states. We give the drift
modification below. At level zero run at $q_0$ throughout.
To justify (12), (14) and the trim at that level we need the
descendant estimates evaluated at $q_0$.

At a running top state we may switch immediately, then pass to
any desired chain of links and restrictions. For these descendants
write $y,D_j$ for the quantities calculated as if still at $q_0$,
and use tildes for the actual switched quantities. With
$n=\binom j2$ the exact conversion is
$$
 \widetilde y=y(1-h)^{-r},\qquad
 \widetilde D_j=(1-h)^{-rj-n}\left[D_j+y^j(1-(1-h)^n)\right].
                                                               \tag{3}
$$
All these comparisons concern deterministic moves at the time
of the call. In particular $h=3F/u$ and $hM(u)\le3$.
For $r\le i$, $y\le Y_i/2$, the new factor is at most $Y_i$
since $d^2h=o(1)$. Use the switched (9) at this level. The
risk is at most $\rho_1\le\rho_i$ by deterministic restriction.
We have
$$
 D_2^-\le\widetilde D_2^-+hy^2,\qquad
 \widetilde P_i\le(1+o(1))P_i+
 2h\sum_{j\ge3}\tbinom j2 W_{i+j-2}(u)y^j .
$$
The additive cost, including $W_i(u)hy^2$, is at most
$2^{O(i+1)}a_i=o_B(1)\delta_i$ uniformly in $i$, by the
geometric tail used after (13) in the first proof. Thus we have
(9) in the original normalization with $3\delta_i$ in place of
$\delta_i$. Below the original floor use its trivial bound.
If a deterministic chain hits that floor, no further call on the
chain is needed. The absolute count estimate (10) for its smaller
sets still follows from the running state's caps.

Apply the deterministic transfer (13) in the original normalization
to deduce (11) on these descendants by backward induction. Its
slack allows the factor three, since $3T_i\delta_i\ll\eta_i$
with $T_i$ as in that proof. The domains are closed under the
ordinary link step since $2(Y_i/2)\le Y_{i+1}/2$. On the top
state $y\le4$ and on its ordinary links $y'\le8=Y_1/2$.
This gives (12) with $3\delta_1$ in the first inequality, then
(14), (15), the trim and (16). Exceptional links and the small
links in the second integration use the original absolute caps
as before. This order of argument avoids converting a full
signed potential across rates.

## Drift and stopping

In each individual run the rate is constant. Use the selection
count since the beginning of that run in the discount
$1-16jq^2$. For a fixed sufficiently large $K_1$ chosen before
$B$ put
$$
 g_i(u)=K_1 T^{-1/3} W_{i+1}(H)^{-2/3}(u/H)^{1/12},
 \qquad
 \mathcal D=g_i(u)(1+y+P_i-Q_i).
$$
Here $i<d$. Uniformly,
$$
 g_i(u)W_i(u)\le K_1 2^{-b_i^*/6}
            \le \delta_i/(100Y_i).
$$
Trims do not move the clock. At a selection write
$\theta=1-g_i(u-q)/g_i(u)\ge q/(12u)$. The relative drop in
$g_i W_j$ is between $\theta$ and $13\theta$, by
$M(u-q)/M(u)\ge1-q/u$. The signed clock contribution releases
at least
$$
 g_i(u)\theta(1+P_i-13Q_i)\ge qg_i(u)(1+P_i)/(24u)
$$
by (12). All the rank drifts in (16) are multiplied by the
**same** ratio $M(u-q)/M(u)$ times $g_i(u-q)$.
The argument for these drifts is unchanged since reducing the
common weight scale only decreases
$W_{i+1}(u)W_{i+2}(u)^{-2/3}$.

For the first edge cost in (16), its ratio to the release is
at most
$$
 \frac{C'}{K_1}
 (u/H)^{1-1/6-1/12}\left(\frac{M(H)}{M(u)}\right)^{2/3}
 \le \frac{C'}{K_1}(u/H)^{1/12},
$$
by (7), $qu\le (u/H)/A$ and $M(H)/M(u)\le H/u$.
The other edge cost has ratio $O(qT(4Y_i)^2/A)=o(1)$ using
$g_i(u)\ge K_1 T^{-1}(u/H)^{1/12}$. Choose $K_1$ then $B$
large enough to pay all costs. At the exits the same bounds
hold by $g_iW_i\le\delta_i/(100Y_i)$ and $W_i\le T\le t^{.48}$.
This proves the switched (9) and (11) as claimed, starting at
the same trivial last rank. At the top retain the unmultiplied
stopping inequality
$$
 1-X_2\le g_0(H)(2+P_0)+O(\tau^2+t^{-10}\exp(O(d^2))+1/(q_0N_0)).
$$
The input caps give $P_0\ll W_0(H)L/H=O(1)$ since $M(H)\le H/F$.
Using $X_2\le D/(H-20L)$ and $H\tau^2=o(1)$ we obtain (2)
from
$$
 Hg_0(H)\ll HT^{-1/3}\min(T,H/F)^{-2/3}
          =\max(X,F^{2/3}X^{1/3}).
$$

## Summing the local price

As in [the first proof](shared-clock.md#from-the-top-level-to-the-rows)
let $m_0=\lfloor t^{4/9}/(L\ell^{70})\rfloor$. Use the heights
$$
 H_j=b_j+Lc(v_j)+C_2\ell v_j+
 C_3\left[\log^+(j/m_0)+U_j+\ell^{2/3}U_j^{1/3}\right]
$$
with the positive logarithm taken as zero at zero. Through $m_0$
the [centered block estimate](centered-blocks.md) suffices.
Indeed $\ell^{600}U_j\le\ell^{-30}$, absorbed by $\ell v_j$
for $j\ge t^{1/8}$. For $1\le j<t^{1/8}$ it is exponentially
small in $L$, and $j=0$ is exact.

For $m_0\le j< a\sqrt{t/L^3}$ the heights still satisfy
$H_j\asymp jL$, the added terms are increasing with increments
$o(1)$, and $A\ge C_0L$ for small enough $a$. The same row
difference now gives
$$
 H_j-t e^{H_j-H_{j+1}}
 \ge c_* C_3 L(1+U_j+\ell^{2/3}U_j^{1/3}).
$$
Indeed $j\Delta U_j\ge9U_j$ and
$j\Delta U_j^{1/3}\ge3U_j^{1/3}$. This pays (2) strictly since
$X=O(LU_j)$ and $F=O(L\ell)$. Inheritance and rounding are as
in the first proof. Finally $\ell^{2/3}U_j^{1/3}=O(\ell+U_j)$,
and $\log^+(j/m_0)=O(1+\log\ell+U_j)$ since
$j/m_0\le 2\ell^{70}U_j^{1/9}$. For $j\ge t^{1/8}$ we can
absorb $\ell$ into $O(v_j\ell)$. For smaller positive $j$ the
mixed term and log rounding are exponentially small, and the
positive logarithm vanishes. This proves (1).

The finite checks
in job `shclock17b` passed, including 792 checks of
(3), the cap and the clock comparisons. These tests cover selected
rational inputs. Both the shared-clock proof and this change of
rate still need independent mathematical review. At $m\sim t^{4/9}$
the term $U_m$ here is of order $L^9$. The later
[prediction draft](predicted-triangles.md) uses a sharper triangle
estimate to reach polynomial accuracy at this endpoint and beyond.

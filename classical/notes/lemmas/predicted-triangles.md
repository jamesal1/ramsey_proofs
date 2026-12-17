# Predicting the triangle excess in the shared clock

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Four targets · [Shared clock](shared-clock.md) · [Rate switch](one-rate-switch.md) · [Information proof](square-root-information.md)

**Mathematical draft for review, outside Lean.** Use $L=\log t$,
$\ell=\log L$, $m=k-2$, $b_0=L$, $b_{i+1}=b_i+L-\log b_i$,
$v_i=\log(i+1)/L$ and $c(v)=(v+(1-v)\log(1-v))/2$. For some
absolute $a>0$, uniformly for $0\le m\le a\sqrt{t/L^3}$,
$$
 \boxed{\log R(m+2,t)\le b_m+Lc(v_m)+
 O\left(v_m\ell+L^{12}m^{11}/t^5\right).}                 \tag{1}
$$
In particular this gives the polynomial profile at $m\sim t^{4/9}$
and at every fixed power below $5/11$. The error above the profile
is $O(\ell)$ through $m=O(t^{5/11}\ell^{1/11}/L^{12/11})$.
A polynomial factor holds through $m=O(t^{5/11}/L)$.
At $m\sim t^{5/11}$ the log error is $O(L^{12})$.
The range of the centered proof still ends at the cubic logarithm.

The key is to use the information estimate **inside** a clean
state. It need not provide a new selection rule. The predicted
profiles are close to one in first moment, and their contribution
to triangles involves the small variation of codegrees. This
multiplies two small errors. The residual uses a separate bound
in terms of the available log order.

## A static triangle estimate

Use any clean unalarmed state above the floor in the
[shared clock tests](shared-clock.md#uniform-tests-and-the-cost-of-one-alarm),
including the incoming-rate version at a switch. Let $N$ be its
order, $u$ its clock, $q$ its current rate and $e=1000L/\bar s$
the test error. Use uniform measure on its vertices. Write
$T(x,y)=A(x,y)/q$ for **open** adjacency, $d_x=\int T(x,y)\,dy$
and $w=T^2$ for the operator square. Put $p=\int d_x=X_2$.
Thus $0\le d_x\le1$, $1/q\le t$ and $u\ge L^9$. We claim
$$
 X_3-p\le O(e^2+L/\sqrt u),\qquad
 V=\int T(x,y)(w(x,y)-1)^2\,dx\,dy=O(e^2).                \tag{2}
$$
All constants are absolute. We give the details because the
information theorem as originally stated has a stronger exceptional
probability than the test available here.

**Two-sided codegrees.** On any set of size at least $Nt^{-6}$
the normalized internal density is between $1-O(e)$ and $1+O(e)$
by (8) and the weighted upper test, counting the $t^{-40}N$
exceptional centers trivially. For any set $S$ of size at least
$Nt^{-2}$ all but $O(Nt^{-5})$ centers have normalized degree into
$S$ in $[1-O(e),1+O(e)]$. For the lower estimate take a set
$B$ of $\lceil Nt^{-5}\rceil$ bad centers and a uniform equally
large subset of $S\setminus B$. Subtract the two upper internal
estimates from the lower on the union and average. The lost
relative mass $O(t^{-3})$ is $o(e)$. The upper estimate is the
weighted test itself. First use $S$ the full set, then the open
neighborhood of every ordinary vertex. These neighborhoods have
size at least $Nt^{-2}$. Consequently $|w-1|\le O(e)$
outside pair mass $O(t^{-5})$. Since $w,T\le1/q\le t$,
the exceptional contribution to $V$ is $O(t^{-2})=o(e^2)$.
This argument uses the same lower test as the
[fixed marked set calculation](trim-block.md#a-sufficient-second-moment-estimate).

**Residual prediction.** Use a single channel $Z|x$ and take
$P_x(i)=\mathbb E[\mathbb E(T(X,i)\mid Z)\mid X=x]$ without
clipping. Then the row and column sums of $P$ are $Kd$ and $d$
respectively, with $K$ the symmetric Markov matrix of resampling
an endpoint from its label. There exists such a channel with
$$
 \int T(x,y)\langle (T-P)_x,(T-P)_y\rangle\,dx\,dy
 \le O(L/\sqrt u+e^2),\qquad
 \iint(P_x(i)-1-e)_+\,dx\,di\le O(t^{-38}).               \tag{3}
$$

To verify this, take budget $H'=u/100$ and likelihood cost as in
[preparing a predictor](square-root-information.md#preparing-each-predictor).
For every channel of cost at most $H'$, apart from labels of
total mass $e^{-H'}$, the posterior has atom at most
$e^{2H'}/N\le e^{-.6u}$. Here $\log N=u+O((d_{\rm depth}+3)L)$
and $d_{\rm depth}=O(\ell)$ is the hierarchy depth.
Apply the weighted test to this posterior law **on the rows**.
By symmetry the raw posterior profile exceeds $1+e$ on column
mass at most $t^{-40}$. Thus its mean squared clipping cost at
two is $O(t^{-38})$ and its energy is at most five. Jensen gives
the last assertion of (3). Choose a finite channel within $1/H'$
of the supremum of energy minus $80$ times cost divided by $H'$.
The cost is at most $H'/8$ eventually. Any refinement of additional
cost $b$ within budget gains at most $O((1+b)/H')$ in energy.

Use the labeled edge sublaw with density $T(x,y)$ relative to
independent labeled vertices, whose two marginals are dominated
by the original labeled law. Center the residuals after clipping
the posterior profiles at two. Keep pairs with positive centered
inner product $K_*$ and $w\le 4$. The discarded positive part
is $O(t^{-2})$ using the pair exception bound above and the
polynomial heights. On the retained pairs $K_*\le40$, since each
centered residual differs from the raw row by at most four.
For retained mass $m_*>0$, normalize and use the
[one-observation identity](square-root-information.md#the-pairing-argument)
with factors $1+r/8,1+s/8$ for the two centered residuals.
Their product has normalizer $1+K_*/64$, with log at least
$K_*/128$. Take $n_*=\lceil\sqrt u\rceil$ observations.
Initial conditional information is at most $L+\log(1/m_*)$.
The report of the partner label, success bit and observations
costs $O((1+n_*)L)=o(H')$ in addition to the own label, since
the success sublaw is dominated by $t$ times the partner law and
each observation costs $O(L)$. Use the report separately at
each endpoint. The integrated squared posterior gains, multiplied
by $m_*$, are therefore $O((1+n_*)L/H')$. More explicitly the
telescoping estimate (6) of that proof gives
$$
 m_*\mathbb E K_*\le O\left(
 \frac{m_*L+m_*\log(1/m_*)}{n_*}
 +\frac{(1+n_*)L}{H'}+t^{-38}\right).
$$
The clipping term is charged before division by mass, so polynomial
exceptions suffice even on small retained parts. Average over the
independent private labels. Restoring the unclipped profiles costs
$O(t^{-18})$ by Cauchy-Schwarz and marginal domination. Removing
centering adds at most $\|d-Kd\|_2^2=O(e^2)$ by the two-sided
degree estimate, Markov contraction and the degree cap. This proves (3).

**The predictable part.** Put $U=P-1$. Its total absolute mass
is at most $1-p+2e+O(t^{-38})=O(e)$. Moreover
$$
 l_i=\int |U_x(i)|\,dx\le1-d_i+2e+
             2\int(P_x(i)-1-e)_+\,dx,\qquad
 \int l_i^2\,di=O(e^2),
$$
using $l_i\le2$ and the degree estimate. The two-sided codegrees
give
$$
 \int T(x,y)\langle U_x,T_y\rangle\,dx\,dy
 =\iint U_x(i) w(x,i)\,dx\,di=p-1+O(e^2).
$$
Indeed the exceptional pairs cost $O(t^{-3})$. Also
$\int T(x,y)|U_x(i)U_y(i)|\,dx\,dy\le 2l_i^2+O(t^{-8})$.
For $l_i<t^{-5}$ use $T\le t$ directly. Otherwise apply the
weighted upper test to the law proportional to $|U_x(i)|$,
of largest atom at most $2t^6/N$, and count exceptional centers
using $|U|\le t+1$. Finally
$\int d_x(Kd_x-1)\,dx=p-1+O(e^2)$ by Cauchy-Schwarz.
Expanding $T=(T-P)+P$ in the triangle integral now gives
$$
 \begin{aligned}
 X_3&\le O(e^2+L/\sqrt u)
 +2\left(\int d_x^2\,dx+p-1\right)
 -\left(p+2(p-1)\right)\\
 &\le p+O(e^2+L/\sqrt u),
 \end{aligned}
$$
since $d_x^2\le d_x$. This proves (2).

## Applying the sharper estimates to selection

Use the local hypotheses of the [shared clock](shared-clock.md#the-local-goal)
with $t^{.44}\le H$, $A=t/H^2\ge C_0L$, and the
[one-switch experiment](one-rate-switch.md#one-permitted-change).
Retain (3) of the shared clock except that depth $d$ is the first
index with $b_i^*\ge7\log_2 A$. Set
$$
 E_0=L^2/A^2+L/\sqrt H,\qquad
 T_*=\min(t^{.48},A^3/E_0),\qquad X=H/T_*,\qquad F=(d+30)L .
$$
We prove that avoidance of an independent $t$-set implies
$$
 H-D\le\tfrac12\log H+O(\ell+X+F^{2/3}X^{1/3}).             \tag{4}
$$
Here $D$ denotes the input divisor at order $\lceil te^H/D\rceil$.
At every live time, (7) of the shared clock gives
$$
 e^2+L/\sqrt u\ll L^2/A^2+L^3/u+L/\sqrt u
 \ll E_0(H/u)^{1/2}=:E_u,
$$
since $u\ge L^9$. The first comparison uses the minimum in (7)
before replacing the two terms by a common power of $H/u$.
This maintains the clock exponent in the earlier proof.

**Only two drift terms change.** In (16) of the
[shared clock](shared-clock.md#drift-with-the-same-weights-at-every-time)
use
$$
 y^2(X_3-1)_+\le (D_3^+)^{2/3}O(E_u^{1/3})
$$
by (2) and $p=X_2\le1$. For the rank-three variance term use
$V\ll E_u$ and retain (15), giving
$$
 w_3 y^3 V=w_3(y^4 V)^{2/3}(yV)^{1/3}
 \ll 2^{O(i+1)} W_{i+1} W_{i+2}^{-2/3} E_u^{1/3}(1+P_i)
$$
when rank four is present. The old tests with error $e$ are still
used in all monitor estimates, flag and forced-vertex bounds and
absolute clique counts. Neither the selection distribution nor
the monitor event is changed by using (2).

Explicitly put $a_i=2^{-b_i^*}$, $M(u)=\min(T_*,u/F)$ and
$W_i(u)=a_i M(u)$. The last weight is at most $A^{-2}$ since
$T_*\le A^5/L^2$. Thus the trivial last level and the variance
term when the list ends at three are covered. All weights are at
most $t^{.48}$, their successive ratios are unchanged, and
$$
 \frac{W_i(u)}{A W_{i+1}(u)^{2/3}}E_0^{1/3}
 \le 2^{-b_i^*/6}.
$$
Use exactly the [conversion and signed drift](one-rate-switch.md#the-weights-and-the-conversion-at-a-call)
with $T_*$ in place of its $T$. At a switch $h=3F/u$ still has
$hM(u)\le3$. Deterministic transfers (9)–(15) use only ratios,
the cap, the trivial final level and $d=O(\log\log A)$.
For clarity set
$$
 g_i(u)=K_1 T_*^{-1/3} W_{i+1}(H)^{-2/3}(u/H)^{1/12}.
$$
Then $g_i W_i\le K_1 2^{-b_i^*/6}$, and the clock releases
at least $qg_i(1+P_i)/(24u)$. The ratio of the first edge cost
to this release is at most
$$
 \frac{C}{K_1}(u/H)^{1-1/6-1/12}
              (M(H)/M(u))^{2/3}
 \le\frac{C}{K_1}(u/H)^{1/12},
$$
because $E_0 T_*\le A^3$. For the variance the ratio is at most
$2^{O(i+1)}2^{-b_{i+1}^*/6}(u/H)^{5/6}$ up to an absolute
factor. The remaining costs are unchanged, including
$qT_*\le t^{-.02}$ and $\exp(O(d^2))/A=o(1)$.
Choose $K_1$ large and then the initial $b_0^*$ sufficiently large.
These checks also cover each switched subproblem with the original
floor $t^{-.27}$. They use the maximum-risk argument and the
absolute negative-part transfer of the shared clock as inputs.

## The leading reserve and the last state

Use $q_0=(H-f)/t$ with $f=\tfrac12\log H+300\ell$ in place of
the $20L$ top reserve. We may assume $D\le H-f$.
The root budget before switching is $q_0\alpha\le u-f$, and
$(1-3F/u)(u-f)\le u-F$ at the switch. All original rate tests
still hold since $f\le20L$. Retain the **original** floor in
the experiment defining alarm risk. Only the top proof policy
stops earlier, at $y<\tau_0=H^{-1/2}L^{-4}$. At this exit the
net credit is at most $2\tau_0^2$, since
$Q_0\le d M(H)\tau_0^3=o(1)$. The other exits cost the same as
before. All switched policies still use the larger reserve $F$.

For a clean terminal state before switching with $y\ge\tau_0$
apply split_finish
at $Z=u\in[L^9,L^9+1]$, $a_*=\tfrac12\log H+4\ell$.
Indeed $q_0 N_0\ge e^H$, hence $\log(q_0 N)\ge u-a_*$ and
the upper bound is $u+2L$ since $y\le4$ and $D\ge2$.
We have $a_*\le L$, $e^{-L}\le q_0\le e^{-L/2}$ and
$f\ge a_*+24\log(u+2L)+1$. The short-rank cap gives maximum
edge codegree divided by $q_0N$ at most
$q_0\exp(O(L^{4/5}))/\tau_0\le e^{-L/5}$. The triangle input
$X_3\le2$ follows from the upper test since at this terminal
clock $e<1/10$ and exceptional pairs are negligible. This
rules out the terminal state. The switched terminal argument
is unchanged.

At entry, $P_0\ll M(H) f/H=O(1)$ by the clique caps and
$M(H)\le H/F$. The top stopping estimate of the one-switch proof
therefore yields
$$
 H(1-X_2)\ll H g_0(H)+H\tau_0^2+o(1)
 \ll X+F^{2/3}X^{1/3}+1.
$$
Since $X_2\le D/(H-f)$ this proves (4).

## Passing to rows

Put $U_i=L^{12}i^{11}/t^5$ and use heights
$$
 H_i=b_i+Lc(v_i)+C_1 v_i\ell+
       C_2\left(U_i+\ell^{2/3} U_i^{1/3}\right).
$$
Up to $i_0=\lfloor t^{.441}\rfloor$ use the
[small-row proof](small-row-profile.md). For $i\ge i_0$ up to
$a\sqrt{t/L^3}$, $H=H_i\asymp iL$, $A\ge C_0 L$ after choosing
$a$ small, and
$$
 X=\max\{Ht^{-.48},HL^2/A^5+L\sqrt H/A^3\}
 \ll t^{-.005}+L U_i .
$$
For detail, if $H\le t^{.45}$ the cap term is at most $t^{-.03}$
and $L\sqrt H/A^3\le L t^{-.075}$. Otherwise $A\le t^{.1}$,
so $L\sqrt H/A^3\le HL^2/A^5$, and $H t^{-.48}$ is negligible
through $H=t^{.47}$ and dominated by $HL^2/A^5$ thereafter.
The main term is $H^{11}L^2/t^5=O(LU_i)$.

At the upper endpoint $U_i/i\le a^{10}/L^3$. All added increments
are $o(1)$. By the [row difference](small-row-profile.md#the-local-price),
$H_i-t\exp(H_i-H_{i+1})$ is at least
$$
 \tfrac12\log H_i+(C_1/10-O(1))\ell+
 \Omega\big(C_2 L(U_i+\ell^{2/3}U_i^{1/3})\big).
$$
Use $i\Delta U_i\ge11U_i$ and
$i\Delta U_i^{1/3}\ge(11/3)U_i^{1/3}$.
This strictly pays (4) since $F=O(L\ell)$.
Every previous divisor is at most the corresponding $b_i$,
so all initial link caps follow as in the small-row induction.
Ceilings cost negligibly for $m\ge1$. For $m<i_0$ use the original
bound directly, and for larger rows
$\ell^{2/3}U_m^{1/3}=O(v_m\ell+U_m)$ since $v_m$ is bounded away
from zero. This proves (1) subject to the cited drafts.

**Remaining issue.** At $m=t^{5/11}$ the new error is still
polylogarithmic in log order. The method retains a quadratic
product of the profile and codegree deviations, and the variance
term has the same quadratic scale. The old barrier example in
[the trim calculation](trim-block.md#a-weighted-example-showing-why-the-extra-hypotheses-matter)
uses only tests on sets of polynomially small relative mass.
The prediction step here tests laws on exponentially smaller
sets, which is why that example does not transfer directly.

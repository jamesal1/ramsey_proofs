# Short cliques with the terminal information estimate

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


The [first common column refinement](common-column-divisor.md) reduces the subtraction in $2P_j$ to $\log B_j+O(1)$ under the same hypotheses.

16 December 2026 · Third pass · [Terminal information](terminal-edge-information.md) · [Decreasing target](iterated-divisor.md)

**Combined paper draft.** The terminal information estimate in the
parallel investigation also applies in the supersaturation proof.
This removes a restriction on how slowly the extra factor over
$k^{3/2}$ can grow. With natural logarithms set
$$
 Y_j=\frac{t}{j^{3/2}\sqrt{\log t}},\quad B_j=\log Y_j,\qquad
 P_j=\frac{B_j-\tfrac32\log B_j-C_0}{2}
$$
for a sufficiently large absolute $C_0$. For $k,Y_k\to\infty$,
$$
 \boxed{R(k,t)\le\left\lceil \binom{t+k-2}{k-1}P_k^{-(k-2)}\right\rceil .}
$$
Use exponent $k-1$ for $t\le k^3$ or any fixed polynomial power.
At $t\sim k^\beta$, $\beta>3/2$, this gives the same
$(\beta-1.5)\log k/2-\log\log k+O_\beta(1)$ divisor as the
[decreasing target calculation](iterated-divisor.md#conclusions).
The difference is visible nearer the threshold. For fixed
$\gamma>1/2$ and $t\sim k^{3/2}(\log k)^\gamma$ the divisor is
$$
 \frac{\gamma-1/2}{2}\log\log k-\frac34\log\log\log k+O_\gamma(1).
$$
For example at $\gamma=1$ this tends to infinity with leading
term $\tfrac14\log\log k$.

## New input to the two deletion arguments

In a row of dimension $i$ with trimmed degrees at most $2q$, use
the same diffuse threshold $Cq$ for the looped adjacency matrix.
Assume $1/q,C$ polynomial in $i$ and $Cq=o(1)$. In the
[exact survivor proof](sparse-survivors.md#exact-normalization)
use the deterministic predictors of the [terminal estimate (4)](terminal-edge-information.md#sparse-tables-and-diffuse-tests)
for every pair of tables under the test $A/(2q)$.
All feature tables are between zero and $A/q$, have row means
at most two, and inherit the exceptional-column bound with mass
$e^{-i}$. The estimates hold simultaneously for subsequent partners.
The series weights sum to $1/(1-Cq)$ and the row normalizers are
at least $1-2q$. Thus the relative positive drift per pivot is at most
$$
 O\left(q^2 C\sqrt{(1+\log C)\log i/i}\right). \tag{1}
$$
Clipped values are still at most $C$ with row mean at most two,
so the same second moment estimate with error $O(Cq^2)$ applies.
This replacement does not require an independence hypothesis for
the original endpoint test.

## Using the new scale throughout

First apply [clique supersaturation](clique-supersaturation.md)
with $B_r$ in place of $A_r$ throughout, $t\le r^4$ and $Y_r\to\infty$.
Use $P=B_r/100$ and $C=e^{13P}$ in its small-count argument.
The two-clique comparison is unchanged since $P\le L/100$.
For $\lceil r/\log r\rceil\le i\le r$ we have $Y_i\ge e^{100P}$.
With $q=iP/t$ the cost of all $t$ pivots from (1) is bounded by
$$
 O\left(\frac{P^2 C\sqrt{1+\log C}}{Y_i}\right)
 =O(P^{5/2}e^{-87P})=o(1).
$$
Here $1/q\le i^4$ and $C\le i^4$. Thus the same neighborhood
iteration proves the count $(c r B_r/t)^{\binom r2}$ for
$n\ge(t/r)^{4r}$, also with the stated weighted variant.

Next invoke [the new short clique estimate](dense-short-cliques.md)
in dimension $j$ with $t\le j^3$ and $B_j$ in place of $A$.
Use $H=\lceil B_j\rceil$, and $t/B_j\le T\le t$.
For all short ranks $j/(2H^5)\le r\le j/H$,
$$
 B_r(T)\ge B_j-\log B_j+\tfrac32\log(j/r)\ge B_j,\qquad T\le r^4 .
$$
We also have $\log(T/j)\gg\log(j/r)$ and the same elementary
half-rank start. All order margins, count surpluses and entropy
recurrences therefore hold, giving open density at most
$O((j/T)e^{x+y})$ on the required laws with $x,y\le B_j$.

Finally use the [varying target argument](iterated-divisor.md#charging-the-terminal-pivots)
with $1\ll P\le P_j$, $w_v=P(1-v/t)$, $u_v=P-w_v$,
$\eta_v=.1e^{-w_v}$ and $T=\max(t-v,\lceil t/P\rceil)$.
The preceding input gives $C_v=C_2(1+w_v)e^{2u_v}$ there.
In particular $1+\log C_v=O(P)$ and
$$
 C_v q/\eta_v=O\left(\frac{Pe^{2P}}{Y_j\sqrt{j\log t}}\right)=o(1).
$$
Divide (1) by the permitted increment $(P/t)\eta_v$ to get
$$
 O\left(\frac{P^{3/2}e^{2P}}{Y_j}(1+w_v)e^{-w_v}\right)
 \le O(e^{-C_0}).
$$
This closes deletion for large enough $C_0$. All size estimates
are unchanged since $P_j\le.375\log(t/j)$ here. The same frozen
induction and half-product seed apply by monotonicity of $P_j$
and $P_k\le.5\log t$. This proves the stated transfer.

Compared with the [parallel transfer, item 3](terminal-edge-ramsey.md),
the subtraction inside $2P$ drops from $\tfrac72\log B$ to
$\tfrac32\log B$. The ratio of the unrounded order envelopes is
$\exp[-(2+o(1))k\log B/B]$ for $B=B_k\to\infty$ and the same power.
Both estimates have the same threshold.

This deduction concerns two colors. It uses the terminal information
draft in two separate places. Using it only for the final pivots
would leave an unverified clique-count input at the new threshold.

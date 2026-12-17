# Thinning common neighborhoods before discard deletion

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


14 December 2026. The [Lean proof](../../../off-diagonal/README.md) verifies the factorial upper coefficient for every fixed $k\ge3$. It tracks surviving portions of fixed original common neighborhoods, caps a sum of normalized powers at one, and uses a tangent bound at restart. This page gives an alternative first-crossing argument using the [finite discard lemma](discard-finite.md). The pointwise asymptotic comparison at the end and the first-crossing variant remain drafts.

## Statement

Fix $k\ge5$. Suppose $G$ is a nonempty $K_k$-free graph on $n$ vertices, $\alpha(G)<t$ and its average degree is at most $U=t^{k-2+o(1)}$. Put $L=\log t$. Then the claim is

$$
 \boxed{\alpha(G)\ge(k-2-o(1))\frac{nL}{U}.} \tag{1}
$$

Every neighborhood is $K_{k-1}$-free. Thus an upper coefficient $C_{k-1}>0$ permits $U=(C_{k-1}+\epsilon)t^{k-2}/L^{k-3}$ for every fixed $\epsilon>0$ eventually. Taking $\epsilon\downarrow0$ in the resulting order bound gives

$$
 C_k=\frac{C_{k-1}}{k-2},\qquad C_4=\frac12,\qquad
 R(5,t)\le\left(\frac16+o(1)\right)\frac{t^4}{L^3}.
$$

Iteration gives upper coefficients $1/(k-2)!$ for fixed $k$. These are ceilings. The proof uses the independence cap during deletion and does not give a universal coefficient one for arbitrary $K_k$-free graphs of average degree $d$.

**At five.** For a surviving edge, its $m$ common neighbors induce a triangle-free graph of maximum degree below $t$. When one selection removes many of them at once, those lost vertices still have independence number below $t$, so they span many edges. Each such edge can be lost together in only as many ways as its closed common neighborhood allows. This bounds the second moment of the loss. High powers of $m$ then control all edges up to clock $(1-\eta)L$. By then the mean degree scale is $t^{2+\eta+o(1)}$ and the maximum edge codegree is at most $2t^{1+\eta+\delta}$ except on paths of negligible probability. The first phase earns nearly $L$ and discard deletion earns nearly $2L$, both in units $n/U$.

## First phase

Fix $0<\eta<1/2$ and $0<\delta<\eta/(10k)$. Use $X=(k-4-\eta)L$, $s=\lceil Xt^{10k}\rceil$ steps of length $\Delta=X/s$ and clock $x=i\Delta$. The binomial Ramsey bound gives $n\le t^k$ for large $t$. For the random induced remainder $H$ put

$$
 N=\mathbb E|H|,\quad M=2\mathbb E e(H),\quad q=M/N,\quad
 f=n/N,\quad y=fq/U,\quad w=\log f-x,\quad Q=t^{k-2}e^{-x}.
$$

Stop at $x=X$, $y\le L^{-2}$ or $w\ge\delta L/2$, including tests at zero. These are deterministic tests on the distribution. In a nonterminal step, for each current vertex $v$ of degree $d_v$, select it and remove $N_H[v]$ with probability $\Delta/q$, or discard it alone with probability $\Delta h_v/q$, where $h_v=(q-d_v)_+$. All moves are mutually exclusive and the unused probability does nothing. Before stopping,

$$
 q=Uy e^{-x-w}\ge t^{-\delta}Q,\qquad Q\ge t^{2+\eta}.
$$

Thus the total move probability is at most $2n\Delta$ and $N$ stays positive. The selected vertices are independent and anticomplete to the remainder. The phase uses only the low-degree discard.

## Controlling all clique intersections

For each initial $j$-clique $J$, $2\le j\le k-1$, let $S_J$ be its common neighborhood in $H$, taken empty once any vertex of $J$ is gone. Set $m_J=|S_J|$. Use the barriers

$$
 B_j(x)=t^\delta Q/t^{j-1}+t^{1+6(k-1-j)\delta}.
$$

Initially $m_J=O_k(t^{k-j-1})$ for $j\le k-2$ by the binomial bound inside the common neighborhood. Also $m_J=0$ for $j=k-1$, and $m_J<t$ for $j=k-2$. For $2\le j\le k-2$,

$$
 B_2\le 2t^\delta Q/t,\quad B_{j+1}/B_j\le t^{-6\delta},
 \quad B_j\ge t^{1+6\delta},\quad B_j(x+\Delta)\ge e^{-\Delta}B_j(x).
$$

We claim that the probability of any $m_J>B_j$ up to and including the deterministic stop is at most $t^{-20k}$ for large $t$.

**One-step loss.** On a path before the first crossing, fix a surviving $J$, $S=S_J$ and $m=|S|>0$. The maximum degree in $H[S]$ is at most $B_{j+1}$ by extending $J$ by one vertex. For $u\in H$ write $a_u=|N_H[u]\cap S|$. Any set of $a$ vertices spans at least $(a^2/t-a)/2$ edges by the random-order independence bound. Each edge of $H[S]$ lies in at most $B_2+2$ closed neighborhoods. Therefore

$$
 \sum_u a_u^2\le t\sum_u a_u+2t(B_2+2)e(H[S])
 \le t\sum_u a_u+t(B_2+2)mB_{j+1}. \tag{2}
$$

Set $D=\sum_u a_u+\sum_{v\in S}h_v=\sum_{v\in S}(1+d_v+h_v)\ge mq$. Selection of $u$ loses at least $a_u$ vertices of $S$ and discarding $v\in S$ loses one. Losing a vertex of $J$ can only reduce the next count further. For a fixed integer $r\ge2$, Taylor's inequality on $0\le a\le m$ gives
$(m-a)^r\le m^r-rm^{r-1}a+\binom r2 m^{r-2}a^2$.
Using (2) for these lower bounds on the losses gives

$$
 \mathbb E[m_{\rm next}^r\mid H]\le m^r+
 \frac{\Delta}{q}\left[-rm^{r-1}D+
 \binom r2 m^{r-2}\{tD+t(B_2+2)m B_{j+1}\}\right]. \tag{3}
$$

If $m\ge t^{-\delta} B_j$, then $t/m\le t^{-5\delta}$ and
$t(B_2+2)B_{j+1}/(qm)\le 3t^{-3\delta}$.
Consequently (3) is at most $m^r(1-r\Delta+O_r(\Delta t^{-3\delta}))$. The linear term absorbs the part of the quadratic term proportional to $D$ before using $D\ge mq$.

**Specialization to five.** Only the edge barrier $B=t^{2+\delta}e^{-x}$ is needed here. In (2) and (3) replace $B_2$ by $B$ and $B_3$ by the deterministic bound $t$ on degrees inside $S$. For $m\ge Bt^{-\delta}$ one has $m\ge t^{1+\eta}$ and
$$
 \frac{t(B+2)t}{qm}\le \frac{2t^{2+\delta}}{q}\le 2t^{-\eta+2\delta}.
$$
This is smaller than the error allowance above. The moving denominator now shrinks exactly by $e^{-\Delta}$ per step.

**First crossing.** Freeze all ratios $(m_J/B_j)^r$ at the first crossing of any barrier, or at the deterministic stop, whichever occurs first. Write $Z$ for one such stopped ratio. Above the threshold in (3), multiplication by at most $e^{r\Delta}$ for the moving denominator gives a conditional upper bound $(1+O_r(\Delta t^{-3\delta}+\Delta^2))Z$. Below the threshold $m_J$ never increases, so the increment is at most $(e^{r\Delta}-1)t^{-r\delta}$. Both estimates include a step that crosses. Iteration, using $Z_0=O_{k,r}(t^{-r\delta})$ and $s\Delta=O_k(L)$, gives

$$
 \mathbb E Z_{\rm end}\le O_{k,r}((1+L)t^{-r\delta}).
$$

There are at most $kt^{k^2}$ ratios. Choose $r\delta>k^2+21k$. A crossing leaves a frozen ratio above one, proving the claim by summation. Only these auxiliary ratios are frozen. The actual process and all pooled means continue on every path.


## Density and selections

Write $\langle g\rangle=\mathbb E\sum_{v\in H}g_v/N$, $v_+=\langle(d_v-q)_+^2\rangle/q^2$ and $P=6\mathbb E\,\#K_3(H)/N$. Before a step, $N=n/f\ge n t^{-k}$. On paths with no crossing, six times the triangle count is at most $B_2$ times twice the edge count. On all other paths it is at most $n^3$. Thus

$$
 P/q^2\le B_2/q+n^3t^{-20k}/(Nq^2)\le 2t^{-1+2\delta}+t^{-17k}.
$$

Let $p_N,p_M$ be the fractions lost from $N,M$ in one step. Each lies in $[0,2n\Delta]$. Counting vertices and edges killed by each move gives

$$
 p_N=\Delta(1+1/q+\langle h\rangle/q),\qquad
 p_M=\Delta(2\langle d^2\rangle-P+2\langle dh\rangle)/q^2 .
$$

Indeed the union of closed neighborhoods on an edge $uv$ has size $d_u+d_v-|N_H(u)\cap N_H(v)|$. Since $h_v=(q-d_v)_+$, we have
$(2p_N-p_M)/\Delta=2/q+P/q^2-2v_+$ and $\langle h\rangle=\langle(d-q)_+\rangle\le q\sqrt{v_+}$. Using $y\propto M/N^2$ and expanding the logarithms with error $O(n^2\Delta^2)$ gives, for large $t$,

$$
 \log y_{\rm next}-\log y\le\Delta(t^{-1/2}-2v_+),\qquad
 0\le w_{\rm next}-w\le\Delta(t^{-1/2}+\sqrt{v_+}).
$$

The positive probability of doing nothing preserves $M>0$ after a nonterminal step. Hence $y\le1+o(1)$ throughout. At every reached step with $y>L^{-2}$ the first bound gives $\sum_{i\text{ earlier}}\Delta v_{+,i}\le\log L+o(1)$. Cauchy in the second gives $w=O_k(\sqrt{L\log L})=o(L)$. The $w$ stop cannot occur alone. Even on a last step crossing the small-$y$ threshold, $w$ increases by at most $O(n\Delta)$.

At a small-$y$ stop the random-order bound in each remainder and Cauchy give
$\alpha(G)\ge N/(1+q)=n/(f+Uy)\gg nL/U$ since $f\le e^X t^{\delta/2+o(1)}=o(U/L^2)$. This includes stopping initially. Otherwise the clock reaches $X$ and the expected number selected is

$$
 \sum_{i<s}\Delta N_i/q_i=\frac nU\sum_{i<s}\frac{\Delta}{y_i}
 \ge (k-4-\eta-o(1))\,\frac{nL}{U}. \tag{4}
$$

## Restart on the remainder

At $X$, $q=t^{2+\eta+o(1)}$ by the two bounds on $y$ and $w=o(L)$. Call a nonempty remainder good when no crossing occurred. Let $N_g$ be the expected order counting just good outcomes. Then $N_g\ge N-nt^{-20k}=(1-o(1))N$. Every good outcome has edge codegrees at most $A=2t^{1+\eta+\delta}$. Its own average degree $d_H$ need not be close to $q$.

Use $D_H=d_H+q/L$ in the [finite discard lemma, (1)](discard-finite.md). Uniformly over good outcomes, $D_H\ge t^{2+\eta+o(1)}$, $D_H\le 2t^k$, so $1\le A\le D_H$ and

$$
 \min\{\log D_H,2\log(D_H/A)\}-100\log\log D_H
 \ge (2-2\delta-o(1))L .
$$

Cauchy, with expectation restricted to good outcomes **without renormalizing**, gives

$$
 \mathbb E[{\bf1}_g |H|/D_H]\ge
 \frac{N_g^2}{M+qN_g/L}\ge (1-o(1))\frac Nq
 \ge (1-o(1))\frac nU .
$$

Combine the independent set on each good remainder with the selections on its own path, keeping just the selections on other paths. The sum of the expected sizes lower bounds $\alpha(G)$. Adding (4) gives $(k-2-\eta-2\delta-o(1))nL/U$. First take $t\to\infty$ with all parameters fixed, then send $\eta,\delta$ to zero. This proves the draft claim.

## Scope

No lower construction is required when $U$ is a prescribed upper ceiling. When $U=R(k-1,t)=t^{k-2+o(1)}$, the same proof gives the normalized comparison $r_{k-1}(t)\ge(k-2-o(1))r_k(t)$ with the notation of the coefficient page. The only external size input for that version is the polynomial exponent of the preceding row. The argument is for fixed $k$ and does not supply a useful finite threshold.

## Checks

The exact diagnostic checks the loss of order and edges by enumerating the possible moves, then checks (2) and (3) with the observed maximum common-neighborhood sizes in place of $B_j$. It uses six controls including complete multipartite graphs and 80 seeded random graphs. VM job `clique_thinning_1214_check` exited 0 with 172 degree checks, 13,546 overlap checks and 40,638 moment checks at powers 2, 5 and 32. These tests concern the single-step inequalities. They do not certify the barrier argument or the asymptotic conclusion.

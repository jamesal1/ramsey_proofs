# Macroscopic erasure and exceptional independent subsets

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. All graphs are triangle-free. Write $a=\alpha(G)\to\infty$, $L=\log a$, $i_k$ for the number of independent $k$-sets, $X(P)=|V\setminus N[P]|$, and $h(t)=t-t^2/2$. Assume the interior profile

$$
\log i_{\lfloor ta\rfloor}=(h(t)+o(1))aL\qquad(0<t<1). \tag{P}
$$

The [coefficient estimates](independent-counts.md) imply (P) if $n\sim a^2/L$. We use their order-sensitive upper bound (7), plus the mean extension estimates from the [fixed-size argument](fixed-size-residuals.md). The latter give (P) also at moving interior ranks with $k/a\to t$, by summing log ratios.

## One exceptional subset is enough to exclude a terminal set

Fix $0<u<t<1$, $k/a\to t$, $j/a\to u$ and $0<\delta<1-u$. Take a uniform independent $k$-set $S$. Then

$$
\Pr\big(\exists P\subset S:\ |P|=j,\ X(P)\le a^{2-u-\delta}\big)
\le \exp\big((-g\delta+o(1))aL\big),\qquad
g=(t-u)-\frac{(t-u)^2}{2(1-u)}. \tag{1}
$$

In particular the choice of $P$ can depend on the entire terminal set. There is no assumption that a prefix is itself uniform.

Indeed for each such $P$ the graph $G-N[P]$ has independence at most $a-j$. Its number of independent $(k-j)$-sets is at most
$\exp((g(1-u-\delta)+o(1))aL)$ by (7) of the coefficient estimates with $z\le a^{1-u-\delta+o(1)}$. If there is no completion the bound is automatic. Multiply by $i_j$, divide by $i_k$ and use $h(t)-h(u)=(1-u)g$. This counts all possible offending subsets, even if the same terminal set occurs many times.

In fact the same argument excludes any prefix with fewer than $\exp((h(t)-h(u)-\epsilon)aL)$ completions, at probability cost at most $\exp((-\epsilon+o(1))aL)$. This version uses only the counts, without triangle-freeness.

**A sufficient test for a better Ramsey constant.** Suppose every independent $k=\lfloor ta\rfloor$ set in every candidate graph contains such an offending $j=\lfloor ua\rfloor$ subset for some fixed $\delta$. The unconditional upper estimate for $i_j$ then gives $\log i_k\le(h(t)-g\delta+o(1))aL$ without (P). By the [coefficient lower bound](independent-counts.md#a-sufficient-condition-for-a-ramsey-improvement), the Ramsey upper coefficient is at most
$$
\max\{t,t^2/(t^2+2g\delta)\}.
$$
For example at $u=1/4,t=1/2$, $g=5/24$, so this is $\max\{1/2,1/(1+5\delta/3)\}$. The hypothesis remains open.

## Macroscopic random erasure

On every compact interior interval of terminal ranks, exclude the exceptional ranks in the window estimate of exponential restoration, at most $O(L^4)$ ranks. For any remaining sequence $k/a\to t$ and fixed $0<u<t$, retain a uniform $j$-subset $P$ of $S$, $j/a\to u$. Then
$$
\mathbb E X(P)=a^{2-u+o(1)},\qquad
\frac{\log X(P)}{L}\xrightarrow{\Pr}2-u. \tag{2}
$$
In particular, erasing $(t-u+o(1))a$ vertices multiplies availability by $a^{t-u+o(1)}$ in probability on the logarithmic scale. This does not assert relative concentration at that scale.

### Contact estimate

For each $z\notin S$ set $C_z=|N(z)\cap S|$ and $M_r(S)=\#\{z\notin S:C_z=r\}$. Define
$$
F_S(y)=\sum_{z\notin S} y^{C_z},\qquad 0<y<1.
$$
We first show
$$
\mathbb E F_S(y)\le a^{2-t+ty+o(1)}. \tag{3}
$$
Put $R=R_k=(k+1)i_{k+1}/i_k=a^{2-t+o(1)}$, and $b=\lceil tL\rceil$. For $0\le r\le b$ let $H$ be the residual of a uniform $(k-r)$-set. The contact identity gives
$$
\mathbb E M_r=(i_{k-r}/i_k)\mathbb E_{k-r}\sum_{w\in H}\binom{d_w}r .
$$
The degrees refer to $H$. Under the law of a marked surviving vertex, weighting each residual by its order, the degree $D$ satisfies
$$
\mathbb E (D-b)_+^b\le
\frac{b! n}{R_{k-r}}\frac{i_{k-r+b}}{i_{k-r}} .
$$
This follows from the same identity with $b$ contacts, bounding their number by $n$. The window estimate gives $R_\ell/R=\exp(O(L^{-2}))$ for $|\ell-k|\le 2b$. Hence the last ratio of counts is $(1+o(1))(R/k)^b$. Since $n\le a(a+1)$, $(n/R_{k-r})^{1/b}\le e^{1+o(1)}$. By Stirling and the triangle inequality for norms,
$$
\|D\|_b\le b+(1+o(1))bR/k=(1+o(1))bR/k .
$$
Here $R/k\to\infty$. Lower moments are bounded by the same norm. Using $i_{k-r}/i_k=(1+o(1))(k/R)^r$ yields uniformly
$$
\mathbb E M_r\le(1+o(1))R\,\frac{((t+o(1))L)^r}{r!}\qquad(0\le r\le b).
$$
Summing with weights $y^r$ gives (3) through $b$. The rest contributes at most $ny^b$ with exponent $2+t\log y<2-t+ty$.

For a given $S$ the exact erasure formula is
$$
\mathbb E[X(P)\mid S]= k-j+\sum_{z\notin S}\frac{(k-j)_{C_z}}{(k)_{C_z}}
\le k-j+ F_S((k-j)/k),
$$
where subscripts are falling factorials. Use (3) by taking a slightly larger fixed $y$ and then letting it decrease to $1-u/t$. This bounds the mean in (2) from above. Equation (1) bounds it from below and gives the lower probability tail. Markov gives the upper probability tail.

## An impossible contact pattern

For each fixed $0<y<1$, (1) and the erasure formula with $k-j=\lfloor yk\rfloor$ give $F_S(y)\ge a^{2-t+ty-o(1)}$ with high probability, since the term $k-j$ is negligible. Markov and (3) give the reverse exponent. These bounds hold simultaneously at any finite list of fixed $y$.

For $0<x<t$ put $I_t(x)=t-x+x\log(x/t)$. For **every** fixed $\epsilon>0$ and $\gamma>0$, with probability tending to one,
$$
\#\{z\notin S: |C_z/L-x|<\epsilon\}\ge a^{2-I_t(x)-\gamma}. \tag{4}
$$
In particular, it is impossible that a positive fraction of the terminal sets at these ranks exhibit a polynomial shortage of contacts in this window.

To prove (4) choose $y=x/t$. Under the law on exterior vertices proportional to $y^{C_z}$, $C_z/L$ concentrates at $x$ in probability over $S$. Indeed for small fixed $s>0$ with $ye^s<1$, the mass above $(x+\eta)L$ is at most
$$
e^{-s(x+\eta)L} F_S(ye^s)/F_S(y)
=a^{x(e^s-1)-s(x+\eta)+o(1)}
$$
with high probability, a negative exponent for sufficiently small $s$. Use $-s$ for the lower tail. Thus the window of radius $\eta<\epsilon$ carries at least half the mass with high probability. Its unweighted size is at least $F_S(y)y^{-(x-\eta)L}/2$. Choose $\eta$ small to obtain (4).

More precisely for the cumulative low-contact tail,
$$
\frac1L\log\#\{z\notin S:C_z\le xL\}\xrightarrow{\Pr}2-I_t(x).
$$
The upper bound follows from $y^{-xL}F_S(y)$. For the lower bound use (4) at a point just below $x$ and take that point up to $x$. At $x=0$ use the fixed-size order result directly. This counts vertices inside one typical fixed-size sample. An average over all samples would not give this lower bound.

The restriction is consistent with a Poisson lower-tail exponent. It does not by itself exclude (P).

## Relative entropy of a macroscopic path

Order the terminal set uniformly at random. Write $Q$ for the resulting path of prefixes from size $j$ to $k$ and $P_{\rm grow}$ for uniform growth starting at a uniform independent $j$-set, with failure recorded. At the same good terminal ranks as (2),
$$
D_{\rm KL}(Q\Vert P_{\rm grow})=o(a\log a).
$$
Indeed by the path likelihood identity this is the sum for $j\le l<k$ of $\mathbb E_Q\log X(P_l)-\log R_l$. At every fixed interior time $l/a\to w\in(u,t)$ both terms divided by $L$ tend to $2-w$ by (2), bounded convergence and the fixed-size mean estimate. For the first term $1\le X(P_l)\le n$ along a completed path. The normalized summands are uniformly bounded, so integrate the step functions on $[u,t]$. This does not establish total variation convergence or even $o(a)$ relative entropy.

## A countermodel to a purely local contradiction

We can realize the contact exponents, the all-subsets availability constraint, approximate regularity and small four-cycle count simultaneously around **one designated independent set** in a triangle-free graph. The parameter $A$ below is a reference scale, **not** the graph's independence number. This example deliberately separates the local tests from the missing global independence constraint.

Fix $0<t<1$. Put $\ell=\log A$, $\rho=\ell/A$, $N=\lfloor(1-\ell^{-1})A^2/\ell\rfloor$, $k=\lfloor tA\rfloor$. Use a designated independent $S$ of size $k$ and split the $N$ exterior vertices as evenly as possible into two independent classes.

1. Join $S$ to the exterior independently with probability $\rho$ per pair.
2. Independently propose edges between the two exterior classes with probability $2\rho$. Discard every proposal whose endpoints have a common neighbor in $S$.

The graph is triangle-free. With probability tending to one all degrees are $(1+o(1))A$ and at most $A$. Indeed the degrees to the opposite exterior class before discards and the degrees from $S$ have mean $A-A/\ell+O(1)$. Chernoff and a union bound put all of these within $A/(4\ell)$ of that mean. Exterior contact counts are uniformly $O(\ell)$ by the same argument. Conditional on these first-stage bounds, at most $O(A\ell)$ possible partners of any given exterior vertex share a contact. Hence at most $O(\ell^2)$ proposed edges per vertex are discarded with high probability, using a binomial tail and a union bound. Every pair before discards has $O(\ell)$ common neighbors with high probability by domination by a binomial with mean at most $(N+k)4\rho^2=O(\ell)$. Thus the squared codegree sum is at most $O(\ell)$ times the sum of codegrees, which gives $C_4=o((N+k)A^3)$.

For every $P\subseteq S$ simultaneously the number of exterior vertices missing $P$ is
$$
(1+o(1))N(1-\rho)^{|P|}.
$$
Indeed each marginal count is binomial, and its mean is at least $A^{2-t+o(1)}\gg A\ell^2$. A relative error $1/\ell$ suffices for the Chernoff bound to beat all $2^k$ choices. The $k-|P|$ available internal vertices are negligible. Thus for every erasure of $m$ vertices, $X(P)/X(S)=(1+o(1))e^{m\rho}$, uniformly even for $m$ proportional to $A$, since $k\rho^2=o(1)$. This is a relative statement about total availability, not about a small difference. At $m\rho\to c>0$ the contact count of an available exterior vertex follows $\mathrm{Bin}(m,\rho)$ before conditioning on the graph. For each fixed contact level its expected count is asymptotic to $N(1-\rho)^{k-m}e^{-c}c^r/r!$ for a specified erasure. The same Chernoff argument gives the Poisson proportions, including uniformly over erasures of that size.

Before any erasure each exterior contact count is $\mathrm{Bin}(k,\rho)$ independently. For fixed $0<x<t$, Stirling at $\lfloor x\ell\rfloor$ and the binomial lower-tail bound give probability $A^{-I_t(x)+o(1)}$ of at most $x\ell$ contacts. Concentration gives $A^{2-I_t(x)+o(1)}$ such vertices. All these assertions for finitely many fixed tests can be imposed simultaneously.

Yet either exterior class is independent of order about $N/2\gg A$. This proves a limitation of a proposed contradiction based solely on the listed tests for one set. It gives no counterexample to the Ramsey conjecture. A stronger attack should constrain the exterior independence number or the consistency of the contact laws across many terminal sets.

## Using the global cap inside the low-contact set

Return to the actual independence number $a$ and the good terminal ranks used in (2). Set $U_x=\{z\notin S:C_z\le xL\}$. For each fixed $0<x<t/2$ we have
$$
e(G[U_x])=a^{3-2I_t(x)+o(1)}
\quad\text{with high probability}. \tag{5}
$$
In particular a polynomial excess or deficit of internal edges relative to $|U_x|^2/a$ is impossible in a positive proportion of samples. The result leaves logarithmic factors unresolved.

For the lower bound write $M=|U_x|=a^{2-I_t(x)+o(1)}$. Since $\alpha(G[U_x])\le a$, random ordering forces mean degree $d_x\ge M/a-1$. Now the triangle-free average-degree bound gives
$$
2e(G[U_x])\ge (1-I_t(x)-o(1))M^2 L/a.
$$
The same bound applies to any subset of $U_x$ with order $a^{2-I_t(x)+o(1)}$. In particular a fixed positive fraction cannot be independent.

For the upper bound mark an oriented edge $zw$ outside $S$. Because the graph is triangle-free its two endpoints have disjoint contact sets. When both lie in $U_x$, the union has size $r\le 2xL$. Removing that union leaves a uniform-counting problem at rank $k-r$, with both endpoints in the residual graph $H$. The expected number of oriented edges with this union size is at most
$$
\frac{i_{k-r}}{i_k}\,\mathbb E_{k-r}
\sum_{zw\text{ oriented in }H}\binom{d_z+d_w}r
\le \frac{i_{k-r}}{i_k}\frac{2^r}{r!}
\mathbb E_{k-r}\sum_{z\in H} d_z^{r+1}.
$$
The first inequality ignores compatibility of the reinserted vertices. The second follows by convexity for $r\ge1$, and by equality at zero. Since $r+1\le b$ for large $a$, the marked moment estimate above bounds this by
$$
(1+o(1))R\,\frac{bR}{k}\,
\frac{((2t+o(1))L)^r}{r!}.
$$
Here the $o(1)$ inside the power can be taken uniformly. Summing up to $\lfloor2xL\rfloor$, Stirling gives exponent $3-2t+2x(1+\log(t/x))=3-2I_t(x)$. Markov proves the upper exponent. The range restriction comes from the number of degree moments used, not from a claim of a phase transition.

This still does not exclude the profile. The model above shows why the *placement* of these edges matters. A useful next obstruction would be a large sparse subset inside $U_x$ forced by the compatibility of the contact rows, despite its required edge count.

# Residual graphs of uniform independent sets at a prescribed size

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. All logarithms are natural. We use the [contact identity and coefficient estimates](independent-counts.md). This argument works directly with the uniform distribution on independent sets of size exactly $k$. Conditioning a concentration statement for a random size on the event that the size equals $k$ would need a separate probability estimate.

## Result

Let $G$ be triangle-free, $a=\alpha(G)\to\infty$, $L=\log a$, and $i_k$ its independent set counts. Assume the interior profile

$$
\frac{\log i_{\lfloor ua\rfloor}}{aL}\longrightarrow h(u)=u-u^2/2
\quad (0<u<1). \tag{P}
$$

The [counting bounds](independent-counts.md) give (P) if $n\sim a^2/L$. The [tilted argument](tilted-counts.md) also derives (P) from equality at one interior fraction.

For any sequence $k/a\to t\in(0,1)$ choose $S$ uniformly at size $k$. Put $H=G-N[S]$, $X=|H|$, $Y=2e(H)$, $R_k=\mathbb E_k X$. Then

$$
R_k=a^{2-t+o(1)}.
$$

With probability tending to one,

$$
X=a^{2-t+o(1)},\qquad d(H)\sim XL/a,\qquad
\alpha(H)\sim a-k. \tag{1}
$$

All but a vanishing fraction of the vertices have degree $(1+o(1))XL/a$. In fact the mean square relative deviation tends to zero in probability. For each fixed $0<s<1-t$,

$$
\frac{\log i_{\lfloor sa\rfloor}(H)}{aL}
\ \xrightarrow{\Pr}\ (1-t)s-s^2/2. \tag{2}
$$

A zero count has log equal to minus infinity. At $t=1/2$, $s=1/4$, a typical half-size set has $\exp((3/32+o(1))aL)$ extensions to about three quarters of maximum size.

## Mean extension counts

Every neighborhood is independent, so $\Delta(G)\le a$ and $n\le a(a+1)$. Write $X_j,Y_j$ for the analogous variables at size $j$, and $B_j=\mathbb E_j Y_j/R_j$ for $j<a$. Counting one and two ordered extensions gives

$$
R_j=(j+1)i_{j+1}/i_j,\qquad
R_{j+1}=R_j-1-B_j+\operatorname{Var}_j(X_j)/R_j. \tag{3}
$$

In particular $R_j\le R_{j+1}+a+1$. For any positive integer $r$ with $j+r\le a$, the contact identity implies

$$
R_j\,\frac{(B_j-r)_+^r}{r!}
\le \mathbb E_j\sum_{v\in H_j}\binom{d_{H_j}(v)}r
\le n\,\frac{i_{j+r}}{i_j}.
$$

The first inequality is Jensen over marked surviving vertices. The second counts each enlarged set with a marked exterior vertex, whose $r$ contacts specify what to remove. Thus

$$
B_j\le r+(r!n/R_j)^{1/r}\frac{\max_{j\le l<j+r}R_l}{j+1}. \tag{4}
$$

**Upper bound.** Choose $j\ge k$ maximizing $R_j$ over the remaining sizes. Along a subsequence write $j/a\to u\ge t$ and $R_j=a^{1+b+o(1)}$. We need only consider $b>0$. Since $R_j\le(a-j)(a+1)$, any fixed multiple of $L$ is an admissible window for large $a$. With $r=\lceil cL\rceil$, $c>0$, Stirling in (4) gives

$$
\limsup\frac{a B_j}{R_j L}\le \frac{c}{eu}\exp((1-b)/c).
$$

For a lower bound take the disjoint union of one copy of the residual graph for every independent $j$-set. Its average degree is $B_j$ and its independence fraction is at most $(a-j)/R_j$. The random ordering bound gives $B_j+1\ge R_j/(a-j)$, and the triangle-free average-degree bound $\alpha/N\ge(1-o(1))\log d/d$ gives

$$
\frac{aB_j}{R_j L}\ge (b-o(1))\frac{a}{a-j}.
$$

A short proof of the average-degree bound is in the [tilted note](tilted-counts.md#sharp-residual-graphs-and-a-converse). Hence $u<1$. Infimizing over $c>0$ gives $b/(1-u)\le (1-b)/u$ (also for $b=1$ by taking $c\downarrow0$). Thus $b\le1-u\le1-t$. This upper argument did not require (P).

**No large downward jumps.** Suppose along a subsequence $R_k\le a^{2-t-\epsilon}$ with $0<\epsilon<1-t$. Fix $r=\lceil L\rceil$. For $j\ge ta/2$ with $R_j\ge1$ and $j+r\le k$, (4) implies

$$
B_j\le r+C_t(L/a)\max_{j\le l<j+r}R_l
$$

since $n\le a(a+1)$. Set $P_j=\max(1,R_j,\ldots,R_k)$. For the last $r$ steps $P_{k-r}\le1+R_k+r(a+1)$. Earlier, (3) gives
$P_j\le P_{j+1}+1+r+C_t(L/a)P_j$ (trivial when $R_j<1$). Iterating over $\delta a$ steps therefore gives

$$
P_{k-\lfloor\delta a\rfloor}
\le (1+R_k+O(aL))\exp(2C_t\delta L)
\le a^{2-t-\epsilon/2}
$$

for sufficiently small fixed $\delta>0$. On the interval of ranks from $(t-3\delta/4)a$ to $(t-\delta/4)a$ the log increments $\log(i_{j+1}/i_j)$ are consequently at most $(1-t-\epsilon/2)L+O_t(1)$. This contradicts (P), whose secant slope on that interval is greater than $1-t$. This proves the mean claim, including for moving $k/a\to t$. The estimates are uniform on compact interior intervals by subsequence extraction.

## Typical residual order

The upper tail follows from Markov. For the lower tail put $x=a^{2-t-\epsilon}$ with $0<\epsilon<1-t$. Every predecessor of a set with $X\le x$ has residual order at most $x+a+1$, since removing one selected vertex restores at most its closed neighborhood. Counting predecessors gives

$$
\Pr_k(X\le x)\le\frac{x+a+1}{R_{k-1}}=o(1).
$$

This gives the exponent, without claiming $X/R_k\to1$ at every rank.

## A localized contact inequality

For real $x>0$ and $r\ge1$,

$$
\mathbb E_k\left[\mathbf1_{X\le x}\sum_{v\in H}\binom{d_H(v)}r\right]
\le n\left(\frac{x+r(a+1)}{k+1}\right)^r. \tag{5}
$$

Any $r$ neighbors of $v$ in $H$ can be added as an unordered set by triangle-freeness. The enlarged set still has residual order at most $x$. The inverse is determined by $v$ and its contacts. Bound the number of such enlarged sets by stepping back $r$ times. At each step every predecessor has residual order at most $x+r(a+1)$, offers at most that many extensions, and every child has at least $k+1$ predecessors. Divide by $i_k$ to obtain (5).

Fix $\eta>0$ and restrict $X$ to $[a^{2-t-\epsilon},a^{2-t+\epsilon}]$ for sufficiently small fixed $\epsilon>0$. Cover this interval by $O(L)$ bins $x/(1+\rho)<X\le x$ with fixed $0<\rho<\eta$. Take $r=\lceil tL\rceil$. By (5) the expected fraction of vertices above degree $(1+\eta)XL/a$, counted only on a particular bin, is at most

$$
\frac{1+\rho}{x}
\,n\left(\frac{x+r(a+1)}{k+1}\right)^r
\bigg/\binom{\lceil(1+\eta)xL/((1+\rho)a)\rceil}{r}
\le a^{\epsilon-t\log((1+\eta)/(1+\rho))+o(1)}.
$$

Here $x/a$ grows polynomially and Stirling gives the displayed exponent. Choose $\epsilon$ small enough to make it negative. Summing the bins shows that the high-degree fraction vanishes in probability. Taking a sufficiently large fixed $\eta$ with, for example, $\rho=1$, the exponent can be made less than $-3$. Multiplication by $n$ then shows $\Delta(H)=O_t(XL/a)$ with high probability.

It follows that $d(H)\le(1+o(1))XL/a$ in probability. Conversely $d(H)+1\ge X/(a-k)$, so $\log d(H)\ge(1-t-o(1))L$. The triangle-free average-degree bound and $\alpha(H)\le a-k$ force $d(H)\ge(1-o(1))XL/a$ and $\alpha(H)\sim a-k$. The normalized degree distribution has bounded maximum with high probability, negligible upper tail above $1+\eta$ for each $\eta>0$, and mean tending to one. Hence its mean square deviation from one tends to zero. This proves (1).

## Extension counts

For $l=\lfloor sa\rfloor$, apply [the finite coefficient bound (4)](independent-counts.md#a-lower-bound-for-each-coefficient) to $H$. With $q=1-d(H)/X$, we have $q^{l-1}=a^{-s+o(1)}$ and $Xq^{l-1}\gg a$, so its correction term is negligible. Taking logs gives

$$
\log i_l(H)\ge l\log X-\log(l!)+\binom l2\log q-o(a)
=\big((1-t)s-s^2/2+o(1)\big)aL
$$

with high probability. Conversely
$\mathbb E_k i_l(H)=\binom{k+l}k i_{k+l}/i_k$.
The mean ratio estimate in (3) gives (P) also at moving interior ranks by summing log increments. Thus the expectation has the same leading exponent and Markov gives (2).

## Variance across ranks

The following stronger necessary condition holds for every $0<u<v<1$:

$$
\sum_{j=\lceil ua\rceil}^{\lfloor va\rfloor}
\log\left(1+\frac{\operatorname{Var}_j(X_j)}{R_j^2}\right)=o(L). \tag{6}
$$

First we justify the moment bound $\mathbb E_k Y\le(1+o(1))(L/a)\mathbb E_k X^2$. Fix $\eta>0$ and choose $\rho<\eta$ positive and $\epsilon$ as above, with $3\epsilon<t\log((1+\eta)/(1+\rho))$. Write $x_\pm=a^{2-t\pm\epsilon}$.

* Above $x_+$ the probability is smaller than any inverse power of $a$. Indeed, take $r=\lceil L\rceil$. Each such set has at least $(x_+-r(a+1))^r$ ordered extensions, whereas their unconditional mean is $\prod_{j=k}^{k+r-1}R_j=a^{(2-t+o(1))r}$. Thus even the trivial $Y\le n^2$ suffices.
* Below $x_-$ apply (5) once at $x_-$ with the degree threshold $C x_- L/a$ and $r=\lceil tL\rceil$. The expected number of vertices above this threshold on that event is at most $n a^{-t\log C+o(1)}$ by Stirling. Choose $C$ so the expectation is $o(a^{-3})$. The other vertices contribute at most $C x_-^2L/a=o(R_k^2 L/a)$.
* On the middle bins, outside an event of probability $o(a^{-4})$ all degrees are at most $C' XL/a$, by taking the large constant in the maximum-degree argument sufficiently large. The contribution of vertices above $(1+\eta)XL/a$ on the good event is at most
$$
C' x_+^2(L/a)\,a^{\epsilon-t\log((1+\eta)/(1+\rho))+o(1)}
=o(R_k^2L/a).
$$
The remaining contribution is bounded by $(1+\eta)(L/a)\mathbb E_k X^2$.

Let $\eta\downarrow0$. Since $R_k\gg a$ on compact interior intervals, the two-extension identity now yields, uniformly there,

$$
\frac{R_{k+1}}{R_k}
=\frac{\mathbb E_k(X^2-X-Y)}{R_k^2}
\ge \left(1-(1+o(1))L/a\right)
\left(1+\frac{\operatorname{Var}_k(X)}{R_k^2}\right).
$$

Sum logarithms. The left side after taking logs telescopes to $-(v-u+o(1))L$ by the mean exponent. The first factor accounts for that entire drop, proving (6). In particular the relative variance is $o(L/a)$ outside $o(a)$ exceptional ranks in the interval. This does not locate the exceptions or exclude a single exceptional midpoint. A fixed positive multiple of $L/a$ at a positive fraction of interior ranks would contradict (P).

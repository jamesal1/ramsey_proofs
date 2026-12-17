# Growth and erasure with a selected terminal family

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 14 December 2026. The goal is to handle selection
by a property of the *whole* independent set, including selection
by the number of compatible completions. The proof uses the
[density inequality for several order scales, (6)](residual-contacts.md#an-independence-bound-for-several-order-scales).

## Statement

Let $G$ be triangle-free, $a=\alpha(G)\to\infty$, $L=\log a$,
$M=aL$, $h(t)=t-t^2/2$. Let $S$ have **any** law on independent
$k$-sets, $k/a\to T\in(0,1)$. Uniformly order $S$ after sampling.
Write $P_j$ for the first $j$ vertices and $\pi_j$ for the
conditional law of the next vertex. We may also condition on
side information $Z$ supplied before the random ordering. All
entropies use natural logs.

At rank $j$, after drawing $v$ from $\pi_j$, define
$$
b_j(v)=\frac{\log(1/(a\pi_j(v)))}L,\qquad r_j=1-j/a .
$$
For each fixed $0<\epsilon<T$ we obtain
$$
\boxed{\frac{H(S\mid Z)}M+
\frac{(1-T)^2}{2a}\sum_{j\le (T-\epsilon)a}
\mathbb E (b_j(v)-r_j)^2\le h(T)+o(1).} \tag{1}
$$
In particular at full entropy $H(S\mid Z)/M\to h(T)$, at
**every** sequence of interior ranks $j/a\to u\in(0,T)$,
$$
 -\log_a\pi_j(v)\ \longrightarrow\ 2-u
 \quad\text{in mean square},\qquad
 H(P_j\mid Z)=(h(u)+o(1))M . \tag{2}
$$
Here $P_j$ denotes the unordered set in the entropy formula.
Conditional on that set, the order already seen is uniform and
uninformative. In particular $D(\mathcal L(P_j\mid Z)\Vert U_j)$
averaged over $Z$ is $o(M)$ by the [coefficient upper bound](independent-counts.md),
where $U_j$ is uniform on all independent $j$-sets.

## Which growth law?

For terminal weights $w(S)\ge0$ let
$C(P)=\sum_{S\supseteq P}w(S)$, at fixed side information.
On reachable prefixes the exact reverse of erasing is
$$
 \pi_j(v)=\frac{C(P_j\cup\{v\})}{(k-j)C(P_j)}.
$$
For a compatible pair of pieces the weight may be the product
of both extension counts, summed over all allowed markings of
the same terminal set. All compatible marks must be counted
when that is the sampling law.

Write $X(P)=|G-N[P]|$. Let $Q$ denote ordered erasure read
forward, and $P_{\rm grow}$ uniform growth from the empty set,
allowing failure. The chain rule gives
$$
D(Q\Vert P_{\rm grow})
=\sum_{j<k}\mathbb E\log X(P_j)-H(S)-\log k! . \tag{3}
$$
With $Z$ known at the start use conditional entropy and average
the divergence. Equivalently each term is the divergence of
$\pi_j$ from the uniform distribution on the available vertices.
The entropy of the terminal law replaces the log number of
independent sets in the unrestricted comparison.
Conditioning the growth law itself on a terminal event would
change its transition probabilities too. Equation (3) compares
to the original growth law throughout.

## One-step square loss

Fix a positive cutoff $\delta$ and stop with at least $\delta a$
unrevealed vertices. For this calculation use
$b_v=\log(C/(a\pi_v))/L$ with constant $C=e/\delta$.
The shift from (1) is $O_\delta(1/L)$. Write
$B=\sum\pi_v b_v$ and $W=\sum\pi_v b_v^2$, conditional on the
current state. Omit zero masses. Since the next vertex is
uniform among the remaining positions, $\pi_v\le1/(\delta a)$.
Use only steps where this holds also after the next reveal.
The bound $|G|\le a(a+1)$ implies $W\le1+o(1)$ uniformly.
Indeed the mass with $b_v>1+y$ is at most $2C a^{-y}$ for $y>0$,
and integrating the tail gives the claim.

Let $\rho_v=\pi(N[v])$. After the next reveal, the new
probability $\pi'_v$ has mean $\pi_v$ by exchangeability
and vanishes with probability at least $\rho_v$. The function
$z\mapsto z\log^2(C/(az))$, continued by zero at zero, is
concave on $[0,1/(\delta a)]$ by its second derivative.
Apply Jensen on the event that the revealed point misses $N[v]$.
Writing $l=-\log(1-\rho_v)$, the loss in the contribution to
$W$ is at least
$$
\pi_v\big[2b_v l/L-l^2/L^2\big]\ge 2\pi_v b_v\rho_v/L .
$$
Indeed $\pi_v/(1-\rho_v)\le1/(\delta a)$ gives $Lb_v\ge l+1$,
and $2(l+1)(l-1+e^{-l})\ge l^2$ by differentiation.
Summation proves the finite inequality
$$
 W-\mathbb E[W'\mid P_j,Z]\ge (2/L)\sum_v\pi_v b_v\rho_v. \tag{4}
$$

## Lower bound on the forced loss

Let $r=1-j/a$. The available graph has independence at most
$ra$. Put $p=L/a$. The multiscale density inequality gives
$$
 \sum_v\pi_v b_v\rho_v
 \ge\sum_{v\sim w}\pi_v\pi_w\sqrt{b_v b_w}
 \ge p(B^2/r-o(1)), \tag{5}
$$
with directed edges. The first step symmetrizes and discards
the diagonal. For the second, bin $b_v$ in intervals
$[\beta,\beta+\eta)$ of fixed small width $\eta$, omitting
$b_v<\eta$ and $b_v>1+\eta$. Along a subsequence retain bins
of positive limiting mass $m_\beta$. Independently retain
each vertex in a bin with probability $\pi_v a^{1+\beta}/C$.
The retained order concentrates at
$m_\beta a^{1+\beta}/C$, using the actual bin mass here.
Apply (6) of the [class inequality](residual-contacts.md#an-independence-bound-for-several-order-scales)
with coefficients $m_\beta\sqrt\beta$ times the ratio of
actual retained size to expected size. On the concentration
event these are bounded and the left side tends to
$(\sum m_\beta\beta)^2$. In the quadratic term the size ratios
cancel the denominators. Its expectation is at most
$p^{-1}\sum_{v\sim w}\pi_v\pi_w\sqrt{b_vb_w}$ by independent
retention and nonnegativity, even after discarding outcomes
outside the concentration event. Let $\eta$ decrease to zero.
The discarded first moments vanish by the tail bound. This
proves (5) uniformly by taking a subsequence of any proposed
violations.

## Summing the loss

Use $m=k-\lceil\delta a\rceil$, $t=m/a$, $d=1-t$ and
$r=1-j/a$. For $j\le m$ take the potential
$$
\Phi(r,W)=\frac{r^2-d^2}{4}+
 \frac{1-d^2/r^2}{4}W .
$$
It vanishes at $j=m$. Equations (4) and (5) give
$\mathbb E W'\le W-2B^2/(ar)+o(1/a)$ conditionally.
Substitute this upper bound in $\Phi(r-1/a,\cdot)$ and expand
the deterministic coefficients. With $r$ bounded away from zero,
$$
a\big(\Phi-\mathbb E[\Phi'\mid P_j,Z]\big)
\ge B+\frac{(B-r)^2}{2r}
       +\frac{d^2}{2r^3}(W-B^2)-o(1). \tag{6}
$$
The last two terms together dominate
$d^2\sum_v\pi_v(b_v-r)^2/2$. Initially $\Phi\le h(t)+o(1)$.
The chain rule for the first $m$ ordered vertices gives
$H(P_m\mid Z)/M=a^{-1}\sum_{j<m}\mathbb E B_j+o(1)$ after
subtracting $\log m!$. Completing the last $\lceil\delta a\rceil$
positions costs at most $(\delta+o(1))M$ by the subset bound.
Sum (6), keep only the indicated ranks in (1), and then let
$\delta\downarrow0$. This also removes the constant shift.

At equality, for any fixed cutoff the integrated square error
in the interior vanishes. Both $\mathbb E B_j$ and $\mathbb E W_j$
for the shifted scores are nonincreasing up to that cutoff by
concavity and exchangeability. Their limits in integrated absolute
error are $1-j/a$ and $(1-j/a)^2$, respectively. Squeezing between
nearby intervals gives pointwise convergence at every interior
sequence of ranks. This proves (2), using the chain rule again.

## What the comparison can detect

Suppose the next choice puts conditional probability at least
$\beta$ on a prefix-dependent pool of size at most
$a^{2-j/a-\gamma}$, with probability at least $\theta$ over
the state, at $\lambda a$ interior ranks. For fixed positive
parameters the cost in (1) is at least
$(1-T)^2\lambda\theta\beta\gamma^2/2-o(1)$.
Indeed for any $0<\gamma'<\gamma$ the pool carries at most
$a^{\gamma'-\gamma}$ probability on vertices whose surprisal
is at least $(2-j/a-\gamma')L$. Let $\gamma'\uparrow\gamma$.
This works for pools chosen after the prefix and side information
are known, before the next reveal.

If the law is uniform on a terminal family of fraction
$\exp[-(\xi+o(1))M]$ among all independent $k$-sets and $Z$ is
absent, the resulting loss $\Delta$ implies
$\log i_k/M\le h(T)-\Delta+\xi+o(1)$.
At candidate order $(c+o(1))a^2/L$ with $T<c$,
the [coefficient lower bound](independent-counts.md) therefore
forces $c\le T^2/(T^2+2(\Delta-\xi))$ when $\Delta>\xi$.
An arbitrary reweighting instead costs its divergence from the
uniform terminal law, including any side information.

The score measures the effective choices under erasure. Even at
full entropy the availability $X(P_j)$ in (3) may include many
vertices carrying little or no weight. Equating the two quantities
requires a separate argument. The application to two pieces
calculates an explicit cost from such a discrepancy.

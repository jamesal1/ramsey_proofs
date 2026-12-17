# A lower bound for independent witnesses in a union

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

The later interpolation argument counts pairs requiring a mixed witness. The variable endpoint proof further raises the comparison threshold to $0.0196$ at the half-set test, still below the $0.07$ cost here.

Research draft. This is a lower bound on the probability in the large-union test. It does not assume the parabolic profile. All logarithms are natural.

## Pair result

Let $G$ be triangle-free with $a=\alpha(G)\to\infty$, $L=\log a$ and $n\ge(c-o(1))a^2/L$, for fixed $0<c\le1$. Fix $0<t<s<c$ with $s\le2t$. Choose two independent uniform independent $k$-sets $S,T$, $k=\lfloor ta\rfloor$. For $\ell/a\to s$ with $k<\ell\le2k$ we obtain
$$
\boxed{\Pr(\alpha(G[S\cup T])\ge\ell)
\ \ge\ \exp\left[-\left(\frac{ts}{c}-t^2+o(1)\right)aL\right].} \tag{1}
$$

At $t=1/2$, $s=16/25$ and $c=1$ the rate is $7/100$. Throughout the range $c\ge10625/10729$ the rate is at most $(8/25)(10729/10625)-1/4$, about $0.07313$. The upper count instead needs a rate **strictly below** $26/10625\simeq0.002447$ to give any strict Ramsey improvement using this pair test. The two estimates leave a substantial gap.

## Many prefixes preserve both size and density

Write $p=L/a$. For an independent set $D$ put $H_D=G-N[D]$. The following argument only needs the initial order bound, triangle-freeness and $\Delta(G)\le a$. The last is automatic since each neighborhood is independent.

Fix $0\le r<c$ and an integer $m$ with $m/a\to r$. Given constants $1/c<\lambda<\lambda'$ with $\lambda' r<1$, there are at least
$$
\exp\left[(r-\lambda'r^2/2-o(1))aL\right] \tag{2}
$$
independent $m$-sets $D$ satisfying
$$
|H_D|\ge a^{2-\lambda'r-o(1)},\qquad
2e(H_D)/|H_D|^2\le \lambda p. \tag{3}
$$

**Proof.** Grow an ordered independent set, each time choosing a uniform surviving vertex and deleting its closed neighborhood. At a given step let $X$ be the surviving order, $Y$ twice the edge count, $d=Y/X$, and $z=Y/X^2$. Stop at the first violation of $X\ge a^{1+\xi}$ or $z\le\lambda p$, or after $m$ steps. Choose $0<\xi<1-\lambda' r$. Freeze the variables after stopping. Before a step let $B=1+d_v$ be the number of deleted vertices, $M$ the number of deleted edges and $V$ the variance of the degrees. Conditional on the current graph,
$$
\mathbb E B=d+1,\quad \mathbb E B^2=(d+1)^2+V,\quad
\mathbb E M=d^2+V.
$$
The last identity sums degrees in the open neighborhood, which is independent. Before stopping $B/X\le(a+1)/a^{1+\xi}=o(1)$, even for the step which triggers stopping.

For an absolute $C$ and large $a$, using $(1-x)^{-2}\le1+2x+Cx^2$ for $0\le x\le1/2$ and dropping negative cross terms,
$$
\begin{aligned}
\mathbb E z_{\rm next}
&=\mathbb E[(Y-2M)/(X-B)^2]\\
&\le z+2z(d+1)/X-2(d^2+V)/X^2
    +Cz((d+1)^2+V)/X^2\\
&\le z(1+O(1/X+z^2)).
\end{aligned}
$$
Indeed $z=d/X$ cancels the squared mean, and $Cz<2$ absorbs the variance. The bound holds with the uniform error $O(a^{-1-\xi}+p^2)$ also for frozen steps. Iterating for $O(a)$ steps costs a factor $1+o(1)$. Since initially $z\le a/n\le (1/c+o(1))p$, the probability of stopping with $z>\lambda p$ is at most $1/(c\lambda)+o(1)<1$ by Markov applied to the frozen final density.

For the size, let $Z=-\log(1-B/X)$ before stopping and zero thereafter. Each conditional mean is at most $(1+o(1))(\lambda p+a^{-1-\xi})$, and $0\le Z=O(a^{-\xi})$. The sum of the second moments through $m$ steps is $O(a^{-\xi}L)=o(1)$. The centered partial sums form a martingale whose expected squared maximum is $o(1)$ by the $L^2$ maximal inequality. Therefore with probability $1-o(1)$ simultaneously for $0\le i\le m$,
$$
\log X_i\ge\log n-\lambda' pi-o(1).
$$
In particular the size threshold is not crossed, even at the stopping step. Intersecting the two controls leaves a probability bounded below by a positive constant for the whole path through step $m$.

Each successful ordered path has probability $\prod_{i<m} X_i^{-1}$, at most $\exp(-m\log n+\lambda'p\binom m2+o(a))$. Divide the resulting lower bound on the number of ordered paths by $m!$ to get (2). This gives size and density control on the **same** prefixes. No uniformity of the greedy output over independent sets is required.

## Counting a shared witness and two branches

Set $m=\ell-k$, $r=s-t$, so $0<r\le t$. For each $D$ of (2) choose independently
* an independent $k$-set $S$ in $H_D$,
* an independent $(k-m)$-set $B$ in $H_D$.

Take $T=D\cup B$. The two branches may intersect. The set $S\cup D$ is independent of size $\ell$ and lies in $S\cup T$. For fixed ordered $(S,T)$ every preimage is specified by $D\subseteq T$ of size $m$, so there are at most $\binom km$ preimages. In particular the following finite inequality holds for any graph, without a density hypothesis:
$$
\Pr(\alpha(G[S\cup T])\ge\ell)
\ge\frac{\sum_{D\text{ independent},\,|D|=m}
i_k(H_D)i_{k-m}(H_D)}
{\binom km i_k(G)^2}. \tag{4}
$$

**Exact version for one direction.** Let $Z=|T\setminus N[S]|$. For $0\le j\le k$ let $A_j$ denote the numerator of (4) with $m$ replaced by $j$. Counting marked subsets gives $A_j=i_k(G)^2\,\mathbb E\binom Zj$. For $1\le m\le k$,
$$
\Pr(Z\ge m)=\frac{1}{i_k(G)^2}
\sum_{j=m}^k(-1)^{j-m}\binom{j-1}{m-1}A_j.
$$
Indeed binomial inversion applied to $\mathbf1_{z\ge m}$ has coefficients $\sum_{r=m}^j(-1)^{j-r}\binom jr=(-1)^{j-m}\binom{j-1}{m-1}$. This event is exactly the existence of a witness containing all of $S$. Its probability lies between the right side of (4) and $\binom km$ times that bound. Including the opposite direction costs at most another factor two. Neither correction can affect the leading $aL$ exponent. The unrestricted event can also use witnesses containing neither whole sample.

To lower-bound both factors choose $\lambda,\lambda'$ sufficiently close to $1/c$ so that $\lambda's<1$. For either size $l/a\to x\in\{t,t-r\}$ the [finite coefficient lower bound (4)](independent-counts.md#a-lower-bound-for-each-coefficient) applied to (3) gives
$$
\frac{\log i_l(H_D)}{aL}
\ge x(1-\lambda' r)-\lambda x^2/2-o(1).
$$
Indeed $|H_D|(1-\lambda p)^{l-1}\ge a^{2-\lambda'r-\lambda x-o(1)}\gg a$, so the correction in that bound is negligible. Size zero has count one. For $l=o(a)$ existence follows from the same bound when $l>0$.

Summing the three count exponents and then taking $\lambda,\lambda'\downarrow 1/c$ gives a numerator exponent at least
$$
r-\frac{r^2}{2c}+(2t-r)(1-r/c)-\frac{t^2+(t-r)^2}{2c}
=2t-\frac{ts}{c}.
$$
The binomial factor costs $O(a)$ in the logarithm. The [unconditional upper bound](independent-counts.md#main-consequence) gives $2\log i_k(G)\le(2t-t^2+o(1))aL$. This proves (1).

**Independent check of the branch lower bound.** The same growth argument proving (2) can also count each branch, avoiding reliance on the finite coefficient lower bound. On $H_D$ the initial order has log at least $(2-\lambda' r-o(1))L$, the density is at most $\lambda p$, and the degree ceiling remains $a$. Choose $\lambda<\mu<\mu'$ close enough to $\lambda$ that $\lambda'r+\mu't<1$. Stop at density $\mu p$ and size $a^{1+\xi}$ for $0<\xi<1-\lambda'r-\mu't$. The density stopping probability is at most $\lambda/\mu+o(1)$, and the order estimate loses at most $\mu' pi+o(1)$ in log order through step $i$. Thus counting ordered paths and dividing by $l!$ gives exponent $x(1-\lambda'r)-\mu'x^2/2-o(1)$. Let $\mu'\downarrow\lambda$. Both branches are counted separately given $D$, so their chosen vertices need not be compatible across branches.

## Changing the target or the number of samples

For the same two samples, the deficit needed from the upper count is
$$
J_2(s)=\frac s2\left(s-1+\frac{(1-t)^2}{1-s/2}\right).
$$
Even at $c=1$, the lower-bound rate from (1) cannot be strictly below $J_2(s)$. The following calculation includes any fixed number of samples.

Let $q\ge2$ be fixed and $t<s<c$, $s\le qt$. Allocate $s$ among $q$ parts $x_i$ by filling as many parts to $t$ as possible, then one remainder $r<t$, with the other parts zero. Write $h$ for the number of full parts. Use (2) to choose the remainder $D$, then choose an independent $ht a+O(1)$ set in $H_D$ and split it into $h$ full samples. Complete the remainder to a sample in $H_D$ as before if $r>0$. Use arbitrary independent samples for all unused positions. At an integer boundary with $s=ht$ one may take $\ell=hk$ and use the coefficient bound directly, or choose $h-1$ full parts and a last part of limiting size $t$ for rounding from below. From above, take $h$ full parts and a last part of limiting size zero when $h<q$. The witness is recoverable up to $\exp(O(a))$ choices, since the only ambiguous portion is the subset of the partially filled sample. This gives a probability lower bound with rate
$$
\eta_q(c)=\frac1c\sum_{i<j} x_i x_j+
\frac{b t^2}2(1/c-1),
$$
where $b$ counts the samples used, including any partially filled sample. For example, with one partial sample the numerator exponent for the used samples is
$b t-[(ht+r)^2+t^2-r^2]/(2c)$, as follows by adding the prefix and two branch exponents.

On the other hand the tuple upper-count deficit satisfies
$$
\begin{aligned}
J_q(s)&=\frac s2\left(s-1+\frac{(1-t)^2}{1-s/q}\right)\\
&\le \frac{s(s-1)}2+\frac{(1-t)^2}2\sum_i\frac{x_i}{1-x_i}\\
&=\sum_{i<j} x_i x_j-\sum_i\frac{x_i(t-x_i)(2-t-x_i)}{2(1-x_i)}
\le \eta_q(1)\le\eta_q(c).
\end{aligned}
$$
The first inequality is convexity. The identity uses $\sum_i x_i=s$. Equality between $J_q(s)$ and $\eta_q(1)$ requires all parts equal and full, that is $s=qt$. Then the event just counts disjoint samples with independent union and the two exponents agree at $c=1$. This rules out obtaining a strict gain by retuning parameters in these estimates. It does not rule out stronger bounds on the event itself.

## Hand check on the order-13 control

The control counts give $a=4$, $i_2=52$, $i_4=39$. The graph is 4-regular since it has 26 edges and maximum degree at most four. Here $k=2,\ell=3$. Deleting a closed neighborhood removes 16 edges, leaving eight vertices with ten edges and 18 independent pairs. Thus $A_1=13\cdot18\cdot8=1872$, and $A_2=6i_4=234$. The direct bound is $1872/(2\cdot52^2)=9/26$. The exact one-direction probability is $(1872-234)/52^2=63/104$.

At this size every successful triple contains one whole sample. To count the intersection of the two directions, first consider shared-vertex pairs. Both directions succeed exactly when the union is an independent triple, giving $6i_3=468$ ordered pairs since $3i_3=13\cdot18$. For disjoint pairs both directions succeed with zero or one cross edge. Zero gives $6i_4=234$. For an edge $uv$ the five vertices adjacent to neither endpoint have $1+c_{uv}$ internal edges, where $c_{uv}$ counts four-cycles through that edge. Indeed the eight vertices in the union of the closed neighborhoods have $7+c_{uv}$ internal edges and degree sum 32. The former five vertices therefore have $9-c_{uv}$ independent pairs. Using the earlier four-cycle diagnostic count of 13 cycles, the one-edge case gives $4(26\cdot9-4\cdot13)=728$ ordered pairs. Inclusion-exclusion gives $(2\cdot1638-468-234-728)/2704=71/104$ for the full event. This agrees to sampling precision with the earlier 3396 hits in 5000 draws. Larger $k$ can have witnesses mixing proper subsets of both samples.

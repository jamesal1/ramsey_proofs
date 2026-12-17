# A finite proof with an explicit logarithmic error

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

The Lean proof verifies the upper coefficient $1/2$ for $R(4,t)$ by stopping at a fixed fraction of the logarithmic scale. The explicit $100\log L$ loss in (1) remains outside the formalization.

This is a second derivation of the [discard deletion bound](discard-deletion.md). It uses the same two vertex rules and triangle counts. It replaces the differential equations and the fixed fractional stopping time by finite probability updates and a moving stopping condition. All logarithms are natural. This draft has not been independently reviewed.

Suppose a finite simple graph of order $n>0$ has average degree at most $U$, $L=\log U\ge10$, and each edge has at most $A$ common neighbors, $1\le A\le U$. Set $a=\log(U/A)$, $B=\min(L,2a)$. Then

$$
 \boxed{\displaystyle
 \alpha(G)\ge\frac nU\big(B-100\log L\big).} \tag{1}
$$

If $B\le100\log L$ there is nothing to prove. Hence $a>50\log L$. The constant 100 is chosen for convenience.

## One step

Write $N,M,T$ for the expected order, twice the expected edge count, and expected triangle count of the current remainder. Put $q=M/N$, $f=n/N$, $P=6T/N$, and let angle brackets denote the expected sum over current vertices divided by $N$. For each vertex write $d_i$ for its current degree, $R_i$ for twice its current triangle count. At step $j$ define

$$
 x=j\Delta,\quad w=\log f-x,\quad y=fq/U,\quad
 z=6f^3T/(nU^2),\quad v=\langle(d_i-q)_+^2\rangle/q^2 .
$$

Only use $v$ when $q>0$. Initially $y\le1$, $w=0$, $z\le A/U=e^{-a}$. Stop as soon as any one of

$$
 y\le L^{-2},\qquad z\ge L^{-10},\qquad x+4w\ge B-20\log L \tag{2}
$$

holds. With $K=2L^2$, let $D=n(1+n+Kn^2)$ and $\Delta=1/(100D^2L^6)$.

At a nonterminal step, in each outcome select $i$ and remove its closed neighborhood with probability $\Delta/q$ per vertex, or discard just $i$ with probability $\Delta h_i/q$ per vertex, where
$$
 h_i=(q-d_i)_++KR_i/q .
$$
All choices are mutually exclusive. The remaining probability does nothing. These choices use the same deterministic $q$ across outcomes. Inductively $w\ge0$, so at a nonterminal step $x+w<B-20\log L$ and $q=Uy/f>L^{18}$. Hence the total probability of any change is at most $D\Delta$ since $1\le q\le n$ and $R_i\le n^2$. Thus each positive expected count $N,M,T$ loses a fraction at most $D\Delta$. The order loses exactly
$$
 p_N=\Delta(1+1/q+\langle h\rangle/q).
$$
It follows that $0\le w_{\rm next}-w=-\log(1-p_N)-\Delta\le 2D\Delta$, closing the induction. Stopping is finite and at any reached step $x+4w\le B-20\log L+1\le L$.

Let $\delta$ denote next value minus present value. For any fractional loss $p\le D\Delta$, $0\le-\log(1-p)-p\le 2D^2\Delta^2$. The following are one-step inequalities with $E=10L^{-4}$.

$$
\begin{aligned}
 \delta\log y&\le\Delta(E-2v),\\
 \delta w&\le\Delta(E+\sqrt v),\\
 \delta\log z&\le 3\delta w+\Delta\min(3A/q,1+2/L).
\end{aligned} \tag{3}
$$

To see the first, the fractional edge loss is $p_M=\Delta(2\langle d^2\rangle-P+2\langle dh\rangle)/q^2$ by the union of the endpoint neighborhoods. Since $y$ is proportional to $M/N^2$, its log increment is at most $2p_N-p_M+4D^2\Delta^2$. The linear part divided by $\Delta$ equals
$$
 2/q+P/q^2-2v-2K\langle(d_i-q)R_i\rangle/q^3
 \le 2/q+(1+2K)P/q^2-2v .
$$
For the second use $\langle h\rangle/q\le\sqrt v+KP/q^2$. In both estimates $P/q^2=z/y^2\le L^{-6}$ before stopping, giving the stated $E$.

For the third, work in one outcome and measure disappearance probabilities in units $\Delta/q$. For a triangle the union of its three closed neighborhoods has size at least the sum of its degrees minus the sum of its three edge codegrees, by inclusion-exclusion. The first discard term raises each degree in this bound to at least $q$. Thus the probability of losing the triangle is at least $\Delta(3-3A/q)$.

There is a second estimate on the sum over triangles. When at most one of the three codegrees exceeds $q/L$, its largest codegree can be paid from the degree of one endpoint. The two other terms leave at least $2q-2q/L$. Each remaining triangle has two edges of codegree above $q/L$ incident to some vertex $i$. At $i$ there are at most $LR_i/q$ such edges, since their codegrees sum to at most $R_i$. A pair of edges determines at most one triangle. The total shortfall is bounded by

$$
 2q\sum_i\frac{L^2R_i^2}{2q^2}=\sum_i\frac{K R_i}{q}\frac{R_i}{2}.
$$

The right side is exactly the second discard term summed over all triangles since vertex $i$ belongs to $R_i/2$ of them. This [two-overlap count](discard-deletion.md#two-bounds-on-triangle-loss) works because the possible moves are mutually exclusive. Averaging gives fractional loss $p_T\ge\Delta(2-2/L)$. Use both estimates with $\log(1-p_T)\le-p_T$ and $z\propto f^3T$. Omit this line if $T=0$ initially.

## Triangle density remains small

At any reached step with $y>L^{-2}$, summing (3) over preceding steps gives
$$
 \sum_{i<j}\Delta v_i\le\log L+1,\qquad
 w\le EL+\sqrt{x(\log L+1)} . \tag{4}
$$
Suppose $z\ge L^{-10}$ at such a step. At earlier times $u=i\Delta$ we have $A/q_i\le L^2\exp(u+w-a)$ since $w$ is nondecreasing. Write $H=a-w-2\log L$. The increasing function $\min(3e^{u-H},1+2/L)$ bounds the last rate in (3). Its left sum is at most its integral from 0 to $x$, bounded by $3+(1+2/L)(x-H)_+$. Thus
$$
 \log z\le -a+3w+3+(1+2/L)(x-H)_+.
$$

If $x\le H$, then $x\le a$ and (4) gives $w\le a/5$ since $a>50\log L$ and $L\ge10$. This gives $\log z<-10\log L$. If $x>H$, use $x-H\le x+w\le L$ and $B\le2a$ to get
$$
 \log z\le -2a+x+4w+2\log L+5
 \le -18\log L+6<-10\log L .
$$
Both contradict the proposed stop.

## Paying for discarded vertices

At a small-$y$ stop, in each outcome take the vertices preceding every neighbor in a random order on the remainder. They are independent, including when the remainder is empty. Averaging their count gives $\alpha(G)\ge N\langle1/(1+d_i)\rangle\ge N/(1+q)=n/(f+Uy)$ by convexity. Since $f\le e\,U/L^{20}$, this exceeds $nL/U$. This also covers stopping initially.

Otherwise let $x=j\Delta$ be the terminal clock. The expected number selected, in units $n/U$, is $\sum_{i<j}\Delta/y_i$. Applying the first line of (3) up to each $i$ and $1/y_i\ge1-\log y_i$ gives
$$
 \sum_{i<j}\Delta/y_i\ge x-EL^2+
 2\sum_{i<j}\Delta\,r_i v_i,\qquad r_i=(j-1-i)\Delta.
$$
Here $r_i$ counts only later steps, so the final step has weight zero. On the other hand,
$$
 4\sqrt{v_i}\le 2(1+r_i)v_i+\frac{2}{1+r_i}.
$$
The sum of $\Delta/(1+r_i)$ is at most $\Delta+\log(1+x)$. By (3) and (4),
$$
 4w\le4EL+2\sum_{i<j}\Delta r_i v_i+
 2(\log L+1)+2(\Delta+\log(1+L)).
$$
Subtract to obtain $\sum\Delta/y_i\ge x+4w-10\log L\ge B-30\log L$. Selections on every path are independent. This proves (1), including the initial trivial range.

## Application to four

In a $K_4$-free graph with $\alpha<t$, each link is triangle-free and every common neighborhood of an edge is independent. Thus each link has maximum degree below $t$ and edge codegrees zero. Apply (1) first to each nonempty link with $U=t,A=1$. This permits the parent degree ceiling $U=t^2/(\log t-100\log\log t)$ for sufficiently large $t$. Taking $A=t$ in the parent gives $B=2\log t-O(\log\log t)$ and

$$
 R(4,t)-1\le\frac{(t-1)U}{B-100\log\log U}.
$$

Consequently
$$
 R(4,t)\le\left(\frac12+O\left(\frac{\log\log t}{\log t}\right)\right)
 \frac{t^3}{\log^2t}.
$$
The discretization is a proof device. The number of steps and the distribution on induced subsets make it impractical as an algorithm.

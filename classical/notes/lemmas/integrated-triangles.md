# Integrated triangle compensation in the surviving fraction

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. This gives an exact identity, a conditional Ramsey bound, and a test family. The required integral estimate for general Ramsey graphs remains open.

## Use expected order as the clock

In rate-one deletion put $N=\mathbb E|H_s|$, $f=n/N$, $q=2\mathbb E e(H_s)/N$, $P=6\mathbb E T(H_s)/N$, and $V=\mathbb E\sum_{v\in H_s}(d_v-q)^2/N$. Write $d=q(0)\le U$. Use
\[
 x=\log f,\quad y(x)=f'(s)/U,\quad Z(x)=f^2P/U^2,\quad D(x)=f^2V/U^2,
 \qquad I(x)=\int_0^x(Z-2D)\,du .
\]
The prime on $f$ always means physical time. Since $f'=f(1+q)$, the clock $x$ is strictly increasing and tends to infinity. The identity $f''=3f'-2f+f(P-2V)$ gives
\[
 \frac{d y^2}{dx}=6e^x y/U-4e^{2x}/U^2+2(Z-2D).
\]
Thus for $1\le F<\infty$, $X=\log F$,
\[
 y(x)^2=\frac{(1+d)^2}{U^2}+2I(x)
 +\frac6U\int_0^x e^u y(u)\,du-\frac{2(e^{2x}-1)}{U^2}.
\]
Let $A_X=\max_{0\le x\le X} I(x)\ge0$. Taking the maximum and solving the quadratic shows
\[
 \max_{[0,X]} y\le K=\frac{3F}U+
 \sqrt{\frac{9F^2}{U^2}+\frac{(1+d)^2}{U^2}+2A_X}.
\]
When $F=o(U)$ and $A_X=O(1)$ the identity is $y^2=(1+d)^2/U^2+2I(x)+o(1)$ uniformly. In particular, for $d\sim U$, $A_X=o(1)$ is equivalent to $\max y=1+o(1)$. A terminal estimate on $I(X)$ alone misses possible earlier losses.

## Converting a bound into independence

Suppose each nonempty induced graph has independence at least its order times $b$ of its average degree, for $b$ nonnegative, decreasing and convex on $[0,\infty)$. Stop at the deterministic time when $f=F$. The expected number selected is exactly $(n/U)\int_0^X dx/y(x)$. Jensen with weights proportional to surviving order gives a terminal contribution at least $(n/F)b(q(X))$, where $q(X)$ denotes the value at that clock reading. Since $q(X)\le KU/F$, this proves
\[
 \boxed{\alpha(G)\ge\frac nU\left[\frac{\log F}{K}+\frac UF b(KU/F)\right].}
\]
This applies with $b=0$. It needs no codegree cap.

For $K_4$-free graphs with $\alpha<t$, take $U=(1+o(1))t^2/\log t$ an upper bound for maximum degree, and the [transfer input](independence-transfer-check.md) $b(z)\sim c_4\log z/z$, $0<c_4<1$. Take $F=t^{1+\eta}$ with fixed $0<\eta<1$. If $A_X\le a+o(1)$ uniformly on the candidate graphs, replace $K$ by a uniform upper bound tending to $\sqrt{1+2a}$. Then
\[
 n\le\left(\frac{\sqrt{1+2a}}{1+c_4+(1-c_4)\eta}+o(1)\right)
 \frac{t^3}{\log^2t}.
\]
This beats the transfer draft whenever
\[
 a<a_*(\eta)=\frac12\left[\left(1+\frac{(1-c_4)\eta}{1+c_4}\right)^2-1\right].
\]
For example, achieving $a=o(1)$ for each fixed $\eta<1$ would give coefficient $1/2$ by a subsequent limit. Conversely any sequence approaching the draft coefficient must have $\liminf A_X\ge a_*(\eta)$ for every such $\eta$, by passing to a subsequence if necessary.

## A triangle survival criterion

If triangles exist initially, let $S(x)=\mathbb E T(H_s)/T(G)$ and let $h(x)$ be the mean size of the union of the three closed neighborhoods of a surviving triangle, divided by $1+q$. Sample with weights proportional to the number of triangles in each outcome. The disappearance rate gives
\[
 S(x)=e^{-\int_0^x h(u)\,du},\qquad Z(x)=Z(0)e^{3x}S(x),\qquad Z'=(3-h)Z.
\]
At finite times the expectation is positive by the no-ring event. If there are no triangles $Z=0$ throughout. In particular, $S(x)\le C e^{-\beta x}$ for all prefixes gives
\[
 A_X\le C Z(0)\int_0^X e^{(3-\beta)u}\,du .
\]
Here $Z(0)\le t/U=O(\log t/t)$ since common neighbors of an edge are independent. Therefore $\beta>3-1/(1+\eta)$ suffices for $A_X=o(1)$, even for $C=t^{o(1)}$. For instance $\beta=5/2$ works for every fixed $\eta<1$. This is a sufficient survival estimate, not an assertion that it holds. The exponent uses **three** powers of $f$ because $P$ already divides by surviving order.

Variance can pay for violations. For any constant $\beta$, $\lambda=3-\beta$, integration gives
\[
 \lambda I(x)=Z(x)-Z(0)+\int_0^x[(h-\beta)Z-2\lambda D]\,du.
\]
A more useful upper estimate for slow triangles takes $\beta=3+\delta$, $\delta>0$:
\[
 A_X\le \frac{Z(0)}{\delta}
 +\frac1\delta\int_0^X[(3+\delta-h)Z-2\delta D]_+\,du .
\]
This follows directly from $Z'=(3-h)Z$ by subtracting $Z'$ from $(3+\delta-h)Z$. It is an alternative sufficient test and can lose information by discarding negative contributions.

## Necessary late-stage obstruction

On a sequence approaching the draft coefficient, fix $0<a<a_*(\eta)$ and stop the clock at the first $I=a$ before $X$. Up to there $y=O(1)$ by the prefix estimate. Somewhere before or at the crossing $Z-2D\ge a/X$. Take this clock reading $x$ and put $f=e^x$. The cap $P\le tq$ and $q\le Uy/f$ imply $Z=O(tf/U)$. Consequently at this same stage
\[
 \Omega(t/\log^2 t)\le f\le t^{1+\eta},\qquad
 P-2V\ge \frac{a U^2}{X f^2},\qquad
 S(x)\ge\frac{a}{X Z(0) f^3}=\Omega\left(\frac{t}{f^3\log^2t}\right).
\]
The last estimate is a lower bound, using only an upper bound on $Z(0)$. Taking logarithms gives
\[
 \frac1x\int_0^x h(u)\,du\le 3-\frac{\log t-O(\log\log t)}x
 \le 3-\frac1{1+\eta}+o(1).
\]
Thus the obstruction must combine a low cumulative triangle hazard with a positive variance-corrected contribution at the same stage. Small hazard by itself need not be harmful.

## Stress test with identical initial degrees

For even $d$ take disjoint complete bipartite graphs $K_{d,d}$ and complete tripartite graphs $K_{d/2,d/2,d/2}$ with vertex fraction $\rho>0$ in tripartite components. Use $U=d$. The graph is regular and $K_4$-free, with $\Phi(0)=\rho/2$. All triangles start with normalized hazard $3d/(2(d+1))$, even for arbitrarily small $\rho$. A pointwise hazard bound above two fails.

Each component is untouched until its first ring, after which all surviving vertices there are isolated. Thus all surviving degrees are zero or $d$, and $V=q(d-q)$. On untouched tripartite components $R_v=d^2/2$ and elsewhere $R_v=0$. Put $r=q/d$. Then $P\le d q/2$, so $P-2V\le0$ as soon as $r\le3/4$. This persists since
\[
 q'=q-q^2+P-2V\le q(1-3d/2+q)\le-q(d/2-1).
\]
For $d\ge4$ the crossing occurs by time $4\log(4/3)/d$. Until then $x\le(1+d)s=O(1)$ and $P\le \rho d^2 f/2$, whence $Z=O(\rho)$. This already gives $A_\infty=O(\rho)$. In fact while $r\ge3/4$ we have $P/d^2\le C\rho$ and $2V/d^2\ge(3/2)(1-r)$. The derivative bound gives $1-r\ge 1-e^{-ds/4}$. Hence positive contributions occur only for $s=O(\rho/d)$ when $\rho\to0$, yielding $A_\infty=O(\rho^2)$ uniformly in $d\ge4$.

The example has large independent sets. It separates slow instantaneous triangle decay from sustained net loss. It does not show that the integral bound holds at Ramsey density.

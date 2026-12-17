# Common neighborhoods of random roots

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 14 December 2026. The calculations below use the average-degree version of [clique thinning](clique-thinning.md) and the triangle loss inequality in [discard deletion](discard-deletion.md). The new argument has not been checked in Lean. It gives a conditional improvement and necessary conditions at equality. For the unconditional bound see the factorial theorem.

## At five

Suppose $G$ is $K_5$-free, $\alpha(G)<t$, $L=\log t$ and $n=(C+o(1))t^4/L^3$ with $C>0$. Take independent uniform vertices $x,y$ with replacement, with no conditioning on adjacency. Put
$$
 H=G[N(x)\cap N(y)],\quad h=|H|,\quad a=\alpha(H)/t,\quad
 b=h/\mathbb E h,\quad
 R=\mathbb E[b^2/a],\quad
 \Phi=\frac{\mathbb E\operatorname{MaxCut}(H)}{\mathbb E e(H)}.
$$
Use $0/0=0$. Each cut can be chosen after seeing both roots. We get
$$
 \boxed{27 C^2 R\ \le\ 2(1-\Phi)+o(1).} \tag{1}
$$
In particular $27C^2\le 2(1-\Phi)\mathbb E a+o(1)$ by Cauchy. The factor $R$ keeps more information. It is at least $1+\operatorname{Var}(b)$ since $a\le1$. It also satisfies
$$
 R=\frac{1}{\mathbb E a}
 +\mathbb E\left[\frac{(b-a/\mathbb E a)^2}{a}\right].
$$

At $C=1/6$ this requires all of
$$
 \mathbb E a\ge3/4-o(1),\qquad
 \Phi\le5/8+o(1),\qquad
 \operatorname{Var}(b)\le1/3+o(1),\qquad
 2\Phi+\tfrac34 R\le2+o(1).
$$
The mean independence conclusion also holds for a uniform nonedge since the probability of coincidence or adjacency tends to zero and $0\le a\le1$. The moments are defined with replacement throughout.

For example, even $\mathbb E a\le0.80+o(1)$ and $\Phi\ge0.55-o(1)$ together give $C\le\sqrt{2/75}\simeq0.16330$. Neither condition alone suffices in (1). A proof forcing these two hypotheses only at equality would give a qualitative strict gap by contradiction. The numerical bound requires the hypotheses throughout the range to be excluded.

## A density estimate averaged over a family

Let $F$ be a random graph of order $h\le t^{O(1)}$ with $\alpha(F)\le t$. Set $M=2e(F)$, $T=\#K_3(F)$ and $W=h^2/\alpha(F)$ with the empty convention above. If $\mathbb E T=O(t^3)$ and $\mathbb E M=O(t^3/L)$, then
$$
 L\mathbb E W\le\mathbb E M+o(t^3/L). \tag{2}
$$
The point is that a triangle bound averaged over the roots suffices. Individual common neighborhoods can be exceptional.

First observe that for a deterministic nonempty graph with $M/h\le D$, $D\to\infty$, and $6T/(hD^2)\le D^{-\mu}$ for fixed $0<\mu<1$, we have
$$
 \alpha(F)\ge(\mu-o(1))h\log D/D .
$$
Indeed use [the differential inequalities (6)](discard-deletion.md#continuing-through-the-second-interval) with $U=D$ and only the second triangle hazard. Start at $z\le D^{-\mu}$ and stop at clock $b_0\log D$ for any $0<b_0<\mu$, or at the first of $y\le(\log D)^{-2}$, $w\ge\epsilon\log D/2$, $z\ge(\log D)^{-10}$. Choose $\epsilon$ with $b_0+\epsilon<1$ and $(1+2\epsilon)b_0<\mu$. Before stopping $q\ge D^{1-b_0-\epsilon/2}/(\log D)^2$ and $z/y^2\le(\log D)^{-6}$. The first two inequalities give $y\le1+o(1)$ and, unless initially stopped, $\int v\,dx\le\log\log D+o(1)$ and $w=o(\log D)$ by Cauchy. The third gives $z\le D^{-\mu+(1+2\epsilon)b_0+o(1)}$. Thus either selections earn $(b_0-o(1))h\log D/D$ by integrating $h/(Dy)$ or the random-order bound on the remainder gives at least $h/(\exp(x+w)+Dy)\gg h\log D/D$. This last bound includes the initial small-$y$ stop. Let $b_0$ increase to $\mu$. No maximum codegree bound is needed.

Now fix $0<\eta<1/20$. Outcomes with $W<t^{3-\eta}$ or $T>t^\eta W$ contribute $O(t^{3-\eta})$ in total to $\mathbb E W$, by the triangle hypothesis. On every other outcome $h/\alpha(F)\ge t^{1-\eta/2}$. If $M<(1-4\eta)LW$, take
$$
 D=(1-4\eta)Lh/\alpha(F).
$$
Then $6T/(hD^2)\le6t^\eta/((1-4\eta)LD)\le D^{-1+2\eta}$. The preceding estimate yields
$$
 \alpha(F)\ge \frac{(1-2\eta-o(1))(1-\eta/2)}{1-4\eta}\alpha(F),
$$
a contradiction for large $t$. Average the resulting lower bound on $M$ and let $\eta$ decrease to zero to obtain (2).

## Counting the roots at every fixed clique size

Write $k=m+2\ge5$, $r=m-1$, $A=1/(m-2)!$. Suppose $G$ is $K_k$-free with $\alpha(G)<t$ and $n=(C+o(1))t^{m+1}/L^m$, $C>0$. Write $d$ for its average degree and $p=dt/(nL)$. The neighborhood bound gives $d=O(t^m/L^{m-1})$ and the random-order bound gives $d\ge n/t-1$, so $\log d\sim mL$. Applying [clique thinning (1)](clique-thinning.md#statement) with $U=d$ gives $p\ge m-o(1)$.

Take $r$ independent uniform roots with replacement. Define $H$ on their common neighbors and use $h,a,b,R,\Phi$ as above. A vertex of degree $d_v$ survives with probability $(d_v/n)^r$. An edge or triangle $J$ survives with probability $(|N(J)|/n)^r$, where $N(J)$ is its common neighborhood. By the factorial theorem for smaller cliques, the common neighborhood of an edge has order at most $(A+o(1))t^{m-1}/L^{m-2}$, and that of a triangle has order $O(t^{m-2}/L^{m-3})$ (at five it is independent). Hence
$$
 \begin{aligned}
 \mathbb E h &\ge n(d/n)^r=(C p^r+o(1))t^2/L,\\
 2\mathbb E e(H) &\le nd\big((A/C+o(1))L^2/t^2\big)^r
   = (C^2 p(A/C)^r+o(1))t^3/L,\\
 \mathbb E\#K_3(H)&\le O(nd\,t^{m-1}/L^{m-2})\,O(L^3/t^3)^r=O(t^3).
 \end{aligned}
$$
Here the parent triangle count comes from summing the edge bound over all edges. By (2) the expected edge count of $H$ is also $\Omega(t^3/L)$.

For each $H$, choose a maximum cut with side sizes $h_1,h_2$. Apply (2) to each induced side. The triangle and edge budgets pass to both. Each side has independence number at most $\alpha(H)$, and $h_1^2+h_2^2\ge h^2/2$. Thus
$$
 \frac{L}{2t}(\mathbb E h)^2 R
 \le (1-\Phi)\,2\mathbb E e(H)+o(t^3/L).
$$
The same proof allows a fixed number $q$ of parts, replacing $2(1-\Phi)$ below by $q$ times the residual edge fraction. Substituting the counts first gives $R=O(1)$, then
$$
 \boxed{\quad C^r p^{2r-1}R\le 2(1-\Phi) A^r+o(1).\quad} \tag{3}
$$
At $m=3$, $r=2$, $A=1$, $p\ge3-o(1)$ this is (1). At the factorial ceiling $C=1/m!$, (3) requires
$$
 R\le 2(1-\Phi)m(1-1/m)^{m-1}+o(1).
$$
The edge ceiling $A$ can be replaced by any positive upper coefficient for row $k-2$. This gives a comparison that skips one row. At five the threshold for $R$ with only a random cut is $4/3$. At six it is $27/16$, so the five-clique test needs less excess.

## Fixing one root at five

Suppose $C=1/6$. Put $U=t^3/(2L^2)$ and $V=t^2/L$. We have $d\sim U$ and $\Delta\le(1+o(1))U$. Thus for all but $o(n)$ choices of $x$,
$$
 d_x\sim U,\qquad \sum_{v\in N(x)}d_v\sim U^2 .
$$
Indeed the average of the second quantity is $\sum_v d_v^2/n\ge d^2$, and its maximum is at most $\Delta^2$. Choose a vanishing tolerance sufficiently slowly in both estimates. For every remaining $x$ take $y$ uniform on the whole graph. Then
$$
 \mathbb E_y h\sim\frac{3t^2}{2L},\qquad
 2\mathbb E_y e(H)\le(1+o(1))d_x V^2/n\sim3t^3/L,\qquad
 \mathbb E_y\#K_3(H)=O(d_x V t^2/n)=O(t^3).
$$
The first follows by summing $d_v/n$ over $N(x)$. For the second, $G[N(x)]$ has maximum degree at most $(1+o(1))V$ and each of its edges survives with probability at most $(1+o(1))V/n$. For the third each such edge lies in at most $t$ triangles inside $N(x)$ and each triangle survives with probability at most $t/n$. Thus (2) and the cut argument give $\tfrac34 R_x\le2(1-\Phi_x)+o(1)$ with **all averages and normalizations conditional on $x$**. In particular $\mathbb E_y\alpha(H_{xy})\ge(3/4-o(1))t$ for every such $x$.

## What remains

The scalar profile $b=1$, $a=1$, $\Phi=1/2$ passes the inequality at five. This gives no graph realizing that profile. A way to test the surviving family is to choose $I_{xy}$ maximum in $H_{xy}$ and examine how often large independent sets can lie simultaneously in two vertex neighborhoods. For a fixed $x$ all these sets live in the same $K_4$-free graph $G[N(x)]$. Any two obey
$$
 \nu(G[I_{xy}\setminus I_{xz},I_{xz}\setminus I_{xy}])
 \ge |I_{xy}\cup I_{xz}|-(t-1),
$$
where $\nu$ is the matching number. Indeed the intersection is isolated in the union, and the bipartite graph on the differences has minimum vertex cover equal to its matching number.

Fix a choice of maximum sets for every pair and take $y,z$ independently uniform. For fixed $x,y$,
$$
 \mathbb E_z |I_{xy}\cap I_{xz}|
 \le |I_{xy}|\Delta/n\le (3+o(1))L
$$
because $I_{xz}\subseteq N(z)$. Thus for all but $o(n)$ choices of $x$ the required matching size averaged over $y,z$ is at least $(1/2-o(1))t$. Large pairwise matchings are compatible with the scalar test. The unresolved issue is their simultaneous realization with the original neighborhood incidences and the independence cap.

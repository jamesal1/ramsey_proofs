# Contacts with independent sets at the four-clique threshold

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 14 December 2026. This combines [equalized contact sampling](exchange-concentration.md) with [discard deletion](discard-deletion.md). It gives a strict improvement on some families and a necessary expansion condition for the others. The unconditional leading coefficient is still $1/2$. The new argument below is in ordinary mathematics.

Let $G$ be $K_4$-free with $\alpha(G)<t$, $L=\log t$, $U=t^2/L$ and $S=t^3/L^2$. Thus $S L/t=U$, $\Delta\le(1+o(1))U$, and adjacent vertices have at most $t$ common neighbors. Take **any** independent set $I$ with $|I|=ut$ and let $B$ be any subset of the outside vertices with at most $cL$ neighbors each in $I$. Fix $c>0$, $0<s\le 2/3$ and $p=\exp(-s/c)$.

## The contact bound

Writing $m=|B|$, if $m=\Omega(S)$, then

$$
 \boxed{\quad \frac{2e(B)}{m^2}\ \ge\
 \left(\frac{2-s}{1-u(1-p)}-o(1)\right)\frac{L}{t}.\quad} \tag{1}
$$

In particular the degree ceiling gives, without any restriction on $m$,

$$
 \frac{m}{S}\le\frac{1-u(1-p)}{2-s}+o(1). \tag{2}
$$

These statements are uniform in $I,B$ by the sequence argument below. We allow moving $u\in[0,1]$. At $u=1-o(1)$, the right side of (2) is strictly below $1/2$ for some $s$ whenever $c<2$, by the derivative at $s=0$. For a fixed fraction $\beta$ of the graph in $B$, divide (2) by $\beta$ to obtain an upper coefficient for that family.

## Two inputs to deletion

The following variant separates the initial triangle count from the worst edge codegree. Use $N$ for expected order, $M$ for expected twice-edge count and $T$ for expected triangle count. The initial graph may itself be random on subsets of a finite vertex set. Suppose $N_0>0$, $M_0\le N_0 D$, $D\to\infty$, every edge has codegree at most $D^{1-\lambda+o(1)}$ in every outcome, and
$$
 \frac{6T_0}{N_0 D^2}\le D^{-\mu+o(1)}
$$
for fixed $0<\lambda\le1$, $\mu>0$. Then
$$
 \mathbb E\alpha(H_0)\ge
 (\min(1,\lambda+\mu)-o(1))\frac{N_0\log D}{D}. \tag{3}
$$

Here are the changes to the [deletion proof, equations (3)–(6)](discard-deletion.md#continuing-through-the-second-interval). Start its finite probability vector at the given law. Use $f=N_0/N$ and replace the degree scale by $D$. The loss inequalities hold after averaging any current law. In particular $y=fM/(ND)$ starts at most one and $z=6f^3T/(N_0D^2)$ starts at most $D^{-\mu+o(1)}$. Fix $0<b<\min(1,\lambda+\mu)$ and choose $\epsilon>0$ so small that $b+\epsilon<1$, $\epsilon<\min(\lambda,1/2)$ and
$(1+2\epsilon)(b-\lambda+\epsilon)_+<\mu$.
Put $J=\log D$ and stop at clock $x=bJ$, $y\le J^{-2}$, $w=\log f-x\ge\epsilon J/2$ or $z\ge J^{-10}$. Up to the stop $q=M/N\ge J^{-2}D^{1-b-\epsilon/2}$ and $z/y^2\le J^{-6}$ unless the small-$y$ stop is initial. Integrating the first two inequalities of (6) gives $y\le1+o(1)$ and $w=O(\sqrt{J\log J})$. The third gives
$$
 \log z\le[-\mu+(1+2\epsilon)(b-\lambda+\epsilon)_++o(1)]J
$$
using the edge cap up to $(\lambda-\epsilon)J$ and the two-overlap bound thereafter. Zero triangles require no logarithm. Hence only the clock or small-$y$ stop can occur. The former pays $(b-o(1))N_0J/D$ in selections, the latter at least $N_0/(f+Dy)\gg N_0J/D$ by the random-order bound on the remainder. In every outcome selections together with an independent remainder set lie in the initial graph. Let $b$ tend to the stated minimum.

## Sampling and the triangle correction

Retain each point of $I$ independently with probability $p$ to form $P$. For $v\in B$ write $F_v=N(v)\cap I$. Include $v$ in $X$ if $F_v\subseteq P$ and a private independent coin succeeds with probability $p^{cL-|F_v|}$. Each marginal is $q_0=p^{cL}=t^{-s}$. The graph $H_0=G[X]$ is anticomplete to $I\setminus P$, so
$$
 N_0=mq_0,\qquad
 \mathbb E\alpha(H_0)\le t-|I|(1-p).
$$

Call an edge marked if its endpoints share a contact in $I$. Each vertex has at most $cLt$ marked neighbors, by the codegree bound on edges to its contacts. Unmarked pairs on edges survive independently. Thus
$$
 M_0\le 2e(B)q_0^2 + m cLt q_0.
$$
Write $d=2e(B)/m$. It is at least $(2-o(1))mL/t$ by the original discard theorem at scale $t^{2+o(1)}$ with edge cap $t$ (apply it at any slightly smaller ceiling than $2mL/t$ to contradict a fixed deficit). Hence $d=\Theta(U)$ and $D=q_0d+cLt=(1+o(1))q_0 d$ is a valid ceiling for $M_0/N_0$.

Unmarked triangles contribute at most $O(mUt q_0^3)$ in expectation. At most $O(m cLt^2)$ triangles have a marked edge, by counting these edges and their common neighbors. **No contact belongs to all three vertices of a triangle**, since that would give a $K_4$. The sum of the three pairwise overlaps of their contact sets is therefore at most $3cL/2$. The joint probability is $q_0^3$ times $p$ to the negative of this overlap sum, at most $q_0^{3/2}$. It follows that
$$
 \frac{6T_0}{N_0D^2}
 = O\left(\frac{t}{U}+\frac{Lt^2}{U^2 q_0^{3/2}}\right)
 \le t^{-1+o(1)}
$$
for $s\le2/3$. There is no concentration hypothesis on the sample. With $D=t^{2-s+o(1)}$ the two exponents in (3) are $\lambda=(1-s)/(2-s)$ and $\mu=1/(2-s)$. Their sum is one. Consequently
$$
 t-|I|(1-p)\ge(2-s-o(1))mL/d,
$$
which proves (1). Using the worst edge cap for both inputs instead would give only $2-2s$ in the numerator.

## A cut inequality

Take disjoint sets $A,B$ of orders $(a+o(1))S,(b+o(1))S$ with $a,b>0$. Work along a subsequence with limiting parameters
$$
 \frac{2e(A)}{SU}\to ar,\qquad
 \frac{2e(B)}{SU}\to bz,\qquad
 \frac{e(A,B)}{SU}\to x.
$$
Here $2a\le r\le1$, $2b\le z\le1$ by deletion and the degree ceiling. For uniform $e=vw\in E(A)$ use the independent set $I_e=A\cap N(v)\cap N(w)$ and put $u_e=|I_e|/t$.

We have $\mathbb E u_e\ge r-o(1)$. Indeed at each $v\in A$ with $k=d_A(v)\ge\eta U$ for fixed $\eta>0$, its link inside $A$ is triangle-free with independence number below $t$. The greedy degree bound gives link average degree at least $k/t-1$, so its logarithm is $(1+o(1))L$ since it is at most $t$. The triangle-free independence lemma now gives at least $(1-o(1))k^2 L/t$ ordered edges there. Sum over vertices, losing at most $\eta^2 |A|U^2$ from the sum of squares. The full sum of ordered edge counts is $2\sum_{e\in E(A)}|I_e|$. Apply Cauchy to the degrees and send $\eta$ to zero.

Write $F_e=\sum_{w\in B}|N(w)\cap I_e|/(SL)$ and $m_e(c)=|\{w\in B:|N(w)\cap I_e|\le cL\}|$. Counting first at the common neighbor gives
$$
 \sum_{e\in E(A)} SL F_e
 =\sum_{v\in A} d_B(v)e(G[N(v)\cap A])
 \le \frac{t}{2}\sum_{v\in A} d_B(v)d_A(v)
 \le (1+o(1))\frac{tU}{2}e(A,B).
$$
Since $SL=tU$, we have $ar\,\mathbb E F_e\le x+o(1)$. On the other hand, (1) and (2) give
$$
 \frac{\mathbb E m_e(c)}{S}
 \le \min\left\{\frac{1-r(1-p)}{2-s},
 \sqrt{\frac{bz(1-r(1-p))}{2-s}}\right\}+o(1).
$$
For the square root use $e(B_{\rm low})\le e(B)$ and Jensen. The resulting squared bound holds also for pools of size $o(S)$.

In particular for any fixed $0=c_0<c_1<\cdots<c_k$, with $p_j=\exp(-s/c_j)$ for $j\ge1$,
$$
 \boxed{x\ \ge\ ar\sum_{j=1}^k (c_j-c_{j-1})
 \left[b-\frac{1-r(1-p_j)}{2-s}\right]_+.} \tag{4}
$$
Indeed each outside vertex contributes at least the sum of interval lengths for thresholds strictly below its normalized contact count. This also works with the square-root bound or the better of the two at each threshold. The reversed inequality with the roles of the parts exchanged holds as well.

### Vanishing cross density

If $x=0$, the square-root bound forces $b^2\le bz(1-r(1-p))/(2-s)$ for every fixed $c,s>0$ in range. First take $c\downarrow0$ and then $s\downarrow0$. Exchanging sides gives
$$
 2b\le z(1-r),\qquad 2a\le r(1-z).
$$
Cauchy on $(\sqrt r,\sqrt{1-r})$ and $(\sqrt{1-z},\sqrt z)$ yields
$$
 \boxed{\sqrt{2a}+\sqrt{2b}\le1.}
$$
An asymptotically balanced partition with $e(A,B)=o(SU)$ therefore forces $n\le(1/4+o(1))S$. For this limiting application even the weaker $2-2s$ sampling bound works.

### A positive cut threshold

Suppose $n/S\to C\ge9/20$ and $A,B$ form an asymptotically balanced partition. Then $x>1/200$. To prove this, suppose $x\le1/200$. Since $2e(G)/(SU)\ge 2C^2-o(1)$,
$$
 D=ar+bz\ge 2C^2-2x\ge0.395,\qquad
 \frac{ar^2+bz^2}{D}\ge D/C\ge 7/8 .
$$
Add (4) in the two directions, dropping positive parts. The weighted mean of $r,z$ is at least $7/8$ by the last display. Take $s=1/2$ and thresholds $0.10,0.20,0.25,0.30$. The corresponding $p_j$ are below $0.01,0.09,0.14,0.20$ respectively, so $\sum_j(c_j-c_{j-1})p_j\le0.027$. Since $a=b\ge0.225$,
$$
 2x\ge D\left(0.30\cdot0.225
       -\frac{0.30/8+(7/8)\cdot0.027}{1.5}\right)
 \ge0.395\cdot0.02675>0.01,
$$
a contradiction. Thus the upper coefficient is at most $0.45$ on the family admitting an asymptotically balanced cut with at most $(0.005+o(1))SU$ edges across it.

## Rigidity if the coefficient reaches one half

Suppose $n\sim S/2$, and let $\rho=2L/t$ so $\rho n\sim U$. Write $h_{xy}=|N(x)\cap N(y)|$, also allowing $x=y$. Then the following conditions are equivalent.

1. Every set $B$ of order $\Omega(n)$ has $2e(B)/|B|^2\le(1+o(1))\rho$.
2. Uniformly for **every** independent set $I$,
   $$\sum_y\left||N(y)\cap I|-\rho |I|\right|=o(nL).$$
3. For a uniform edge $vw$ and independent uniform vertex $y$,
   $$|N(v)\cap N(w)\cap N(y)|/L\ \longrightarrow 2$$
   in probability.
4. For a uniform ordered vertex pair $x,y$, $h_{xy}/t\to2$ in probability.
5. Even with a prescribed first vertex,
   $$\max_x\sum_y |h_{xy}-\rho d(x)|=o(nt).$$

**Proof.** At this order the average and maximum degree are both asymptotic to $U$. The argument for $\mathbb E u_e$ applied to the entire graph shows $h_{vw}/t\to1$ for a uniform edge, since each edge codegree is at most $t$.

For 1 to 2, pass to any sequence of independent sets with $|I|/t\to u$. If $u=0$, sum the degrees in $I$. Otherwise, for any $0<c<2u$, the function
$$
 \frac{2-s}{1-u+u\exp(-s/c)}
$$
has value 2 and derivative $2u/c-1>0$ at zero. Take a small fixed positive $s$. By (1) and condition 1 only $o(n)$ vertices can have fewer than $cL$ contacts. As $c\uparrow 2u$ the total shortfall from $\rho|I|$ is $o(nL)$. The sum of all contacts is at most $(1+o(1))U|I|$, so the total excess is also $o(nL)$. This implies 3 by taking $I=N(v)\cap N(w)$.

For 3 to 4, orient the sampled edge as $xv$. With probability tending to one over its first endpoint $x$ and the uniform $y$, all but a vanishing fraction of the choices $v\in N(x)$ give at least $(2-o(1))L$ triple neighbors, by Markov. The first endpoint law differs from uniform by $o(1)$ in total variation by degree concentration. Now
$$
 (2-o(1))L d(x)
 \le\sum_{v\in N(x)}|N(v)\cap N(x)\cap N(y)|
 =\sum_{w\in N(x)\cap N(y)} h_{xw}\le t h_{xy}.
$$
Thus $h_{xy}\ge(2-o(1))t$ for typical pairs. Its mean is $\sum_x d(x)^2/n^2\sim2t$, giving 4 and mean absolute deviation $o(t)$.

For 4 to 1, expand
$$
 \sum_y |N(y)\cap B|^2=\sum_{v,w\in B} h_{vw}
 =2t|B|^2+o(n^2t).
$$
The first moment is $(1+o(1))U|B|$ for $|B|=\Omega(n)$, and $U^2/n\sim2t$. Hence the variance over $y$ is $o(U^2)$. Summing over $y\in B$ gives 1, in fact with equality to leading order.

Finally 2 implies 5. For fixed $\eta>0$, partition $N(x)$ greedily into independent blocks until fewer than $\eta U$ vertices remain. Each remaining link subset of size at least $\eta U$ is triangle-free with maximum degree at most $t$, so the independence lemma gives a block of size at least $\eta t/2$ for large $t$. There are $O_\eta(U/t)$ blocks. Sum the errors in 2 over these blocks to get $o_\eta(nt)$ since $UL=t^2$. The leftover gives $O(\eta U^2)=O(\eta nt)$ by summing degrees. Send $\eta$ to zero. Condition 5 implies 4 by degree concentration.

Thus a single exceptional independent set with a fixed average absolute contact error on the $L$ scale forces a failure on a positive fraction of edge–vertex triples along a subsequence. Conversely, a failure of 1 yields a macroscopic cut of reduced density by subtracting the excess internal degree from the total degree. The cut need not be sparse enough for the numerical exclusion above.

### A test inside the links

Still at $n\sim S/2$, suppose that in almost every link the edge density of **every** subset of relative order bounded away from zero is $(1+o(1))L/t$, uniformly for each fixed relative cutoff. Then condition 1 follows.

Indeed, for any $B$ put $g(v)=|B\cap N(v)|/U$. In a typical link $N(v)$, all but $o(U)$ vertices $w$ have degree into $B\cap N(v)$ equal to $(g(v)+o(1))t$. To see this, polarization of the assumed induced counts gives the corresponding ordered edge counts between any two subsets up to $o(Ut)$, using the degree cap $t$ for sets of size $o(U)$. Take the first subset to be the vertices with positive deviation, then those with negative deviation. The degree being estimated is $|B\cap N(v)\cap N(w)|$, symmetric in the two endpoints. Hence a uniform edge $vw$ has $|g(v)-g(w)|=o(1)$ in probability.

If $g$ does not concentrate, pass to a nonconstant limiting distribution on $[0,2]$. Cut at a continuity point with positive mass on both sides. Only $o(SU)$ edges cross, by first allowing a thin band at the threshold and then shrinking its width. This contradicts $\sqrt{2a}+\sqrt{2b}\le1$ since $a+b=1/2$ with both positive. Thus $g$ concentrates at its mean $|B|/n+o(1)$, giving 1. In particular, a macroscopic density discrepancy in the parent requires discrepancies in a positive fraction of triangle-free links.

## Remaining obstruction

No argument here forces such a cut. For example, the numerical parameters $C=1/2$, $a=b=1/4$, $r=z=1/2$, $x=1/8$ describe a balanced split at the global edge density. They pass (4) even with its square-root refinement, since $1-r(1-p)\ge1/2$ and $2-s\le2$. These numbers describe a limitation of the test, without asserting a graph realizing them. At the same ceiling, an independent common neighborhood of size $(1-o(1))t$ has at most $(2+o(1))L$ contacts per outside vertex on average by the degree ceiling. A distribution concentrated near $2L$ passes (2) for all fixed thresholds. The next issue is to force a lower tail larger than (2) permits or use the adjacency constraints between contact sets even when all their sizes are typical.

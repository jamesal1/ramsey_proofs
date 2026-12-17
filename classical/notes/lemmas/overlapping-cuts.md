# One edge decision across many roots

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. The finite estimates below concern a family of forbidden triangles in a candidate graph. The application at four uses [contact uniformity](uniform-links.md#statements), [clique pruning](shared-root-tests.md#general-form-for-all-clique-sizes) and the [earlier retention count](triangle-retention.md#finite-proof-and-exact-slack). These deductions have not been checked in Lean.

## What the common decision costs

Suppose $G$ avoids $K_4$ and an independent set of size $t$, with $L=\log t$, $q=L/t$, $U=t^2/L$ and $n\sim U/(2q)$. Write $m_0=qn^2$. The actual graph has $(1+o(1))m_0$ edges. At a typical root $x$ record the supports $S_y^x=N(x)\cap N(y)$ of the outside vertices and form the [pruned graph of eligible pairs](reversed-labels.md#a-joint-budget-for-forbidden-cliques) $P_x$, padding to the full vertex set by isolated vertices. Arbitrary independent choices in the supports are allowed. For almost every root the number of actual edges lost is $o(m_0)$, including edges touching the root or its link.

We will use one candidate graph $Q$ containing all but $o(m_0)$ actual edges. The following choices work.

* Take $P_x$ itself and compare the different witnesses $v\in N(x)$.
* Intersect the eligible graphs of a fixed number of typical roots. The number of roots can grow if the sum of the loss bounds is still $o(m_0)$.
* Use a law on roots with mean loss $\epsilon m_0$, $\epsilon=o(1)$, for instance the uniform law. Put $s_e=\Pr_x(e\in P_x)$ and take $Q=\{e:s_e\ge1-\delta\}$ where $\delta\downarrow0$ and $\epsilon/\delta\to0$. The number of omitted actual edges is at most $\epsilon m_0/\delta$. In particular
$$
 \mathbb E_{x,x'} e(P_x\cap P_{x'})
 =\sum_e s_e^2\ge (1-\delta)^2 e(Q)
$$
for independent roots. This is also an upper bound on $e(Q)$ after division by $(1-\delta)^2$. No independence of edge decisions is assumed.

Put $J=G\cap Q$. For each index $i=(x,v)$, $v\in N(x)$, mark any weighted family of triangles $yzw$ of $Q$ whose vertices are outside $x$ and satisfy $v\in S_y^x\cap S_z^x\cap S_w^x$. Such a triangle cannot be completely retained in $J$. An index can also group several witnesses or an entire first root. Weights are nonnegative. Multiple markings count with multiplicity throughout. The decision on $yz$ must be identical at every index.

Here is the principal consequence. Suppose $e(Q)\sim c m_0$ for a finite constant $c$. If the pooled triangle loads are asymptotically uniform in mean square and the negative eigenspaces defined below have negligible overlap and negligible individual contribution, then **$c\ge2$**, even if every separate index admits a cut of fraction one at each center. More generally, for $c<2$ the quantitative alternatives (2) and (6) below require either uneven pooled loads or agreement of the local cuts. There is no assumption of independent labels. This test requires a nonempty family of forbidden triangles.

## Do high loads fall on the same edges?

All calculations until the asymptotic applications are finite. Let $b_{ie}$ be the total weight at index $i$ through edge $e$, $b_e=\sum_i b_{ie}$, and $W=\sum_e b_e>0$. This is three times the total triangle weight. Write
$$
 f=\frac{e(J)}{e(Q)},\qquad a=\frac{\sum_{e\in J} b_e}{W},\qquad
 V=\mathbb E_{e\in E(Q)}\left(\frac{b_e}{\bar b}-1\right)^2,
 \qquad \bar b=W/e(Q).
$$
On a uniform candidate edge the covariance of retention and normalized load is $a-f$. Therefore
$$
 a\ \ge\ a_0:=\max\{0,f-\sqrt{f(1-f)V}\},\qquad a\le 2/3. \tag{1}
$$
An exact alternative lower bound is the sum of the smallest $e(J)$ loads divided by $W$. In applications one may use a known lower bound for $e(J)$ in this sorted sum. The upper bound is the three-edge count.

To measure alignment of the loads, let $\pi_i=\sum_e b_{ie}/W$ and $l_i(e)=b_{ie}/(\pi_i\bar b)$ for indices of positive mass. Each $l_i$ has mean one. Then
$$
 V=\sum_i\pi_i^2\operatorname{Var}(l_i)
 +\sum_{i\ne j}\pi_i\pi_j\mathbb E_e[(l_i(e)-1)(l_j(e)-1)]. \tag{2}
$$
If the individual variance terms after weighting are negligible, a positive $V$ requires positive average covariance across different indices. A large variance at each index separately does not suffice. For instance if $1<c<3/2$, (1) already requires $V\ge (1-2c/3)^2/(c-1)-o(1)$. If $c=1$ it requires unbounded $V$ whenever $W>0$.

## Can all the local cuts use one set of neighbors?

At center $y$ take the coordinate set of $z$ with $b_{yz}>0$. All matrices at this center act on that same set, padding with zeros. Put $A_{iy}(z,w)$ equal to the weight of $yzw$ at index $i$, symmetrically, with zero diagonal. Let $D_{iy}$ be its diagonal degree matrix, $D_y=\sum_i D_{iy}$ and $M_y=\operatorname{tr}D_y$. Omit empty centers. Then $D_y(z,z)=b_{yz}$, $\sum_y M_y=2W$. Use center probabilities $\nu_y=M_y/(2W)$.

Fix $0\le\gamma\le1$. Write $B_+$ for the positive spectral part of a real symmetric matrix and set
$$
 B_{iy}=\left[-D_y^{-1/2}(A_{iy}+\gamma D_{iy})D_y^{-1/2}\right]_+,
 \quad
 d_y=\max_i\|B_{iy}\|_{\rm op},\quad
 C_y=\sum_{i\ne j}\operatorname{tr}(B_{iy}B_{jy}).
$$
These are candidate data. The positive part keeps the directions where the negative adjacency contribution exceeds the allowed diagonal term. In particular
$$
 d_y\le (1-\gamma)\max_{i,z}\frac{b_{i,yz}}{b_{yz}}, \tag{3}
$$
since $A_{iy}\succeq-D_{iy}$ by summing squares over edges. The mixed trace is nonnegative. If $B_{iy}$ has positive eigenvalues $\lambda_{ir}$ and unit eigenvectors $u_{ir}$ at this center, then
$$
 \operatorname{tr}(B_{iy}B_{jy})
   =\sum_{r,s}\lambda_{ir}\lambda_{js}|\langle u_{ir},u_{js}\rangle|^2. \tag{4}
$$
Only shared incident edges enter the inner products. In particular, the signs preferred by two local cuts can cancel on their overlap.

Let $S_y=D_y^{-1/2}(\sum_i A_{iy})D_y^{-1/2}$, using $S_y$ here only for this matrix. Then
$$
 S_y\succeq-(\gamma+\xi_y)I,\qquad
 \xi_y=\min(1-\gamma,d_y+\sqrt{C_y}). \tag{5}
$$
Indeed $S_y\succeq-\gamma I-\sum_i B_{iy}$. Concatenate the square roots $B_{iy}^{1/2}$ horizontally to form $X$. The norm of $XX^\top=\sum_i B_{iy}$ equals that of $X^\top X$. The block diagonal of the latter has norm $d_y$. The off-diagonal part has squared Frobenius norm $C_y$. This proves the estimate, using also the elementary lower eigenvalue bound $-1$. One can replace $\sqrt{C_y}$ by the off-diagonal operator norm for a stronger test.

The simultaneous constraint is
$$
 \boxed{\quad \mathbb E_\nu \xi_y\ \ge\
 \big[\,2a_0\{1-2(1+\gamma)(1-a_0)\}\,\big]_+ .\quad} \tag{6}
$$
To prove it, take **one** indicator $r_y(z)={\bf1}_{yz\in J}$ for all indices at $y$ and let $a_y$ be its $D_y$-weighted mean. The sum $K$ of the cut weights defined by these indicators equals $aW$ plus the weight of triangles with exactly one retained edge, by the [cut identity](triangle-retention.md#finite-proof-and-exact-slack). In particular $K\ge aW$. The centered indicator in (5) gives the upper bound $M_y(1+\gamma+\xi_y)a_y(1-a_y)$ for the cut at $y$. Using $\mathbb E_\nu a_y=a$ gives
$$
 a\le 2(1+\gamma)\big(a(1-a)-\operatorname{Var}_\nu(a_y)\big)
        +\tfrac12\mathbb E_\nu\xi_y .
$$
This implies (6) since the positive part there is nondecreasing on $[0,1]$. The same proof permits a lower bound for $a$ from the sorted loads.

### Consequences

One can apply the finite test using only statistics of the marked candidate graph. Put $s=\mathbb E_\nu\xi_y$ and
$$
 b=\min\left\{\frac23,
 \frac{1+2\gamma+\sqrt{(1+2\gamma)^2+4(1+\gamma)s}}{4(1+\gamma)}\right\},
 \qquad
 F_*=\frac{2b+V+\sqrt{V(V+4b(1-b))}}{2(1+V)}.
$$
Then $f\le F_*$. Indeed (6) bounds $a_0$ by $b$. For $f>b$ square $f-b\le\sqrt{f(1-f)V}$ and take the upper root. This also covers $f\le b$ since $F_*\ge b$. Thus in the Ramsey application $e(Q)\ge(1-o(1))m_0/F_*$. We may minimize $F_*$ over all markings of positive total weight and all cutoffs. The bound is uniform since the same graph $J$ is used throughout.

If $V=o(1)$ and $\mathbb E_\nu \xi_y=o(1)$, then
$$
 c\ge\max\{3/2,\ 2(1+\gamma)/(1+2\gamma)\}.
$$
For $\gamma=0$ this is the factor two asserted above. With $V=o(1)$ and $\mathbb E_\nu d_y=o(1)$ one obtains the following necessary overlap, even when (5) gives a nontrivial error.
$$
 \mathbb E_\nu C_y\ge
 \left[\frac2c\left(1-2(1+\gamma)(1-1/c)\right)\right]_+^2-o(1),
$$
by Cauchy. For $\gamma=0$ and candidate density $3q$ we have $c=3/2$ and the required lower bound is $16/81-o(1)$. With negligible overlap and individual contribution instead, (1) and (6) require $V\ge(1-c/2)^2/(c-1)-o(1)$ for $1<c<2$ and $\gamma=0$. At $c=3/2$ this is $1/8-o(1)$.

## Direct test of the local discrepancies

There is also a version that does not need a common candidate graph, positive triangle mass or a spectral decomposition. Work at any family of typical first roots $x$ with uniform vanishing errors, and $e(P_x)=c_x m_0$ with $c_x$ bounded. Use a slowly vanishing overlap tolerance as in [the one-root discrepancy estimate](triangle-retention.md#aggregation). For $v\in H_x=N(x)$ put
$$
 Y_{xv}=\{y:v\in S_y^x\},\quad F_{xv}=P_x[Y_{xv}],\quad
 D_{xvy}=N_{F_{xv}}(y).
$$
Empty sets are used off these incidences. For each $x,v$ give the triangles in $F_{xv}$ nonnegative weights $\lambda_{xv}(y,z,w)$ symmetric in the three vertices, with load at most $KL$ on each edge for a fixed $K$. These are test weights. Arbitrary data admit such weights by scaling or capping the load. The proof needs no bound on the unweighted triangle counts. For example one can give a triangle the minimum of one and $KL$ divided by the maximum unweighted load on its three edges.

Use a single choice $R_y$ of neighbors of $y$ for all $x,v$. At an ordered pair $yz$ with $z\in D=D_{xvy}$ let $B=D\cap R_y$ and define
$$
 h_{xvy}(z)=\max\left\{-K-2,\quad
 \frac{\sum_{w\in D}\lambda_{xv}(y,z,w)(1-2{\bf1}_{w\in B})}{L}
 -\frac{|D|-2|B|}{t}\right\}.
$$
Set $h=0$ elsewhere, and give absent triangles weight zero. Require $|B|\le t$ on all incidences. Then $|h|\le K+2$. Before clipping, summing $Lh$ over $z\in B$ gives exactly the weighted cut difference of [equation (4)](triangle-retention.md#a-density-bound-with-no-hypothesis-on-triangle-loads) with baseline $q$ in place of $c_vq$. We choose this baseline to avoid needing an upper bound on $c_v$.

Define an array on all ordered pairs of the parent by
$$
 u_x(y,z)=\frac1{2L}\sum_{v\in H_x}h_{xvy}(z),\qquad
 \langle u,w\rangle_0=\frac1{2m_0}\sum_{y\ne z}u(y,z)w(y,z).
$$
Each candidate edge participates in $(2+o(1))L$ summands, so $u_x$ has uniformly bounded entries and bounded squared norm. The following estimates hold with **the same choices** at all centers and all roots. They apply to every admissible weighting, even if it varies by root.

1. At one first root the off-diagonal inner products must satisfy
$$
 \frac{1}{2m_0(2L)^2}
 \sum_y\sum_{v\ne v'\in H_x}\sum_z h_{xvy}(z)h_{xv'y}(z)
 \ \ge\ (2-c_x)_+^2-o(1). \tag{7}
$$
2. For $k\to\infty$ distinct typical first roots, with $\bar c$ their mean multiplier,
$$
 \frac1{k(k-1)}\sum_{x\ne x'}\langle u_x,u_{x'}\rangle_0
 \ \ge\ (2-\bar c)_+^2-o(1). \tag{8}
$$
Only shared candidate edges contribute to (8). In (7) the terms occur only at pairs of points in the same shared support $S_y^x\cap S_z^x$. For example an average candidate density of $3q$ requires at least $1/4-o(1)$ in (8) in this normalization. This is a signed inner product bound, not a correlation coefficient normalized by the two observed variances.

### Proof

Use the actual rows $R_y=N_G(y)$ and the parent adjacency array $g$. Then $|B|\le t$ by the codegree cap at $yv$. With $s_{xvy}=|B|$, summation of the weighted terms against $g$ inside $F_{xv}$ gives twice the weight of triangles with exactly one actual edge and zero from all others. No triangle has all three edges in $G$ since $v$ sees all three vertices. Clipping can only increase the result. Consequently
$$
 \sum_{y,z} g(y,z)\sum_v h_{xvy}(z)
 \ \ge\ \frac1t\left(2\sum_{v,y}s_{xvy}^2-t\sum_{v,y}|D_{xvy}|\right).
$$
The number of incidences $(v,y)$ with $y\in Y_{xv}$ is at most $(1+o(1))U^2$ by the degree ceiling. Each oriented edge in $G\cap P_x$ contributes $(2+o(1))L$ to the sum of the $s_{xvy}$. Thus $\sum s_{xvy}\sim4Lm_0\sim U^2t$ and $\sum s_{xvy}^2\ge(1-o(1))U^2t^2$. Likewise $\sum |D_{xvy}|=(c_x+o(1))U^2t$. After normalization,
$$
 \langle g,u_x\rangle_0\ge 2-c_x-o(1),\qquad
 \|g\|_0^2=1+o(1). \tag{9}
$$
Cauchy gives $\|u_x\|_0^2\ge(2-c_x)_+^2-o(1)$. In its expansion the diagonal $v=v'$ contributes at most $O_K(c_x/L)$ by the bounded entries and the incidence count. This proves (7). Average (9) over $x$ before applying Cauchy to get the squared norm bound for the mean array. The diagonal $x=x'$ contributes $O_K(1/k)$ since each array has bounded norm. This proves (8).

### Using the test without knowing the retained edges

For a candidate-only upper bound in (8), at each $y$ maximize the sum over $x\ne x',z$ using **one** subset $R_y$ of the union of its candidate neighborhoods, with $|R_y|\le(1+o(1))U$ and $|R_y\cap D_{xvy}|\le t$. The same procedure applies in (7). Relaxing symmetry between $y$ and $z$ in this upper bound is safe. One may also impose the aggregate size estimate $\sum s_{xvy}\sim U^2t$ per root when optimizing jointly. For fixed weights the maxima provide exclusion tests. A stronger order is to minimize the score over the allowed weights for each fixed choice of rows before maximizing over rows, since the actual rows work for all weights. Neither step asserts that the resulting maximum is small on every template.

In particular, if the left side of (8) is at most $\eta+o(1)$ even after that maximization, then the mean candidate density is at least $(4-2\sqrt\eta-o(1))q$. This tests directly whether the separate discrepancy witnesses can be chosen together. It is useful when individual maximizations in the previous test give no loss.

## Two checks and a limitation

### Every separate cut can be perfect

Take $Q=K_m$ with $3\mid m$. Use one index for each balanced coloring of its vertices with three named colors. At this index give weight one to each triangle using all three colors. With just one index, deleting every edge between the first two colors suffices. It leaves a fraction $7/9+o(1)$ of all edges. Every nonempty local graph at that index is complete bipartite on the two colors different from the center's, with cut fraction one.

With all indices, every edge has equal load. If there are $s$ indices, then at each center and $\gamma=0$ the matrices $B_{iy}$ take the form
$$
 B_{iy}=\ell^{-1}u_i u_i^\top,\qquad
 \ell=s\,\frac{2m/3}{m-1}.
$$
Here $\ell$ counts the indices separating a fixed pair of vertices. The unit vector $u_i$ has opposite constant signs on the two active classes and vanishes on the center's color. The nonzero negative eigenvalue before normalization is $-m/3$, and each pooled degree is $\ell m/3$. Permutation symmetry on the $m-1$ coordinates and orthogonality to constants give $\sum_i u_i u_i^\top=s\Pi/(m-2)$, where $\Pi$ projects off constants. Consequently
$$
 d_y=1/\ell,\qquad C_y=\ell^{-2}(s^2/(m-2)-s)=o(1).
$$
The simultaneous test gives $f\le1/2+o(1)$. This is sharp, since now every triangle is marked and a balanced complete bipartite graph works. Repeating just one coloring instead would give identical directions with $C_y=1-1/s$ on its active coordinates. This example checks the finite comparison. It does not realize the prescribed Ramsey supports.

### At minimal supply the agreement is automatic

Suppose $c_x=1+o(1)$, with the notation of (7). Then for the actual rows and **all** bounded-load weights there,
$$
 \|u_x-g\|_0=o(1). \tag{10}
$$
Indeed only $o(m_0)$ candidate edges are missing from $G$. Each is counted at $(2+o(1))L$ witnesses and has load at most $KL$ per witness. Since every weighted triangle must use a missing edge, their total weight over witnesses is $o(m_0 L^2)$. The triangle terms in $h$ therefore cost $o(m_0 L)$ in absolute sum over all incidences $(v,y,z)$ after division by $L$.

Write $d=|D_{xvy}|$ and $s=s_{xvy}$. Over the incidences $(v,y)$ the sums of $d$ and $s$ are both $(1+o(1))U^2t$, with $d\ge s$, $s\le t$, and at most $(1+o(1))U^2$ incidences. Hence $\sum(d-s)+\sum(t-s)=o(U^2t)$. For any fixed $\tau>0$, the incidences with $|s-t|+|d-t|>\tau t$ have $o(U^2t)$ total $d$, by bounding $d\le t+(d-s)$. Elsewhere the baseline $(2s-d)/t$ differs from one by at most $2\tau$. Since clipping fixes one and $h$ is bounded, the mean absolute difference of $h$ from one on its active incidences is $o(1)$. Average over witnesses and use the total-overlap test. This gives (10) first in normalized absolute sum and then in mean square by boundedness, since $P_x$ and $G$ differ in $o(m_0)$ edges.

Thus (8) is asymptotically an equality at minimal supply if that regime is realized. On a common $Q$ with $c=1$, the missing $o(m_0)$ edges must carry at least one third of the load **at every index with positive weight**, since each marked triangle needs a missing edge. The missing step is to show that the actual supports cannot produce such accurate predictions of the parent graph, or cannot concentrate the loads that strongly. Treating distinct roots as independent evidence of a cut discrepancy would miss (10).

The [visible reconstruction argument](paired-reconstruction.md#removing-hidden-choices-from-the-decoder) explains how to remove any dependence of the independent choices on hidden edges in the minimal-supply case.

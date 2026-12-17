# A limit on sparse repairs of random ordered flags

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 14 December 2026. This is a restriction on a construction method. The general lower bound problem remains open.

## Result

Let $q$ tend to infinity through prime powers, $\sigma=\log q$, $Y=\log\sigma$, and
$$
 q^3\sqrt{\sigma}\le n\le 2q^3\sigma Y.
$$
Take independent uniform flags $(a_i,H_i)$ of a point on a plane in $\mathrm{PG}(3,q)$. Let $G$ be the [Bradač ordered graph, §2.5](https://arxiv.org/pdf/2605.28793). For $i<j$ join $i,j$ when $a_i\in H_j$ and $a_j\notin H_i$. A clique's points are successively outside the span of all previous points, yet all lie on the last plane. Thus $G$ is $K_4$-free.

**Claim.** For each fixed $\epsilon>0$, with probability tending to one, every $K_4$-free graph $J$ on these positions satisfying **either** condition below obeys
$$
 \alpha(J)\ \ge\ c_\epsilon q\sigma Y.
 \tag{1}
$$

1. At most $q^{5-\epsilon}$ edges $i<j$ of $J$ violate $a_i\in H_j$. In particular one may add arbitrary mutual incidences and delete arbitrary old edges.
2. At most $q^{5-\epsilon}$ edges of $G$ are missing from $J$. Additions are unrestricted subject to $K_4$-freeness.

The second condition compares graphs on the full list. Under the first condition the proof also works on any fixed positive fraction of positions, with a constant depending on that fraction. Equivalently one can replace $n$ by the surviving order there and allow a constant factor in the lower size threshold.

For $\alpha(J)<t$, (1) gives $n\ll_\epsilon t^3/(\log t\,\log\log t)^2$ in this range. Indeed $t\gtrsim q\sigma Y$ implies $q\lesssim t/(\log t\,\log\log t)$ by inversion, and $n\lesssim tq^2$. So a construction at $n\asymp q^3\log q$ with $\alpha=O(q\log q)$ needs both $q^{5-o(1)}$ forward-incidence violations and $q^{5-o(1)}$ deletions. The conclusion allows savings by logarithmic factors.

**Inputs and contribution.** The [multiscale flag obstruction](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/flag-obstruction/) from Cinna Davis's project supplies the plane, grouping and backwards selection strategy. Its [review](https://itsdavis.com/solved-conjectures/results/off-diagonal-ramsey-order/review/) reports self-review only. The argument below gives the estimates used here directly. The changes are extracting independent subgroups after mutual additions, allowing extra conflicts during selection, and charging new edges to deleted witnesses via a projective second moment. The latter uses [Tropp, matrix Chernoff, Theorem 5.1.1](https://arxiv.org/pdf/1501.01571#page=65).

## 1. Independent sets despite extra edges

We prove a slightly more flexible version on the middle half of the list. Assume at most $q^{5-\delta}$ edges there are **exceptions**, for a fixed $0<\delta<1$. Count as exceptional

* every pair joined with neither incidence, and
* a reverse-only edge $i<j$ with $a_i\notin H_j$, $a_j\in H_i$ and $j-i\ge n/(1000Y)$.

Short reverse-only edges within intervals are allowed. Assume each ambient point and plane occurs at most $\sigma^5$ times. This holds with high probability by binomial tails and a union bound.

Split the middle half into $2m$ consecutive intervals of nearly equal size and use every other one, where $m=\lfloor Y/(12\log 2)\rfloor$. Thus different used intervals are separated by at least the gap above. Under condition 1 alone we can use the entire surviving list and split directly into $m$ intervals without gaps.

**Projection.** A uniform plane $\Pi$ contains the point of any flag with probability $\asymp1/q$, and two distinct points with probability $O(q^{-2})$. In each chosen interval of size $b$, the number of points retained, counting multiplicity, has expectation $\asymp b/q$ and variance $O(\sigma^5 b/q)$, since distinct point inclusion indicators have nonpositive covariance. Exclude flags with $H_i=\Pi$, losing at most $\sigma^5$ positions. All exceptions have distinct points. By Chebyshev, Markov and a union bound one plane gives simultaneously

* $\gtrsim q^2\sqrt{\sigma}/m$ retained positions in each interval,
* at most $q^{3-\delta/2}$ induced exceptions.

Use the line $\ell_i=H_i\cap\Pi$ as the label of each retained position. Incidence between retained points and planes is preserved.

**Creating groups.** Number intervals from last to first. In interval $i$ set $r_i=2^{m-i}\le \sigma^{1/12}$. At most $O(q^2 r_i^3)$ positions lie on labels used fewer than $\binom{r_i+2}{3}$ times. This is negligible. Each label uses at most $(q+1)\sigma^5$ positions by the point cap, but we need a better bound. For the random input, the total number of flags whose point lies on a given ambient line and whose plane contains that line has expectation $O(n/q^3)$ by incidence counting. A union bound over $O(q^4)$ lines gives a simultaneous cap $\sigma^5$ with high probability. Every position with a given projected label is among those flags.

By the elementary Ramsey recursion $R(4,r)\le\binom{r+2}{3}$, each sufficiently frequent label therefore supplies an independent group of $r_i$ positions in $J$. Fix one per label in its interval. There are $q^{2-o(1)}$ groups in every interval. This is where mutual edges are absorbed. The argument never treats a whole label as independent.

**Selection within an interval.** Fix $\rho=\min(\delta/40,1/100)$ and $\eta=\rho/4$. Consider $M\ge q^{2-2\rho}$ groups of size $r=r_i$ on different labels. Join groups in an auxiliary graph for any point on the other's label. Suppose its average degree is at most $D=10 r M/q$. We show we can choose $\gtrsim_\delta q\sigma/r$ groups avoiding both auxiliary edges and exceptions between groups.

Write $A$ for the plane line-by-point incidence matrix of size $v=q^2+q+1$. Let $R$ have rows the indicators of the distinct points of each group, padded by zero rows on unused lines. Its row and column sums are bounded by $r$ and $\sigma^5$. The nonnegative symmetric matrix $B=RA^\top+AR^\top$ dominates the auxiliary adjacency. Replace $A$ by its constant mean matrix to get $P$ of rank at most two. The identity $AA^\top=qI+\mathbf1\mathbf1^\top$ gives
$$
 \|B-P\|\le2\sqrt{qr\sigma^5},\qquad
 \|P\|\le 2(q+1)\sqrt{r\sigma^5}.
$$
Also $\operatorname{tr}(B^2)=O(r^2q^3)$ by the entry bound $2r$ and the total sum. Hence $\operatorname{tr}(B^3)\le q^{3.5+o(1)}$ by bounding $\operatorname{tr}((B-P)B^2)$ by $\|B-P\|\operatorname{tr}(B^2)$ and $\operatorname{tr}(PB^2)$ by $2\|P\|\|B\|^2$.

Sample each group with probability $u/D$ where $u=q^\eta$. Relative to the expected sample size $Mu/D$, the expected number of auxiliary triangles is at most $q^{3.5+o(1)}u^2/(MD^2)=o(1)$, and that of exceptional edges is at most $q^{3-\delta/2}u/(MD)=o(1)$. The expected degree sum is at most $u$ times the expected sample size. Delete vertices of induced degree above $4u$ and one endpoint per triangle or exception. Some outcome leaves a triangle-free graph of order at least $Mu/(2D)$ and maximum degree at most $4u$.

Such a graph has an independent fraction $\gtrsim\log u/u$. Indeed, under the uniform independent-set law, condition outside a vertex's closed neighborhood. If $a$ neighbors are available, the conditional expectation of $4u$ times the vertex indicator plus the number of selected neighbors is $(4u+a2^{a-1})/(1+2^a)\gtrsim\log u$, splitting at $a=(\log_2 u)/2$. Sum over vertices. This proves the selection claim.

**Across intervals.** Process intervals in increasing $i$. Keep lists of $M_h$ groups in each remaining interval $h$ whose points avoid the labels selected so far and which have no exceptions to previously selected groups. Maintain $M_h\ge q^{2-\rho}$.

For each $h\ge i$, assign each point weight equal to its multiplicity in that list, with total $r_hM_h$ and maximum $\sigma^5$. Reject as choices at $i$ labels with point-weight sum above $2r_hM_h/q$. By the incidence identity the sum of squared deviations from the mean is at most $q\sigma^5r_hM_h$, hence at most $O(q^3\sigma^5/(r_hM_h))$ choices fail. Also reject any candidate group at $i$ meeting more than $r_h M_h/q$ groups of list $h$ by exceptions. At most $2q^{4-\delta/2}/(r_hM_h)$ fail. Together over all $h$ these remove $o(M_i)$ choices.

For $h=i$ the first test bounds the directed incidence count into each remaining label. Thus the auxiliary average degree is at most $4r_iM_i/q$ and the preceding selection applies to $M=(1-o(1))M_i$. Take $k=\lfloor\gamma q\sigma/r_i\rfloor$ eligible groups with no mutual conflict, for a sufficiently small constant $\gamma>0$ depending on $\delta$. Keep each independently with probability $1/2$. With high probability at least $k/3$ survive. For $h>i$ each choice spoils at most $3r_h M_h/q$ earlier groups. Thus by convexity of $2^{-x}$ the expected surviving list has size at least $M_h\exp(-3\gamma\sigma r_h/r_i)$. Its variance is at most $k(3r_hM_h/q)^2$ by the bounded difference variance bound (expose one coin at a time and sum squared martingale increments). For $6\gamma<\rho/2$, Chebyshev ensures that all lists retain at least half their expected lower bounds simultaneously. Since $\sum_{i<h}r_h/r_i<1$, each list remains of size at least its initial size times $2^{-m}\exp(-3\gamma\sigma)\ge q^{-\rho/2}$ times that initial size for large $q$.

Within one interval no selected groups have cross incidences or exceptions. Between intervals the earlier point avoids the later label, and every nonforward edge over the gap was exceptional. The selected union is independent and each interval contributes $\gtrsim_\delta q\sigma$ positions. This proves (1) under condition 1 and the more flexible middle-half assertion.

## 2. Witnesses for added edges

Write $D=E(G)\setminus E(J)$. An exceptional edge $xy$, $x<y$, together with an old edge $uw$ in its old common neighborhood gives a witness. At least one of $uw,xu,xw,yu,yw$ lies in $D$. Throughout the rest of the proof $\lesssim_*$ suppresses a fixed power of $\sigma$, and $\gtrsim_*$ has the reverse meaning. We can assume $\alpha(J)<q\sigma Y$. Then $\Delta(J)\le R(3,\lceil q\sigma Y\rceil)\lesssim_* q^2$ by the elementary Ramsey recursion in each neighborhood.

Here are the uniform random-list estimates used below. They hold before choosing $J$. A requirement with uniform flag probability $O(q^{-j})$, $j=1,2,3$, occurs $\lesssim_* q^{3-j}$ times simultaneously over polynomially many fixed choices, by binomial upper tails. In particular:

* Fixing a point or a plane costs $O(q^{-3})$. Requiring a point on a prescribed line costs $O(q^{-2})$, as does requiring a plane to contain a prescribed line.
* Requiring the point in a fixed plane and the flag plane through a fixed point costs $O(q^{-2})$, including the possible coincident point. Requiring the point on a fixed line and the plane through a fixed point off that line costs $O(q^{-3})$. The dual bound holds as well.
* In a block of length $\gtrsim n/Y$, an event of probability $\gtrsim q^{-2}$ occurs $\gtrsim_* q$ times with high probability simultaneously over polynomially many choices. We use only deterministic blocks or blocks determined by the pair of indices, and condition on endpoint flags.

These estimates follow by choosing the point first, then a uniform plane through it, or in dual order. There are $q^2+q+1$ planes through one point and $q+1$ through a given line.

### Neither incidence

Take $u$ in the first quarter and $w$ in the last quarter, so $u<x<y<w$. Write $X=a_x$, $P=H_x$, $Z=a_y$, $Q=H_y$, with $X\notin Q$ and $Z\notin P$. Then $P\cap Q$ and the line $XZ$ are skew. Choose $a_u=A\in P\cap Q$ and $H_u$ avoiding $X,Z$. There are $\gtrsim_* q$ such positions. A completing $w$ needs
$$
 H_w=\langle X,Z,A\rangle,\qquad a_w\notin P\cup Q\cup H_u.
$$
Here angle brackets denote projective span. The three forbidden traces on $H_w$ are lines, leaving a proportion $1-O(1/q)$ of its points. For fixed $u$ the probability is $\gtrsim q^{-3}$, and a given $w$ can serve at most $\lesssim_*1$ of the $u$'s because its plane meets $P\cap Q$ in just one point.

For clarity, expose the first block, then the last. Each trial in the last block has conditional probability $\gtrsim_* q^{-2}$ of completing at least one witness, by summing the probabilities and dividing by the multiplicity bound. Chernoff and a union bound give $\gtrsim_* q$ witnesses for every such pair. The upper bound on multiplicity holds for every possible flag of the last block, so the conditioning does not require a future event.

### Reverse only, separated in time

Here $X\notin Q$ and $Z\in P$. Use $x<u<w<y$ with $u,w$ from disjoint successive thirds of the open gap. First choose
$$
 A=a_u\in Q\setminus P,\qquad X\in H_u,\quad Z\notin H_u .
$$
This has probability $\gtrsim q^{-2}$ since $Z$ is off $XA$. Then require $H_w$ through $XA$ avoiding $Z$, and $a_w\in H_w\cap Q$ outside $P\cup H_u$. Exclude the single plane $H_u$ in choosing $H_w$. The trace line contains $A\notin P$ and meets $H_u$ just at $A$ since $X\notin Q$. Hence this completion has probability $\gtrsim q^{-3}$. A single $w$ can serve at most $\lesssim_*1$ first positions, since $a_u\in H_w\cap Q$ and $X\in H_u$ with $X$ off that line. The same two-block argument gives $\gtrsim_* q$ witnesses per pair.

A fixed deleted edge occurs in $\lesssim_* q$ reverse-only witnesses. For a deleted $uw$, the point $X$ lies on $H_u\cap H_w$, giving $\lesssim_* q$ choices of $x$. For each $x$, the plane $Q$ contains $a_u a_w$ and $Z\in P$. The line $a_u a_w$ is not in $P$, so there are $\lesssim_*1$ choices of $y$. For a deleted $xu$, the conditions $Z\in P$ and $A\in Q$ give $\lesssim_* q$ choices of $y$; the completion count for $w$ is at most $\lesssim_*1$ by the line and plane incidence bound. For a deleted $xw$ use $Z\in P$, $a_w\in Q$ and the preceding multiplicity bound for $u$. Reversing the order and interchanging points with planes covers $yu,yw$. Thus separated reverse-only additions in the middle half number $\lesssim_* |D|$.

## 3. Sharing of deletions for pairs with neither incidence

Let $F$ consist of all edges of $J$ in the middle half with neither incidence. Write $d_x$ for the degree in $F$. For every old edge $e$, let $b_e$ be the number of outer witnesses for pairs in $F$ using $e$ as one of the five old edges. We will show
$$
 \sum_e b_e^2 \lesssim_* q^2 |F|. \tag{2}
$$
Then $q|F|\lesssim_* \sum_{e\in D} b_e\le |D|^{1/2}(\sum b_e^2)^{1/2}$ implies $|F|\lesssim_* |D|$. This handles correlated choices of additions and deletions.

### Edges at an endpoint

Fix the middle endpoint $x$. Assign to each plane $Q$ weight $f_Q$ equal to the number of $F$-neighbors $y$ with $H_y=Q$. The sum is $d_x$ and $\sum f_Q^2\lesssim_* d_x$ by the multiplicity cap. For $u$ in the first quarter joined to $x$, the number of possible $y$ is at most $b(A)=\sum_{Q\ni A} f_Q$, $A=a_u$. Each gives $\lesssim_*1$ choices of $w$. The point-plane incidence matrix in dimension three has Gram matrix $q^2 I+(q+1)\mathbf1\mathbf1^\top$ by counting planes through one and two points. Therefore
$$
 \sum_A (b(A)-\overline b)^2\le q^2\sum_Q f_Q^2,\qquad
 \overline b=O(d_x/q).
$$
There are $\lesssim_* q^2$ possible $u$ with multiplicity per point $\lesssim_*1$. Their squared loads sum to $\lesssim_* q^2d_x+d_x^2\lesssim_* q^2 d_x$. Duality gives the same conclusion at $xw$. Sum over middle endpoints, including either ordering of $x,y$.

### The outer edge

Fix a possible middle flag $(X,P)$. A test is a point $A\in P\setminus\{X\}$ and a plane $H\ne P$ through $XA$. A flag $(Z,Q)$ with neither incidence passes when $A\in Q$ and $Z\in H$. There are $(q+1)q^2$ tests. Let $T_y$ be the zero-one column of tests passed by position $y$, setting the column to zero for flags with either incidence.

Choose coordinates $(v_1,v_2,s,z)$ with $P$ given by $z=0$ and $X=[0,0,1,0]$. Conditional on neither incidence, write
$$
 Z=[b_1,b_2,c,1],\qquad Q:\quad g\cdot v+s-(g\cdot b+c)z=0.
$$
Here $b,g$ are independent uniform elements of $\mathbb F_q^2$, and $c$ is uniform in the field, independently. Index the $q+1$ blocks by representatives $v$ of directions in $\mathbb F_q^2$. A test in the block specifies $A=[v,s,0]$ and $H$ with equation $v^\perp\cdot v'=h z$, where $v^\perp$ is any fixed nonzero linear form annihilating $v$. Exactly one test per block passes, at $(s,h)=(-g\cdot v,v^\perp\cdot b)$. Any two different blocks give independent uniform answers.

Subtract $q^{-2}$ in every entry of a nonzero column, leaving zero columns zero, and call the result $U_y$. Then $\|U_y\|^2\le q+1$ and $\|\mathbb E U_yU_y^\top\|\le q^{-2}$ by the block calculation. The columns are independent for a **fixed** flag $(X,P)$. Matrix Chernoff for the positive semidefinite summands gives, simultaneously for every possible flag,
$$
 \left\|\sum_y U_y U_y^\top\right\|\lesssim_* q .
$$
Indeed the mean norm is at most $n/q^2$, and threshold $q\sigma^5$ gives failure smaller than any inverse polynomial after the dimension prefactor. There are only $O(q^5)$ flags. Hence every subset of $d$ positions with neither incidence satisfies
$$
 \left\|\sum_{y\text{ in subset}}T_y\right\|^2
 \lesssim_* qd+d^2/q.
$$
This uses the squared operator norm for the centered column matrix and the constant part on $(q+1)q^2$ rows. For the $F$-neighbors of $x$ the right side is $\lesssim_* q d_x$.

For fixed $x$, each test $(A,H)$ occurs as $(a_u,H_w)$ at most $\lesssim_*1$ times. Thus for each old $uw$ the number of partners of $x$ in its witnesses is bounded by the corresponding test sum. For each $uw$ at most $\lesssim_*q$ middle positions $x$ are eligible, since $X\in H_w$ and $a_u\in H_x$. Cauchy–Schwarz over these $x$, then summation over $uw$, bounds the total squared load by $\lesssim_*q\sum_x qd_x$. Together with the endpoint bounds this proves (2).

Under condition 2, the number of exceptional edges in the middle half is now at most $q^{5-\epsilon/2}$ for large $q$ (reduce $\epsilon$ first if needed). Section 1 finishes the proof.

## Local checks

The finite geometry check verifies the centered test Gram identity at $q=2,3,5$. For one representative pair of each type it counts 72 outer and 108 intermediate witnesses at $q=3$, and 1800 and 2000 respectively at $q=5$, over the full possible flags. At $q=2$ the outer witness fails because three distinct lines through a point cover the plane. Only sufficiently large $q$ is asserted. These checks do not verify concentration or the asymptotic argument.

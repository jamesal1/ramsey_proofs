# Decoding the same vertex from two lists

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Mathematical draft · Factorial gap · [Simultaneous links](simultaneous-factorial-links.md) · [Infinite hierarchy](infinite-factorial-hierarchy.md)

**Result.** [Repeating the original clique samples](#repeating-the-clique-observation-on-each-side) forces approximate real rank asymptotic to the whole number of possible witnesses, recovering both logarithms for this enlarged experiment. For a single observation on each side with both endpoints fixed I give a sufficient overlap condition for the sharp rank and a compatible random incidence model attaining it at every fixed depth. The draft uses the linked stability results. The strict Ramsey improvement remains open.

Write $r$ for the typical number of possible witnesses and $d=m\log t$ for the typical size of one list. The table gives necessary real ranks even under vanishing total variation error.

| Observations | Rank lower bound | Reference |
|---|---:|---|
| One per side, both endpoints fixed | $(1-o(1))r/d^2$ | [Previous support test](simultaneous-factorial-links.md#arbitrary-complementary-clique-sizes) |
| One per side, one factorization across the second endpoint | $\omega(r/d^2)$ | [(12)](#sharing-a-single-factorization-across-the-second-endpoint) |
| One extra clique on just one side | $\omega(r/d^2)$ | [(11)](#one-additional-clique-on-each-side-already-gives-a-divergent-factor) |
| $O(\log t\log\log t)$ repetitions on just one side | $\omega(r/d)$ | [(14)](#repeating-on-just-one-side) |
| The same repetitions on both sides | $(1-o(1))r$ | [(2)](#repeating-the-clique-observation-on-each-side) |

## Normalization and proof flow

Fix $m\ge2$, set $L=\log t$, $q=L/t$, $p=mq$, $s_j=tq^{-j}/j!$ and suppose $G$ is $K_{m+2}$-free with $\alpha<t$, $n\sim s_m$. Use the [saturated link laws](uniform-links.md#statements). All limits are at fixed depth. Under saturation of all rows we may take the same tests in any fixed set of typical sublinks before increasing the depth.

Take $b=1$, $k=m$ in [(14)–(17)](simultaneous-factorial-links.md#arbitrary-complementary-clique-sizes). A uniform witness $x$ supplies two conditionally independent ordered $m$-cliques $A=(u,V)$ and $D=(y,Z)$ in $N(x)$. Given $u,y$, the set of possible witnesses is $X=N(u,y)$. With $P_A=N(A)$ write
$$
 S(V)=P_A\cap N(y),\qquad T(Z)=P_D\cap N(u).
$$
Both are subsets of $X$. Put
$$
 r=s_m p^2=\frac{m^2}{m!}\frac{t^{m-1}}{L^{m-2}},
 \qquad d=tp=mL.
$$
The three relevant numbers are
$$
 |X|\sim r,\qquad |S|,|T|\sim d,\qquad
 \delta_{m,m}=t^2/s_m=d^2/r.                                      \tag{1}
$$
The size assertions hold in probability. The product probability of a nonempty intersection of lists is at most $(1+o(1))\delta_{m,m}$. The support argument therefore requires rank $(1-o(1))r/d^2$, whereas the exact mixture has rank at most $|X|$. At four the comparison is $t/(2L^2)$ against $2t$.

1. Repeat the original clique observation independently on each side at the **same** witness and exposed endpoints. Lift separation in the triangle-free links to separation of whole clique supports, then compare a decoded law with a uniform diagonal matrix.
2. Return to the original observation and test concentration of its two families of lists. Project onto the nullspace of the compressed matrix of an approximating law. A second use of the rank bound controls rare large entries of this test.
3. Test the entire system on one symmetric array of faces, with a single label for each vertex in all the links. Locate precisely the missing graph restrictions.
4. For genuine graphs separate the cost of dense overlaps from the cost of rare large lists. Neither follows from a leading-order count.

Here and below a probability law within $o(1)$ in total variation can first be conditioned on successful draws, using the usual convention on exceptional empty links. Statements for typical $(u,y)$ also give lower bounds for mean rank. Indeed the exposed pair law is within $o(1)$ of the product of uniform vertices by the projection theorem. For any joint perturbation of vanishing total variation, the conditional errors averaged against the original exposed pair law are $o(1)$ by the triangle inequality. The product of parent clique endpoint marginals has the same typical pairs.

## Repeating the clique observation on each side

Keep $A,D,u,y,x$ as above. Write $B_{u,x}$ for the set of all ordered $(m-1)$-tuples $V$ such that $(u,V,x)$ is a clique. On the left draw $h$ more independent uniform members of $B_{u,x}$ and on the right $h$ of $B_{y,x}$, conditionally independently of everything else given $u,y,x$. These are exact repetitions of the original conditional samples. For
$$
 h=\lceil L\log(2L)\rceil
$$
the rank of the conditional joint law of the two augmented observations, even with an arbitrary $o(1)$ total variation perturbation, is at least
$$
 (1-o(1))r                                                         \tag{2}
$$
in probability over the exposed pair. Thus this bound also applies to nonnegative rank. The exact law has the matching upper bound.

**Witness marginal.** The law of $(x,u,y)$ differs by $o(1)$ in total variation from uniform on triples $x\sim u,x\sim y$. In a typical $N(x)$ the first vertex of a uniform ordered maximum clique is asymptotically uniform by completion ceilings. Replacing $x$'s uniform weight by its squared degree bias costs $o(1)$ by saturation and the degree cap. For uniform triples the exposed pair has density proportional to $|X|$, asymptotically constant in mean absolute error, and the conditional witness is exactly uniform on $X$. Also $(u,x)$ and $(y,x)$ are asymptotically uniform ordered edges. These comparisons occur **before** repeated sampling.

**Lifting separation.** Write $V=(W,v)$ with $|W|=m-2$ and let $J=G[N(u,W)]$. In the marginal experiment $(u,W,v,x)$ is within $o(1)$ of a uniform ordered maximum clique. This follows by biasing the original $x$ by the number of such cliques through it, using its matching mean and ceiling. Thus $J$ is typically a saturated triangle-free link and $x$ is asymptotically uniform there, as an endpoint of its uniform edge. By [separation of full neighborhoods](paired-reconstruction.md#separation-of-full-neighborhoods), except with probability $o(1)$ we have $d_J(x)\ge t/2$ and
$$
 |N_J(x)\triangle N_J(j)|> 16t/L
 \qquad\text{for every } j\in J\setminus\{x\}.
$$
For typical $(u,x)$, good prefixes $W$ account for $1-o(1)$ of the members of $B_{u,x}$, by averaging. Each accounts for at most $t$ members. For any competitor $j\ne x$, the fibers over $W$ in $B_{u,x},B_{u,j}$ differ in at least $16t/L$ points for every such prefix. If $j\notin J$, its fiber is empty. Summing over disjoint fibers proves simultaneously
$$
 |B_{u,x}\triangle B_{u,j}|\ge (16-o(1))|B_{u,x}|/L
 \quad(j\ne x).
$$
The conclusion needs no rate on the exceptional fraction of prefixes.

**Decoding.** Inspect just the at most $2d$ candidates in $S$ on the usual good event. Among the candidates compatible with every repetition choose one minimizing $|B_{u,j}|$, breaking ties by a fixed order. A competitor of no greater support size misses at least $4|B_{u,x}|/L$ members of $B_{u,x}$, by subtracting the two exclusive sizes. Its survival probability is at most $\exp(-4h/L)$. The union bound is $o(1)$. The right decoder works with $T$ in the same way. There is no product of $h$ approximation errors. The two decoders agree on the actual $x$ with probability $1-o(1)$.

**Rank after decoding.** Given $u,y$, separate decoding amounts to matrix multiplication on either side and cannot increase rank. For typical pairs the decoded law is within $o(1)$ in total variation of the uniform diagonal on $X$. For a matrix within entrywise $\ell^1$ distance $\epsilon$ of that diagonal, project onto the orthogonal complement of its column space within $\mathbb R^X$, after restricting to $X\times X$. The trace against the projection vanishes, each projection entry has absolute value at most one, and its trace against the diagonal is the codimension divided by $|X|$. The rank is at least $(1-\epsilon)|X|$. This proves (2).

At any fixed number of links the same proof with a union bound identifies the witness in all of them whenever each marginal experiment is the one just analyzed. It does not charge its identity anew for every link. An exact simulator can always store the one actual vertex and reuse it. Also, replacing a single joint law by a close low-rank law need not give a simulator accurate over a growing sequence of probes.

## One pair of observations

Here is a sufficient condition involving only the incidence of two labels in one list. It allows an $o(1)$ exceptional mass. It is **not** known to hold in the Ramsey graphs.

Consider a probability law $P$ on two observations with lists $S,T$ in a common alphabet of size $R\sim r$. Let $\sigma,\tau$ be reference measures for the two observations, within $o(1)$ in total variation of the respective marginals. Assume both conditions below.

* $P$ has real rank at most $R$. It comes with a random $x$ asymptotically uniform in total variation on the alphabet, belonging to both lists with probability $1-o(1)$.
* The lists have size at most $2d$ except with probability $o(1)$. On each side one can delete entries of the lists, with the probability of deleting the true $x$ being $o(1)$, so that the retained lists satisfy
$$
 \max_{i\ne j}\Pr_\sigma(i,j\in S)+
 \max_{i\ne j}\Pr_\tau(i,j\in T)
       =o\!\left(\frac{d^{-6}}{R}\right).                            \tag{3}
$$
One may first empty any lists larger than $2d$. The power six is a sufficient margin.

Then every probability matrix $Q$ with $\|Q-P\|_1=o(1)$ in entrywise norm has real rank at least $(1-o(1))R$.

### Bounding a nullspace test using two matches

Assume $\operatorname{rank}Q\le R$. Remove rows whose marginal in either $P$ or $Q$ exceeds twice its reference mass, and remove analogous columns, from both matrices. The lost mass in each is $o(1)$ by the marginal approximations. Write $P',Q'$ for the retained subprobabilities. For $W=P'$ or $Q'$ and any event $F$ we have
$$
 W(F)\le 2\sqrt{R(\sigma\otimes\tau)(F)} .                          \tag{4}
$$
Indeed scaling entry $W_{vz}$ by $1/\sqrt{\sigma_v\tau_z}$ on the positive reference supports gives operator norm at most two. This follows by Cauchy with weights $W_{vz}$ and the marginal caps. The squared Frobenius norm is at most $4R$, proving (4) by another Cauchy inequality.

Let $A,B$ now denote the two zero-one incidence matrices of the retained lists, with labels indexing columns. Write $a_v,b_z$ for the corresponding rows treated as column vectors. Let $\Pi$ project orthogonally onto the orthogonal complement of the column space of $A^\top Q' B$. Then
$$
 \sum_{v,z} Q'_{vz}\, a_v^\top\Pi b_z=0 .
$$
Each row and column of $\Pi$ has squared norm at most one. Fix $\delta>0$. Keep entries of magnitude above $\delta/d^2$ and all diagonal entries, replacing omitted entries by zero. This changes the test pointwise by at most $4\delta$. Assign weight one to each diagonal position and weight $|\Pi_{ij}|$ to each retained off-diagonal position. Every row or column has total weight at most $D_*=1+d^2/\delta$ by the squared norm bound.

For the positions in $S\times T$, let $B_*$ be the sum of products of the weights of two distinct positions, counting ordered pairs. Then
$$
 \mathbb E_{\sigma\otimes\tau} B_*
 \le 2(2dD_*)^2\cdot o(d^{-6}/R)=o_\delta(1/R).
$$
For two positions with distinct right endpoints, condition on the left list and apply (3) with total pair weight at most $(2dD_*)^2$. Reverse the sides for positions with distinct left endpoints. This includes two positions sharing one endpoint.

Keep only one position of maximum weight in the truncated test, with a fixed tie rule, and return zero if no weight is present. The sum of the remaining weights is at most $\sqrt{B_*}$. Indeed if the total is $s$ and the maximum $b$, then $B_*\ge s^2-bs\ge(s-b)^2$. By the same Frobenius estimate as in (4), the expected error from this step under either subprobability is at most $2\sqrt{R\mathbb E_{\sigma\otimes\tau}B_*}=o_\delta(1)$. The resulting test is bounded by one. Under $P'$ its selected position is $(x,x)$ with probability $1-o(1)$, since a tie with another weight one would give $B_*\ge2$. Thus
$$
 0=\sum Q'_{vz}\,a_v^\top\Pi b_z
   =\operatorname{tr}(\Pi)/R+O(\delta)+o_\delta(1).
$$
Send $\delta$ to zero. The codimension is $o(R)$, proving the assertion. Testing the unbounded list product directly against total variation would have required an unjustified rate for that error.

For (1), take $\sigma,\tau$ to be the parent clique laws conditional on $u,y$ respectively. The necessary marginal comparisons are the [one-clique plus one-vertex projections](simultaneous-factorial-links.md#arbitrary-complementary-clique-sizes). Conditional on typical $u,y$ the other hypotheses besides (3) were checked above.

### A weaker test with a divergent gain

If one can prove for every fixed $\epsilon>0$ that
$$
 \mathbb E_\sigma \#\{(i,j)\in S^2:i\ne j,\
             \Pr_\sigma(i,j\in S)>\epsilon/R\}=o(d^2)               \tag{5}
$$
on lists truncated at $2d$, and likewise on the other side, then the required rank is $\omega(R/d^2)$. This statement assumes the same hypotheses as before except for (3), with the additional bounds $\max_i\Pr_\sigma(i\in S),\max_i\Pr_\tau(i\in T)=O(d/R)$. For (1) the latter follow by fixing $u,i$ and bounding the number of completing cliques by the clique ceilings. The ratio to the number of parent cliques starting at a typical $u$ is at most $(1+o(1))t/s_{m-1}\sim d/r$.

To prove this test, choose $\epsilon\downarrow0$ sufficiently slowly for (5). In the Gram $G=\mathbb E_\sigma a_v a_v^\top$ remove labels with off-diagonal row sum on entries above $\epsilon/R$ greater than $\eta d^2/R$. By (5) this costs $o(R)$ labels for $\eta\downarrow0$ sufficiently slowly. Remove the union of the exceptional label sets on both sides. The true witness is retained with probability $1-o(1)$. Use the same marginal trimming and write $J$ for the orthogonal projection **onto** the column space of $A^\top Q'B$ with these reduced lists. If the rank were $h=O(R/d^2)$ along a subsequence,
$$
 \operatorname{tr}(JG)
 \le h\big(O(d/R)+\eta d^2/R\big)
      +\sqrt h\big((\epsilon/R)\,4d^2\big)^{1/2}
 =o(1).
$$
Indeed the diagonal and the large entries have the displayed bound on their absolute row sums, and the sum of all Gram entries is at most $4d^2$. The same calculation holds on the right. The $Q'$ expectation of $a_v^\top J b_z$ is therefore $o(1)$ by the marginal caps and Cauchy. But this expectation is exactly the $Q'$ expectation of $|S\cap T|$, since $J A^\top Q' B=A^\top Q' B$. The latter is at least $1-o(1)$ by the common witness and total variation, a contradiction.


## A consistent model reaching the full rank in a single observation

There is a relaxation in which the same actual vertices serve as labels at all endpoints. The structure is a simplicial complex, a family of faces closed under taking subsets. In a graph's clique complex every set with all its pairs present is a face. The following construction drops that requirement, often called the flag condition. It also drops $\alpha<t$.

Take $\lfloor s_m\rfloor$ vertices. Retain every vertex. Independently mark each pair with probability $mq$, and each $j$-set for $3\le j\le m+1$ with probability $c_{m,j}$ from [the bounded intensity rule](infinite-factorial-hierarchy.md#a-positive-model-for-the-bounded-observations). Retain a face when it and every subset of size at least two are marked. No sets of size $m+2$ or larger are retained. The constants are valid probabilities. Indeed with $\Delta f(m)=f(m-1)-f(m)$ the recursion gives
$$
 \log c_{m,j}=\Delta^{j-2}\log m,\qquad 3\le j\le m+1 .
$$
A difference of order $a$ on the right is $(-1)^a$ times the integral of the $a$th derivative of $\log$ over the unit $a$-cube with argument $m-\sum_i z_i$, hence strictly negative for $a\ge1$. The cutoff supplies zero at the next rank.

Given the vertex set of the link of a fixed vertex, its complex follows the preceding-row marking rule on that set. For every subset within it, the mark and the mark enlarged by the fixed vertex are combined by multiplication. They use disjoint coins across subsets, and the recursion gives exactly the new probabilities. In particular an $\ell$-face extends to a given fresh vertex with probability $(m)_\ell q^\ell$ for $1\le\ell\le m$, using falling factorials. The events at different fresh vertices are independent conditional on the face. The vertex set of a face link is understood in this sense throughout the model. For example $P_A$ consists of those $x$ for which $A\cup\{x\}$ is retained.

With probability tending to one the following assertions hold in one sampled complex.

* Every $\ell$-face, $1\le\ell\le m$, has $(1+o(1))s_{m-\ell}$ extensions. The smallest mean is asymptotic to $t$, so a binomial deviation bound and union over polynomially many faces suffice. Thus all face counts and the uniformity of marginals needed in (1) follow by successive extension, with uniform relative errors.
* Every pair of distinct vertices has $(1+o(1))r$ common neighbors in the pair graph. More generally any $\ell$ distinct vertices, $1\le\ell\le m+1$, have at most $C_m n p^\ell$ common neighbors there. The last mean is of order $L$, so a sufficiently large fixed upper-tail multiplier covers even that union bound.
* For a uniform $m$-face $A$ and independent vertex $y$, $|P_A\cap N(y)|/d\to1$ in mean absolute error. For a specified potential $A$ and $y\notin A$, conditional on $A$ being retained the count is binomial with mean $(1+o(1))d$ by independent fresh extensions and pair marks to $y$. The expected absolute error normalized by $d$ is $o(1)$. Sum this estimate over potential incidences, use Markov and the first bullet's concentration of the face count. The at most $m$ choices $y\in A$ per face cost $O_m(t/(nd))=o(1)$. This proves the assertion in probability over the complex, so deterministic tolerances tending slowly to zero can be used.

Choose $x$ uniformly, then two independent uniform ordered $m$-faces in its link. As in (1) the joint law of $x,u,y$ is asymptotically uniform over the incident triples. The marginal $(A,y)$ differs by $o(1)$ from the product law of $A,y$. To see this directly, the counts of choices at $x$ in the first bullet allow replacing the experiment on $(x,A,y)$ by a uniform incidence with $x\in P_A\cap N(y)$. Its marginal is tilted by the list length, so the third bullet applies. The same holds for $(D,u)$. The resulting lists are genuine subsets of the same $X$, and the matching $x$ is a vertex of the complex. The product probability bound of (1) follows by counting common witnesses.

For distinct labels $i,j\in X$, with $u\ne y$, every remaining position of $A$ must be adjacent in the pair graph to $u,i,j$ and to all previous positions of $V$. By the second bullet the number of such $V$ is at most
$$
 C_m^{m-1}\prod_{\ell=3}^{m+1} n p^\ell .
$$
The number extending $u,i$ alone to an $(m+1)$-face is asymptotic to $\prod_{\ell=2}^m s_{m-\ell}$, comparable up to fixed factors to $\prod_{\ell=2}^m n p^\ell$. The first bound is at most $O_m(q^{m-1})$ times the second. Thus
$$
 \Pr_\sigma(i,j\in S)\le O_m(q^{m-1}d/r)=o(d^{-20}/r)
$$
uniformly in the labels, and similarly on the other side. This proves (3), and hence rank $(1-o(1))r$ even with $o(1)$ total variation error. All the same tests hold in typical links of any fixed row at least two, by conditioning on their orders and using the preceding-row model. The vertices are never relabeled between observations. This addresses simultaneous consistency of the face experiments. An edge pattern alone in the pair graph does not obey the higher face probabilities.

**Where Ramsey graphs differ.** The pair graph already contains many missing triangle faces. More directly, for a typical $m$-face the pair graph on its $\sim t$ extensions has independent edges of probability $p$ conditional on the extensions, since edges among fresh vertices were never inspected. With high probability this terminal set has edges, whereas in a $K_{m+2}$-free graph it is independent. Averaging over specified faces and using face count concentration justifies the same claim for a uniform retained face. The pair graph also has an independent $t$-set with high probability. Indeed in the normalized second moment of their number, two uniform $t$-sets overlapping in $\ell$ vertices contribute the probability of that overlap times $(1-p)^{-\binom\ell2}$. For $\ell\ge2$ this is bounded by
$$
 \left[\frac{e t^2}{n\ell}\exp\{(1+o(1))p\ell/2\}\right]^\ell .
$$
The bracket is at most $t^{1-3m/4+o(1)}$ for $\ell\le t/2$ and $t^{-m/2+o(1)}$ otherwise. Both sums vanish, proving the claim for $m\ge2$.


## The overlap test in a Ramsey graph

A genuine restriction on the obstruction to (5) comes from looking at the **same** two labels in the parent and in the link. Write $D_0=s_{m-1}$, and, for typical $u$, put
$$
 \rho_u(i,j)=
 \Pr_{A\text{ uniform starting at }u}\{i,j\in P_A\},\qquad i,j\in N(u).
$$
For $i,j\in X$, this is the same as their untruncated joint inclusion probability under $\sigma$. Write $c(i,j)=|N(i,j)|$, allowing $i=j$. Consider the experiment with a uniform parent $m$-clique $A=(u,V)$ and an independent uniform $y$. Empty $S$ if its order exceeds $2d$. Sum over ordered pairs in $S^2$ and normalize by $d^2$, giving a measure of total mass tending to one in expectation. The following estimates concern this measure averaged over $A,y$.

### Two tilts

For labels sampled independently and uniformly in $P_A$, the marginal $(u,i,j)$ is within $o(1)$ in total variation of a uniform $u$ with two independent uniform vertices in $N(u)$. This is [terminal pair incidence](simultaneous-factorial-links.md#two-vertices-from-a-terminal-independent-set) in the saturated link of $u$. Thus, with probability $1-o(1)$,
$$
 \rho_u(i,j)\le d^{-20}/(2r).                                     \tag{6}
$$
Indeed the mean under two uniform vertices in $N(u)$ is at most $t^2/|N(u)|^2$, and $r d^{20}t^2/D_0^2=o(1)$. Their parent pair is also asymptotically uniform by terminal pair incidence in the parent, so $c(i,j)\sim r$ in probability under the page sampling law.

For untruncated $S$, summing over $y$ gives the exact identity, for any property $F(A,i,j)$ fixed before $y$,
$$
 \frac1{d^2}\mathbb E_{A,y}\sum_{i,j\in S}\mathbf1_F
 =
 \mathbb E_{A;\ i,j\in P_A}
 \left[\frac{|P_A|^2}{t^2}\frac{c(i,j)}{np^2}\mathbf1_F\right].       \tag{7}
$$
The right side uses independent uniform pages conditional on $A$, and a zero contribution on empty sets. The truncation only decreases the left side. Consequently (6) can fail on only $o(1)$ of the list-pair mass where $c(i,j)\le K r$, for any fixed $K$. The extra factor $c(i,j)/(np^2)$ is important. Convergence in probability of that factor under page sampling does not establish an upper bound on its mean.

In particular, either of the following additional hypotheses would prove (5) in probability over $u,y$, and thus the divergent improvement of the rank bound.

* The **untruncated** list satisfies $\mathbb E_{A,y}|S|^2\sim d^2$.
* The variables $c(i,j)/r$ are uniformly integrable under two independent pages of a uniform $P_A$.

For the first assertion use (7) with $F$ unrestricted. The nonnegative density on the right converges to one in probability and its mean tends to one, so it converges in mean absolute error. For the second assertion use $|P_A|\le t$ and take $K$ large in the tail. Apply the same reasoning to the other side. All transfers to typical endpoint pairs are by Markov on the truncated quantity. The [endpoint moment bounds](accumulated-incompatibility.md#one-further-moment-with-a-logarithmic-loss) concern independent vertices. Here the pair is already tilted by the number of its common terminal cliques before the codegree tilt.

### Excluding fixed fractional overlaps without a second moment

There is an unconditional upper restriction on the other end of this failure mode. In the truncated list-pair measure, for every fixed $\epsilon>0$,
$$
 \Pr\{c(i,j)>\epsilon D_0\}=o(1),\qquad
 \Pr\{\rho_u(i,j)>\epsilon t/D_0\}=o(1).                           \tag{8}
$$
The notation denotes the averaged mass just defined. No rate in $\epsilon$ is asserted.

To prove this, assign arbitrary vectors $w_i=w_{A,i}$ of norm at most one to the independent page set $P_A$, before $y$ is sampled. The [uniform independent-set contact bound](uniform-links.md#statements) gives
$$
 \mathbb E_y\mathbf1_{\{|S|\le2d\}}
 \left\|\frac1d\sum_{i\in S}w_i-
           \frac1t\sum_{i\in P_A}w_i\right\|^2=o(1),                \tag{9}
$$
where $S$ inside the indicator is the original list. For scalar weights in $[-1,1]$ the absolute first moment follows by integration over positive and negative level sets, and the truncated error is bounded by three. For vectors, use a standard Gaussian $g$ on their span. Clip $\langle g,w_i\rangle$ to $[-M,M]$ for fixed $M$ and divide by $M$ to apply the scalar result. Before division, the expected squared clipping error of each coordinate is at most $\mathbb E[Z^2\mathbf1_{|Z|>M}]$ for a standard normal $Z$. Cauchy bounds the expected squared error in the difference of sums by nine times this number, since the absolute coefficients sum to at most three. Send $t$ to infinity, then $M$ to infinity. The unclipped squared projection has expectation exactly the squared norm. All estimates are uniform in $A$ and dimension.

Use $w_i$ equal to the neighborhood indicator of $i$ divided by $\sqrt{2D_0}$. Its Gram entries are $c(i,j)/(2D_0)$. The squared norm of the page average tends to zero in mean by parent terminal pair incidence and the degree cap. Indeed $c(i,j)/D_0=o(1)$ in probability under independent parent draws and the ratio is bounded. For the second assertion use functions of the uniform clique $A'$ starting at $u$, namely
$$
 w_i(A')=\mathbf1_{i\in P_{A'}}/\sqrt{2t/D_0}.
$$
For typical $u$ these have norm at most one in the corresponding $L^2$ space by the completion ceiling. Their pairwise inner products are $\rho_u(i,j)D_0/(2t)$. The same page-average argument works by (6), ignoring the vanishing fraction of exceptional $u$. Both Grams have nonnegative entries. Applying (9) and Markov gives (8).

Hence failure of the averaged test (5) requires positive mass of distinct pairs with both
$$
 c(i,j)/r\to\infty,\quad c(i,j)/D_0\to0,\qquad
 \epsilon/(2r)<\rho_u(i,j)=o(t/D_0),                                \tag{10}
$$
for some fixed $\epsilon>0$ and sufficiently slow rates in the limits. This follows by a diagonal choice of thresholds in (6)–(8). The first strict inequality on $\rho_u$ follows from failure for typical $R\sim r$ even if the list truncation lowered the pair probabilities. In particular the conditional probability of also seeing $j$ given $i$ on this side must reach order at least $1/d$ since $\rho_u(i,i)\le(1+o(1))d/r$. This isolates a range of overlaps left uncontrolled by the available contact and moment inputs.


### One additional clique on each side already gives a divergent factor

With exactly **two** independent observations on each side, conditional on the same $u,y,x$ as in (2), the required approximate real rank is
$$
 \omega(r/d^2)                                                     \tag{11}
$$
in probability. This uses (8) without either additional hypothesis for (5).

First, $(A,y,x)$ under the clique experiment is within $o(1)$ in total variation of a uniform $A$, an independent uniform $y$, and a uniform $x$ from $S$. Indeed the original law may be replaced by uniform incidences $x\in P_A\cap N(y)$. The degrees and numbers of $m$-cliques in $N(x)$ have asymptotically saturated ceilings, and the first coordinate of the second clique is asymptotically uniform in $N(x)$. The incidence marginal tilts the product law by $|S|$, harmless by mean absolute contact concentration. This argument uses only one power of the list order.

Write $V'$ for the second left observation. Given the original observation and $x=i$, any candidate $j\in S$ passes the new test with probability
$$
 \Pr(j\in S(V')\mid i,u,y)=\rho_u(i,j)/\rho_u(i,i).
$$
The denominator is asymptotic to $t/D_0$ in probability for the actual witness, by the clique completion ceilings and saturation on a typical edge $(u,i)$. On $d/2\le |S|\le2d$, the expected fraction of candidates with $\rho_u(i,j)>\epsilon t/D_0$ tends to zero by the just-proved law of $(A,y,x)$ and (8). The remaining candidates pass with probability at most $2\epsilon$ outside the exceptional denominator event. Sending $\epsilon$ to zero gives
$$
 |S(V)\cap S(V')|=o_{\mathbb P}(d).
$$
The same holds on the right.

For detail on the rank deduction, take $\eta\downarrow0$ slowly so both new lists have size at most $\eta d$ with high probability. Use $k=\sqrt\eta\,d$, increasing $\eta$ if necessary to have $k\to\infty$. For typical $u,y$ discard all labels whose prior conditional witness probability exceeds $2/r$. This costs $o(1)$ mass by the witness marginal. On either side discard the whole observation if its new list exceeds $\eta d$, then discard labels of posterior probability given that side and $u,y$ below $1/k$. The latter costs at most $\eta d/k$ mass on each retained observation. For each surviving label, the probability that a given side lists it is at most $2k/r$ by averaging its posterior. Since each list has size at most $k$, the product of the actual one-sided marginals gives probability at most $2k^2/r$ to any shared label. The true law gives this event probability $1-o(1)$. Applying (4) to a marginally trimmed approximation with its rank in place of $R$ proves (11), since $k=o(d)$.

The same argument with **one** extra clique on just one side gives a divergent factor as well. Use the original other list of size at most $2d$ on its good event. Under the product law the match probability is at most $4dk/r=o(d^2/r)$, by testing these labels against the side with a new observation.


## Sharing a single factorization across the second endpoint

There is a one-trial gain for **simultaneous** rank, where the right endpoint varies inside the matrix. For an $o(1)$ total variation approximation $Q$ to the original law, one has
$$
 \boxed{\displaystyle
 \operatorname{rank}[Q(u,V,y,Z)]_{V,\,(y,Z)}
       =\omega(r/d^2)
 \quad\text{in probability over }u.}                              \tag{12}
$$
Thus a common left factor at $u$ cannot serve all $y$ with only $O(r/d^2)$ columns, even with unrestricted signed right factors. The full matrix indexed by $A,D$ also has rank $\omega(n/t^2)$, since $r/d^2=n(1+o(1))/t^2$. The exact host has up to $D_0$ possible labels after fixing just $u$, so this gain alone leaves a larger gap to the host. In particular (12) does not apply separately to every column block with $y$ fixed.

**Proof.** Fix a typical $u$ and normalize its matrix to a conditional law. The alphabet is now $N(u)$ of order $R_0\sim D_0$. The posterior possibilities on the left are $P_A$ and on the right $P_D\cap N(u)$. Use the uniform clique law starting at $u$ as the left reference $\sigma$, and a uniform parent $D$ as the right reference $\tau$. The marginal comparisons follow from the original projections. The right list has size at most $2d$ with high probability, and the left list always has size at most $t$. The conditional true witness is asymptotically uniform in $N(u)$. For these statements one can take typical $u$ by averaging. Trim excessive rows and columns as for (4), and empty excessive right lists.

Write $A_0,B_0$ for the resulting incidence matrices. To avoid dependence between a projection and a later deletion of labels, start with the orthogonal projection $J$ onto the column space of $A_0^\top Q' B_0$, where $Q'$ denotes the marginally trimmed conditional law. Suppose on a subsequence its original rank is at most $C R_0/(td)$ for a fixed $C$. Fix $M>10C$, and let $E$ be the diagonal mask retaining only $i$ with $J_{ii}\le M/(td)$. The complement has at most $C R_0/M$ labels, so
$$
 \operatorname{tr}(E A_0^\top Q' B_0)\ge1-C/M-o(1).
$$
Directly replacing both list matrices by their masks before projecting could change the leverages. Instead use the identity
$$
 \operatorname{tr}(E A_0^\top Q' B_0)
 =\operatorname{tr}(E J A_0^\top Q' B_0).
$$
This masks only the right vector. For every retained right observation with incidence vector $b$,
$$
 \|J E b\|\le 2d\sqrt{M/(td)}=2\sqrt{Md/t}.
$$
It suffices to prove that the left incidence vector $a$ satisfies
$$
 \mathbb E_\sigma\|Ja\|=o(\sqrt{t/d}).                            \tag{13}
$$
Indeed $b^\top E J a=(J E b)^\top(Ja)$, and the left marginal of $Q'$ is at most twice $\sigma$. This would contradict the positive trace.

For (13) use a **separate** cutoff $K$ on the left. The contribution to the first moment from $J_{ii}>K/(td)$ is at most
$$
 \sum_{i:\,J_{ii}>K/(td)}\Pr_\sigma(i\in P_A)\sqrt{J_{ii}}
 \le O(t/R_0)\sqrt{td/K}\operatorname{tr}J
 =O_C(\sqrt{t/d}/\sqrt K).
$$
Here the maximum inclusion probability follows from the completion ceiling. Let $F$ be the diagonal mask on the other labels. For their contribution the terminal pair law in the link of $u$ gives
$$
 \sum_{i,j\in N(u)}
 \left|\frac{\mathbb E_\sigma a_i a_j}{t^2}-\frac1{R_0^2}\right|=o(1).
$$
The list sizes are asymptotic to $t$ in probability and at most $t$, so tilting the uniform page-pair law by their squared relative orders costs $o(1)$. If excessive rows were trimmed, take $a$ here from the original reference list on all rows, since only an upper bound on the $Q'$ expectation is required. Each entry of $FJF$ has magnitude at most $K/(td)$. Consequently
$$
 \mathbb E_\sigma\|JFa\|^2
 \le \frac{t^2}{R_0^2}\|JF\mathbf1\|^2+o_K(t/d)
 \le t^2/R_0+o_K(t/d)=o_K(t/d),
$$
since $td=o(R_0)$. Apply Cauchy, then send $K$ to infinity. This proves (13) and (12). In contrast, fixing $y$ first would replace the pair law in this calculation by the law with the extra tilt (7).


## Repeating on just one side

With the $h$ repetitions from (2) only on the right, the necessary approximate rank after fixing both endpoints is
$$
 \omega(r/d)                                                      \tag{14}
$$
in probability. Thus decoding a single side gains more than one logarithm over the support test.

Decode the right side as in (2). The resulting law is within $o(1)$ of the joint law of the original left observation and the actual witness. The rank cannot increase. For typical $u,y$, write $R=|X|\sim r$, let $A_0$ be the left list matrix with lists larger than $2d$ emptied, and use the parent reference $\sigma$ starting at $u$. The Gram $G=\mathbb E_\sigma aa^\top$ on labels satisfies
$$
 \|G\|_F^2=\mathbb E_\sigma\sum_{i,j\in S}G_{ij}=o(d^3/R).
$$
Indeed $G_{ij}\le\rho_u(i,j)\le(1+o(1))d/r$. For every fixed $\epsilon>0$, pairs with $\rho_u(i,j)>\epsilon d/r$ contribute $o(d^3/r)$ by (8), transferred to typical endpoints by averaging. The remaining pairs contribute at most $4\epsilon d^3/r$.

Suppose the decoded approximation has rank at most $C R/d$. Trim excessive rows as before, obtaining $Q'$ with left marginal at most $2\sigma$. Project by $J$ onto the column space of $A_0^\top Q'$ and let $E$ retain the labels with $J_{ii}\le M/d$, where $M>10C$ is fixed. As in (12),
$$
 1-C/M-o(1)\le\operatorname{tr}(E A_0^\top Q')
             =\operatorname{tr}(E J A_0^\top Q').
$$
The trace on the right averages $\langle J E e_i, Ja\rangle$ over the observation and decoded label $i$. Its magnitude is at most $\sqrt{M/d}\sqrt{2\operatorname{tr}(JG)}$. But
$$
 \operatorname{tr}(JG)\le\sqrt{C R/d}\,\|G\|_F=o(d),
$$
a contradiction. In particular the unaugmented single-side channel from the witness to one clique observation already has approximate rank $\omega(r/d)$ under the actual witness prior. The challenge is to maintain this rank when the witness on the other side is also hidden.

## Why a single pair can still be different

A fixed-endpoint example realizes the entire two-logarithm gap, including the agreement on one vertex. Along a sequence of primes $a\to\infty$ take $t=\lfloor\exp(a/m)\rfloor$, so $d\sim a$. Set $h=\lfloor r/a^2\rfloor$. Make $h$ disjoint copies of the affine plane $\mathbb F_a^2$ and take a uniform point as the witness. In each observation select independently a uniform slope among the $a+1$ directions and return the line of that slope through the point, including its copy index. The list consists of its $a$ points.

* Two observations identify the unique common point with probability $1-1/(a+1)$. This is true for any two of a fixed number of observations at once, by a union bound over their directions.
* Given distinct directions, the map taking the point to its two lines is a bijection onto the $a^2$ pairs of lines of those directions in its copy. Thus the joint law is within $1/(a+1)$ in total variation of picking the copy and taking two independent uniform lines there. This latter law has rank $h\sim r/d^2$, including nonnegative rank. Under fully independent marginal lines the chance of a common point is asymptotic to $1/h$.
* Given one specified point on a line, any other specified point has conditional inclusion probability at most $1/(a+1)$. Hence excluding fixed fractional overlaps as in (8) is compatible with the small approximate rank. With two observations **on each side** the separate decoders succeed with high probability, giving approximate rank $(1-o(1))ha^2$ by the diagonal argument.

The example is a list system at fixed endpoints. It does not supply the pair law of terminal pages in every higher link, or a graph. In particular it cannot be used to deduce sharpness of (12).

## Remaining targets

For the original conditional matrix, a useful next test is to prove (13) with $t$ replaced by $d$, alphabet $X$ in place of $N(u)$ and projection rank $O(r/d^2)$. The proof by a trace with a right mask would then give a divergent factor even after fixing both endpoints. By the same clipping argument it suffices to control centered bounded vector marks on $X$ that may be chosen **after** seeing $y$, under a uniform completing $A$ at $u$. Equation (9) permits marks on $P_A$ chosen before seeing $y$. It does not give this reversed assertion. Alternatively it suffices to rule out the intermediate overlaps in (10), or to prove (3) after deleting a negligible mass for the full two logarithms.

For the Ramsey coefficient a separate upper bound is essential. Even (2) only reaches the supply of the true vertex. One sufficient target is an $o(1)$ total variation factorization of the original law, common to all $y$, with $O(n/t^2)$ columns on a positive fraction of $u$. This contradicts (12). Another is to use the flag condition and the independence cap to compress the repeated experiment by a fixed fraction of $r$ while preserving joint accuracy throughout the repetitions. A compression of each one-trial law in isolation would not justify that step. The face model shows that incidence consistency and the numerical counts allow the full rank even before repetition. I have no such compression theorem for genuine graphs.

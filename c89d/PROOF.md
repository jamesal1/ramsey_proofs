# A lower bound for the Ramsey multiplicity of seven-cliques

@jamesal1 · 17 December 2026 · Draft for constant 89d · Prepared with OpenAI Codex

**Claim.** The limiting minimum fraction of monochromatic seven-sets satisfies

$$
c_7\ge \frac{2231}{100000000000}=2.231\cdot10^{-8}.
$$

This is a computer-assisted argument. The [replay instructions](README.md) distinguish the mathematical reductions, the integer and rational checks, and the [Lean proof](lean/Compression.lean) of the bound. Independent review is pending.

The idea is to count completions of an ordered edge in three ways. At a minimum over vertex masses, an individual member of a monochromatic clique has the original distribution. This lets us compare the three counts using the **same** clique and outsiders. The important extra information is which clique members two further outsiders miss in common, even after fixing the first two outsiders. We keep the same labelling for both measurements.

## 1. Finite model

Give each position an independent label with masses $p$ on a finite nonempty set. Given the labels, draw all edges independently using a symmetric matrix of red probabilities, including diagonal entries. Positions are distinct even if their labels agree. Write $R_k,B_k$ for the two clique probabilities, and $C=R_7+B_7$.

Fix the matrix and minimize $C$ over the compact simplex. It is a homogeneous polynomial of degree seven and is positive since all seven labels can coincide. If $C_i$ is the monochromatic probability with first label $i$, the derivative toward the point mass at $i$ is $7(C_i-C)$ by symmetry. Thus $C_i\ge C$, and $\sum p_i C_i=C$ implies $p_i C_i=p_i C$ for every $i$.

Use two experiments throughout.

* In the ordinary experiment sample an ordered pair $s,t$ and its actual colour $E$. Let $d$ be the probability a fresh position sees $s$ in $E$, $a$ the probability it sees both roots in $E$, and $h=d-a$. These probabilities condition on the two labels and their edge. Put $u=a/d$ when $d>0$, and zero otherwise. A subscript $st$ denotes this ordered choice.
* In the conditioned experiment take an ordered seven-tuple $Q$ conditioned to be monochromatic, with colour $T$. Let $x,x'$ be uniform distinct ordered members, and $y,z,w,r$ fresh independent positions with new edge trials. Write $e_{vw}$ for the indicator of colour $T$, $Z_v$ for the set of members hit by $v$ in colour $T$, $S_v=Q\setminus Z_v$, and $j_v=|Z_v|$. Abbreviate $j=j_y,k=j_z,l=j_w,i=e_{xy}$.

By the derivative argument, $x$ has the original label law. In particular $(x,y)$ and $(y,x)$, with their actual edge colours, each have the ordinary ordered-pair law. This assertion does **not** extend to $(x,x')$. Expectations below use the experiment of their arguments.

A bound uniform over finite matrices at these minima applies at every choice of masses. Conversely, use the adjacency matrix of an arbitrary colouring of $K_n$ with uniform masses and arbitrary diagonal. With probability at least $1-21/n$ the seven sampled labels are distinct, in which case the monochromatic probability is the fraction of monochromatic seven-sets. The difference is at most $21/n$. Taking minima and then the limit proves the claimed implication. For the reverse comparison, an iid sample of $n$ positions has expected monochromatic fraction $C$, so the limiting constant is also the infimum of the finite model.

## 2. Inputs and exact verification

Use the following inequalities in any normalized label law, naming either colour red.

$$
R_5+B_7\ge A=\frac{14554831}{10^{12}},\qquad
R_5+2B_7\ge B=\frac{26244875}{10^{12}},\qquad
R_6+B_6\ge D=\frac{8280981029}{250000000000000}.
$$

The first two use [Eriksson's factors](https://github.com/lluiseriksson/ramsey-k7-flag-cascade/tree/dc9778a20f79ed56660affa17f30a622a7f49683/certificates). The third uses [Pinho's round 3 factors](https://github.com/rpinho/math-certificates/tree/603b40c6fee0f0c8a5b6cfa2b07f6f96545fb857/c89c/round3). Here is a direct verification from those arrays.

On $n=7$ positions score a red clique on the first five plus price 1 or 2 for a blue clique on all seven. On $n=8$ score a monochromatic clique on the first six. For each block, require the indicated ordered root graph on the first $t$ positions, possibly after colour reversal. Split the other positions into two equal halves. A row assigns a number to the graph on the roots and one half, divided by $10^8$ for order seven or $10^{12}$ for order eight. Subtract the product of its values on the two halves when the root requirement holds. Given the root labels and root edges, both evaluations have the same law and are independent. Thus the expected subtraction is nonnegative. Any deterministic indexing of flags works if used identically on both halves.

Average over all $n!$ orders of each graph. The checker scans every bit mask, skipping only permutation images already checked. It constructs the two-half products by integer Gram matrices. The minimum corrected score minus the claimed bound has the following positive numerators.

| Input | Classes | Blocks | Denominator | Slack numerator |
|---|---:|---:|---:|---:|
| $A$ | 1,044 | 39 | $7!\,10^{16}$ | 9,857,280 |
| $B$ | 1,044 | 39 | $7!\,10^{16}$ | 49,079,520 |
| $D$ | 12,346 | 340 | $8!\,10^{24}$ | 80,652,135,479,055,120 |

The signed 128-bit accumulator suffices since the total absolute product sum is at most $40320\cdot340\cdot512\cdot10^{28}$ by the enforced row and entry limits, with at most $3\cdot40320\cdot10^{24}$ added. Exchangeability proves the inputs.

For nonnegative $X,Y$ put

$$
m(X,Y)=\min\{AY,(2A-B)X+(B-A)Y,BX\}.
$$

Then $XR_5+YB_7\ge m(X,Y)$. For $Y\le X$ use $Y$ times the first inequality. For $X\le Y\le2X$ combine them with weights $2X-Y,Y-X$. For $Y\ge2X$ use $X$ times the second. Also $R_6+t B_6\ge D\min(1,t)$ for $t\ge0$.

## 3. Three counts

When conditioning on a colour neighbourhood, independent retained vertices have the label law reweighted by their individual acceptance probabilities. Edges among them still use the given matrix. Zero masses contribute zero to the corresponding products.

### Mixed neighbourhood

For any bounded nonnegative $g(d,h)$ let

$$
B_g={\bf1}_{j=i=1}g(d_{xy},h_{xy})+{\bf1}_{j=0}g(d_{yx},h_{yx}).
$$

Six fresh vertices seeing $s$ in $E$ and $t$ in the other colour have probability at least $Dh^6$ of meeting these requirements and forming a monochromatic six-clique. If its colour is $E$, adjoining $s=x$ leaves $t=y$ hitting exactly $x$. Otherwise adjoining $t=x$ leaves $s=y$ missing all seven. These are reversible descriptions with a specified clique position. Weight by $g$ and integrate to get

$$
D\,\mathbb E[h^6g]\le C\,\mathbb E B_g. \tag{1}
$$

### Common neighbourhood

Use the exact decimals

$$
v=3.984334688014,\quad P=v(d+h-0.56)^2,\quad
(b_0,b_1)=(3.013409216036,2.985647161331),\quad
\beta(a)=b_0+(b_1-b_0)a .
$$

Define

$$
\begin{aligned}
W&=a^5 m(P,a^2\beta(a)),\quad L_t=e_{xt}(2-e_{x't})-0.56,\\
J&={\bf1}_{j=k=e_{yz}=0},\quad I=(1-e_{yw})(1-e_{zw}),\\
H&=vL_y L_z+J(b_0+(b_1-b_0)I).
\end{aligned}
$$

Inside the common $E$-neighbourhood the envelope bounds $W$ above by $a^5P R_5+a^7\beta(a) B_7$. The first term creates $Q$ with $s,t$ at $x,x'$. Conditional on the labelled clique, $L_y,L_z$ are independent with mean $d_{xx'}+h_{xx'}-0.56$. The second term creates an opposite clique with $s,t$ as $y,z$ satisfying $J=1$. On this event the conditional mean of $I$ is $a$ because $E$ is opposite to $T$. Thus

$$
\mathbb E W\le C\,\mathbb E H. \tag{2}
$$

### Nested neighbourhoods

Let $L=9/4$ and put

$$
\begin{aligned}
V&=a^6m(1,Lu)+Dh^6\min(1,L(1-u)),\\
O&={\bf1}_{j=0,e_{yz}=0,k>0}(7-k)/7,\\
\mathcal R&=j/7-{\bf1}_{j\ge2}j(7-j)/42+
 L\left({\bf1}_{j=0}-O(30-25(1-e_{yw}))/9\right).
\end{aligned}
$$

We claim

$$
\mathbb E V\le C\,\mathbb E\mathcal R. \tag{3}
$$

Fix an outer root $s$ and colour $E$ of degree $d$. Within its normalized $E$-neighbourhood call $E$ red. Take an inner root $t$, of relative red degree $u$, and let $N_R,N_B$ be its red and blue neighbourhoods there. The inputs give

$$
\begin{aligned}
u^6m(1,Lu)+(1-u)^6D\min(1,L(1-u))
&\le u^6R_5(N_R)+Lu^7B_7(N_R)\\
&\quad +(1-u)^6R_6(N_B)+L(1-u)^7B_6(N_B).
\end{aligned}
$$

Average over $t$, multiply by $d^7$, integrate $s$ and sum over the two colours. The restriction of $t$ to the neighbourhood costs one normalization factor $1/d$, leaving $d^6$ in the ordinary edge experiment. This gives $\mathbb E V$ on the left.

For the red terms inside the neighbourhood, count a red six-clique plus an extra vertex. The first term puts $t$ first in the clique and requires the extra vertex to hit $t$ in red. The other takes $t$ as the extra vertex missing all six in red. The omitted case misses the first member but hits some other member. After adjoining $s$ to the six, the extra vertex $y$ must hit $s$. Over the ordered choices of $s$ and the first of the six, the included fraction is $j/7-{\bf1}_{j\ge2}j(7-j)/42$.

For the blue terms count a blue seven-clique plus an extra vertex by the same two disjoint events, now with hits in blue. The outer root becomes $y$, missing all of $Q$ in its colour $T$. Before the omission the contribution is $LC\Pr(j=0)$. The extra $z$ is drawn in the opposite-colour neighbourhood of $y$, of mass $q$. There are eight inner draws and a factor $d^7$, so the omitted cost is $LC\,\mathbb E[O/q]$. Indeed $z$ must miss $y$ in colour $T$, miss the first member of $Q$ and hit another. Set this quotient to zero at $q=0$, where the event has probability zero. For $q>0$, $(5q-3)^2\ge0$ gives $1/q\ge(30-25q)/9$. Given the exposed data, $1-e_{yw}$ has mean $q$. Substituting this lower estimate for the omitted cost proves (3). In particular $\mathbb E\mathcal R,\mathbb E H,\mathbb E B_g$ are nonnegative.

## 4. The comparison

In the certificate, coefficient integers have denominator $10^{12}$. Indices, counts and the outsider field are unscaled. The weight $g$ and two moments $M_0,M_1$ are quartics in $d,h$, in increasing total degree and then increasing exponent of $h$. The four null coefficients are $\nu$. Set

$$
c=2.231,\qquad \kappa=0.273248658486,\qquad \tau=\kappa/c,\qquad
N=((1-d)s,(1-d)s^3,(1-d)s^5,h-1/4+s^2),\quad s=d-1/2 .
$$

Each component of $N$ has mean zero. Given the first label with red degree $p$, the realized degree is $p$ or $1-p$ with probabilities $p,1-p$. This gives the odd cancellations and $\mathbb E s^2=\mathbb E(p-1/2)^2$. Swapping the roots when their edge is blue turns the mixed event into a red edge from the first root to a fresh vertex and a blue edge from the second, irrespective of the root edge. Thus $\mathbb E h=\mathbb E p(1-p)$ by conditioning on the fresh label.

Expose $Q,x,y$ including their labels and trials. A fresh outsider $v$ reports $A_v=e_{xv}+2e_{yv}$ with conditional law $p=(p_0,p_1,p_2,p_3)$. Then

$$
X=(d_{xy},h_{xy})=(p_i+p_{i+2},p_{2-i}),\qquad
Y=(d_{yx},h_{yx})=(p_{2i}+p_{2i+1},p_{1+i}).
$$

The transition rows $T_{ji}$ use the 14 lexicographic cells $(j,i)$ with $i\in\{0,1\}$ and $0\le j-i\le6$. Within a row list $0\le a\le b\le3$ lexicographically and set $T_{ji}(a,b)=0$ when $a>b$. Thus $U_{ji}(p)=\sum_{a\le b} T_{ji}(a,b)p_a p_b$ is the conditional mean of $T_{ji}(A_z,A_w)$ with **no** factor of two. The local quartic allows four fresh reports after $y$. Only two reports are needed for $U$ and only four outsiders total for the graph score.

Use the following expressions, with $K$ the corrections in Section 5 and $S$ averaged over the permissible markings of the graph as described below.

$$
\begin{aligned}
F&=10^8(\tau V+D h^6g+W)-M_0-M_1-\nu\cdot N,\\
G_{ji}&=M_0(X)+M_1(Y)-c B_g-U_{ji}(p),\\
S_{\rm raw}&=T_{ji}(A_z,A_w)-\kappa\mathcal R-c H-K.
\end{aligned}
$$

Suppose $10^8 C\le c$. By (1)–(3), the ordered-pair marginal identities, $\mathbb E K\ge0$ and $\kappa=c\tau$,

$$
\mathbb E F+\mathbb E G_{ji}+\mathbb E S
\le (10^8 C-c)\mathbb E[\tau\mathcal R+B_g+H]-\mathbb E K\le0.
$$

The exact checks in Section 6 give $g\ge0$ and

$$
b_*=\frac{424661131694219687992019}{420000000000000000000000000},\qquad
F,G_{ji}\ge-49b_*/100,\qquad S\ge b_* .
$$

The sum of expectations is at least $b_*/50>0$, a contradiction. This proves the strict bound at each finite minimum, hence the stated weak bound in the limit.

## 5. Corrections and coefficient conventions

Add the following terms to $K$. Every row contributes separately. A product of the same score on two conditionally independent, identically distributed reports has nonnegative expectation. The conditioning always includes labels and trials on the exposed positions. In particular a product on $w,r$ after fixing $y,z$ does not use their connecting edge $wr$.

**Single reports.** For the scalar, centred and pivot-$q$ rows $f$ in the squares table, respectively add

$$
f_k f_l,\qquad
f_k f_l (|Z_z\cap Z_w|-kl/7),\qquad
{\bf1}_{j=q} f_{2k+e_{yz}} f_{2l+e_{yw}} .
$$

The centred term is the dot product of the two vectors with coordinates $f_{j_v}({\bf1}_{a\in Z_v}-j_v/7)$ for $a\in Q$. Condition on $Q$ for the first two and additionally on $y$ for the last.

**Two fixed outsiders.** Write $o_{ab}=|S_a\cap S_b|$ and $\lambda_v=e_{yv}+2e_{zv}$. Each indexed row supplies a table $f$ for its prefix. Add $f(w)f(r)$ when the prefix matches. Indices start at zero.

* The `two` table has prefix $16j+2k+e_{yz}$ and report index $4b(j_v)+\lambda_v$ for $b=(0,1,2,2,2,3,4,5)$.
* The `fine` table requires $j=k=5$, uses prefix $2o_{yz}+e_{yz}$, and index $4{\bf1}_{j_v=5}(1+3o_{yv}+o_{zv})+\lambda_v$.
* For the `joint` table require $j,k\in\{0,5,6\}$. Orient the prefix in increasing hit count, averaging both orders in a tie. The 20 possible tuples $(j,k,o_{yz},e_{yz})$ are in lexicographic order. In general the feasible overlaps are $\max(0,7-j-k)\le o_{yz}\le7-k$ for $j\le k$.

For the joint product order the clique positions in four consecutive parts

$$
S_y\cap S_z,\quad S_y\setminus S_z,\quad S_z\setminus S_y,\quad Q\setminus(S_y\cup S_z).
$$

Randomize uniformly within parts **once, before either report**. Rank the seven-bit miss masks of sizes $0,1,2,7$ in increasing integer order, with bit zero first, then append a sentinel for all other sizes. The 124 entries use index four times rank plus $\lambda_v$. Take the product with this common labelling, then average. Two report pairs have the same orbit precisely when the prefix, links, sentinel flags and sorted seven simultaneous membership rows agree, treating sentinel masks as empty for sorting. Indeed one can match identical rows by bijections within each part. Uniform permutations weight the distinct orbit elements equally by the stabilizer count. This explains the orbit average in the verifier. In particular two identical singleton misses and two different singleton misses within one part remain distinguishable.

**Split table.** Given $Q$, a pair of fresh outsiders reports its sorted hit counts, miss overlap and internal edge, in lexicographic order over the 140 feasible tuples. For each row indexed by zero take a product on disjoint pairs and average over the three pairings. These reports are independent given $Q$.

**Change of root.** The actual colours on $x$ and any fresh outsiders are exchangeable by Section 1. Encoding them as hits may complement the whole graph, which leaves the following rooted functions unchanged. Both tables have mean zero under a uniform change of root.

* On $x,y,z,w$ pair each of the three edges incident to the root with the opposite edge. Sort the three bit pairs, and take the smaller list under simultaneous complementation. For each unrooted type give each nonminimal rooted key its coefficient from the `sym` list, taken in global increasing key order. Set the minimal key's value so the sum over all four roots, with multiplicity, vanishes. Add this rooted value at $x$.
* On $x,y,z,w,r$ encode an edge $i<j$ at bit $\binom j2+i$. Put the root last and take the minimum integer over all remaining orders and both complements. Assign zero to the least rooted key of each unrooted type and use the `sym5` list in increasing order for the other keys. Add the value at $x$ minus the average over all five roots.

The `pair` table is empty. No further corrections are used.

## 6. Finite checking

**Graph comparison.** Sample eleven positions, then an independent uniform seven-set, and condition on that set being monochromatic. This gives the same law as the conditioned experiment after ordering the positions. Given the full graph the marked set is uniform among all its monochromatic seven-sets. Any two such sets share at least three positions, so their colours agree. Encode this colour as one. Average over all qualifying sets with multiplicity, all 24 outsider orders and the 42 ways to choose $x,x'$. The resulting value is $S$. These averages use no information about the latent label distribution.

The cover enumerates every sorted list of seven four-bit incidence rows and all six outsider edges, minimizing over the 24 outsider permutations. Each unseen canonical marking yields an eleven-position graph. Try all $\binom{11}7=330$ possible seven-sets and count each qualifying marking, including repeats of the same canonical key. This recovers the entire unmarked class since every isomorphism takes the marked set to some qualifying set. The traversal checks equality with the set of all canonical keys. There are 489,262 marked types, 396,944 unmarked classes and 560,511 qualifying markings summed over representatives. The minimum of the exact weighted averages is $b_*$ above.

For auditing the scaling in the code, the triple score sums over seven choices of $x$ and divides the ordered $x,x'$ sum by six. Summing over ordered triples of four outsiders supplies 24 terms. Under the common factor $7\cdot24$ a symmetric product on the two remaining outsiders has multiplier 14 per ordered prefix, doubled when only one orientation of an unequal joint prefix is retained. Each split pairing has multiplier 56. The integer scale in the algebra module clears denominators and the verifier checks divisibility when averaging integer Gram entries.

**Local comparison.** Homogenize $G_{ji}$ to degree four by multiplying a term of degree $m$ by $(\sum p_a)^{4-m}$. The Bernstein coefficient for a multiset of four directions is the fourth mixed forward difference at zero divided by $4!$, allowing repeated directions. This follows by expanding the homogeneous form multilinearly. Add $49b_*/100$ to each coefficient. If necessary bisect the longest edge of the simplex. Replacing one vertex by a midpoint averages the two endpoint choices independently for every occurrence of that vertex in a coefficient. The two children cover the parent. All terminal coefficients are nonnegative.

**Continuous comparison.** Substitute $h=d(1-u)$ and $a=du$. Check $g$ on the unit square, then check $F+49b_*/100$ for all $3\cdot2\cdot3=18$ combinations of affine pieces in $V,W$. Their multipliers are nonnegative, so the minimum is covered. The code scales $A,B,D$ by $10^8$ here. Each polynomial has bidegree at most $(10,10)$. To form degree-ten Bernstein coefficients on any interval, multiply the linear factors with their two endpoint values, padding with ones, and divide coefficient $i$ by $\binom{10}i$. Apply this in both variables and subdivide by midpoint until every coefficient is nonnegative. The Bernstein basis on each interval or simplex is nonnegative and sums to one. All checks use exact arithmetic.

# Coordinated cuts in the Ree–Tits octagon

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft · [Octagon and sampling target](shangguan-five.md)

**Arbitrary deletions of distance-six edges fail on the full point
set.** The same holds on every subset of size $N$ with
$N/q^{19/2}\to\infty$. The argument makes no assumptions on the
dependence of the cuts, the singular values of a signing, or the
method of selecting those vertices. It does not settle the fixed-five
Ramsey lower bound.

## Statement and proof flow

Let $D$ join points at incidence distance six in a generalized
octagon of order $(q,q^2)$. In particular this applies to the
[Ree–Tits octagons](https://arxiv.org/pdf/2607.18560#page=22)
for $q=2^{2h+1}$. Write $n=|V(D)|$, $p=d(D)/n\sim 1/q$.
A five-clique is **transverse** if at every vertex its four
geodesics to the other vertices start on four different lines.
Such a clique has ten distinct midpoint lines. If two edges had
the same midpoint, the paths between their distinct endpoints
through that line would all have to be geodesics of length six,
forcing a repeated first line.

**Theorem.** Let $G\subseteq D$ be any subgraph of order $N$ with
$N/q^{19/2}\to\infty$. Suppose $G$ has $o(p^{10}N^5)$ transverse
five-cliques. For each fixed $a>0$ put $k=\lceil a q\log q\rceil$.
Then
$$
            \log\frac{\binom Nk}{i_k(G)}=o(k\log q).             \tag{1}
$$
In particular every $K_5$-free such $G$ fails
$i_k(G)\le (C N/(q^3 k))^k$ for every fixed $C$. Even a fixed
positive power of $q$ in place of $q^3$ is impossible.

Sparse regularity and a four-cycle count give control of centered
adjacency matrices on linear-sized parts. Pass that control through
two successive neighborhoods using the point-graph adjacency to
bound the exceptional negative mode of $D$. In the last three parts
a positive semidefinite matrix tests the host, so only the much
smaller **positive** eigenvalue matters. Together these estimates
force many transverse cliques unless there is an induced subset of
positive relative size with arbitrarily small relative density.
Sampling within that subset then proves (1).

This uses the geometry in a different place from
[Shangguan's hexagon argument, §§2–3 and 6](https://arxiv.org/pdf/2612.25127).
The spectral estimates below apply to $D$ throughout. The subgraph
$G$ can have large nonprincipal eigenvalues.

## Host estimates

Let $A_i$ denote point-graph distance $i$, $H=A_1$, $A=A_3$,
$A_0=I$, $s=q$, $u=q^2$, $v=su$ and $d_1=s(u+1)$. The incidence
graph has girth 16 and diameter 8. Counting outward gives
$n=(s+1)(1+v+v^2+v^3)$ and $d(D)=d_1v^2$. Up to distance three
there is a unique line toward the root. At distance four each
line has a unique point closer. Thus
$$
\begin{aligned}
 H^2&=d_1 I+(s-1)H+A_2,\\
 HA_2&=vH+(s-1)A_2+A,\\
 HA&=v A_2+(s-1)A+(u+1)A_4,\\
 HA_4&=v A+(s-1)(u+1)A_4 .
\end{aligned}
$$
Substitution gives the nonprincipal $H$-eigenvalues among
$-u-1$ and $s-1+w$ for $w=0,\pm\sqrt{2v}$. On the latter spaces
$A$ acts by $(w^2-v)(s-1+w)-d_1w=O(q^{9/2})$. On the former
it acts by $-u^2(u+1)$. Write $P$ for the orthogonal projection
onto the former space and $J$ for the all-ones matrix. For
$E=A-pJ$ we have
$$
     \|E\|_{\rm op}=O(q^6),\qquad E\preceq O(q^{9/2})I .        \tag{2}
$$
The second relation is in the order of symmetric matrices.

For every real vector $b$, including signed vectors, we have
$$
       \|Eb\|_2^2\le C q^{11}\|b\|_2^2+C q^8 |b|^\top A_2|b| .   \tag{3}
$$
Indeed $\|Eb\|_2^2=O(q^9\|b\|_2^2+q^{12}\|Pb\|_2^2)$, and
$(u+1)^2\|Pb\|_2^2\le\|Hb\|_2^2$. The recurrence for $H^2$ gives
$$
 \|Hb\|_2^2\le d_1\|b\|_2^2+
 \tfrac12\big(\|Hb\|_2^2+(s-1)^2\|b\|_2^2\big)+|b|^\top A_2|b|.
$$
Absorbing the half proves (3). The price for replacing the
$q^{12}$ variance coefficient by $q^{11}$ is now an explicit
sum over pairs at point-graph distance two.

## Passing a four-cycle estimate into neighborhoods

For a real rectangular matrix $F$ put
$$
      R(F)=\|FF^\top\|_{\rm F}^2
           =\|F^\top F\|_{\rm F}^2=\sum_i\sigma_i(F)^4 .
$$
Deleting rows or columns cannot increase $R$ by either sum of
squared entries of a Gram matrix. Also $\|F\|_{\rm op}\le R(F)^{1/4}$.

Let $X,Y,Z$ be disjoint sets of the same size $W$, where
$W/q^{17/2}\to\infty$. Between $Y,Z$ assume all host degrees
in both directions are at most $4pW$. Put
$F=G_{YZ}-b p J$ for any $0\le b\le2$, using subscripts for
matrix restrictions. For each $x\in X$ let $F_x$ restrict $F$
on both sides to $D$-neighbors of $x$. Define $B=A+2pJ$ and
$$
    S(Y,Z)=\sum_{z,z'\in Z}(A_2)_{zz'}
               \left(\sum_{i\in Y} B_{iz} B_{iz'}\right)^2.
$$
This quantity cannot increase when either set shrinks. We claim
$$
      \sum_{x\in X} R(F_x)
        \le 4p^4 W R(F)+O(q^8 S(Y,Z))+o(p^8 W^5).            \tag{4}
$$
If $R(F)\le\eta^4(pW)^4$ and $q^8 S(Y,Z)=o(p^8W^5)$, the mean is at most
$(4\eta^4+o(1))(p^2 W)^4$, at the correct size for the next part.

To prove this, write $C=FF^\top$, and for $i,j\in Y$ put
$v_{ij}(z)=F_{iz}F_{jz}$ on $Z$ and zero elsewhere. The left side is
$$
 \sum_{x,i,j} A_{xi}A_{xj}
     \left(p C_{ij}+(Ev_{ij})_x\right)^2.
$$
For the first summand inside the square, including the factor two
from $(a+b)^2\le2a^2+2b^2$, the contribution is
$2p^2\|A_{XY} T\|_{\rm F}^2$, where row $i$ of $T$ is the
tensor square of row $i$ of $F$. Thus
$\|\mathbf1^\top T\|_2^2=R(F)$ and
$\|T\|_{\rm F}^2=\sum_i C_{ii}^2=O(p^2 W^3)$ by the degree bound.
Using (2), this contribution is at most
$$
                4p^4 W R(F)+O(q^{12}p^4 W^3).
$$
For the other summand drop both factors $A_{xi}A_{xj}$ and use
(3). The two sums required are
$$
 \sum_{ij}\|v_{ij}\|_2^2
    =\sum_z\left(\sum_i F_{iz}^2\right)^2=O(p^2 W^3),\qquad
 \sum_{ij}|v_{ij}|^\top A_2|v_{ij}|\le S(Y,Z).
$$
The second follows by expanding the square and using $|F|\le B_{YZ}$
entrywise. The errors outside the $S$ term have ratios
$O(q^{16}/W^2)$ and $O(q^{17}/W^2)$ to $p^8W^5$.
They vanish as required. Using just the absolute spectral bound
in (2) would give $O(q^{18}/W^2)$ for the second ratio, which
does not vanish at $W\asymp q^9$.

### The distance-two sum through two restrictions

For $W/q^{19/2}\to\infty$ and $|Y|=|Z|=W$, write
$Y_x=Y\cap N_D(x)$ and $Z_x=Z\cap N_D(x)$. We have
$$
 S(Y,Z)=O(q^{-8}W^4),\qquad
 \sum_{x\in V(D)} S(Y_x,Z_x)=O(q^{-2}W^4).                    \tag{4a}
$$
To see the first bound, $A_2$ has degree $d_1 v=O(q^6)$
and nonprincipal norm $O(q^4)$ by the recurrence for $H^2$.
There are $O(q^{-4}W^2+q^4W)=O(q^{-4}W^2)$ ordered pairs
at distance two in $Z$. Write $b_{zz'}=\sum_{i\in Y}B_{iz}B_{iz'}$.
Since $B_{YZ}=3pJ+E_{YZ}$ and $\|B_{YZ}\|_{\rm F}=O(\sqrt p W)$
by (2), expanding one factor at a time gives
$$
 \|B_{YZ}^\top B_{YZ}-9p^2WJ\|_{\rm F}
       =O(q^6\sqrt p W).
$$
Thus the sum of $b_{zz'}^2$ over these pairs is at most
$O(p^4W^2 q^{-4}W^2+q^{12}pW^2)=O(q^{-8}W^4)$ as claimed.
Their sum of $b_{zz'}$ is consequently $O(q^{-6}W^3)$.

Every such pair has $O(q^8)$ common $D$-neighbors in the whole
host. Indeed $A^2$ is a linear combination of the distance
matrices by the recurrences. Its entries at distance two are
constant across $\Theta(q^{16})$ ordered pairs. The squared
Frobenius norm of $A^2-p^2nJ=EA$ is $O(q^{12}pn^2)=O(q^{31})$,
so the discrepancy there is $O(q^{15/2})$ per entry.

For fixed $z,z'$ at distance two, put $a_i=B_{iz}B_{iz'}$
on $Y$ and zero elsewhere. Then $\|a\|_2^2=O(b_{zz'})$ since
the entries are nonnegative and bounded. Hence
$$
 \sum_x A_{xz}A_{xz'}\left(\sum_i A_{xi}a_i\right)^2
       \le O(q^8 p^2 b_{zz'}^2)+2\|Ea\|_2^2
       =O(q^6 b_{zz'}^2+q^{12} b_{zz'}).
$$
Sum over the distance-two pairs to get
$O(q^{-2}W^4+q^6 W^3)=O(q^{-2}W^4)$, proving (4a).
In particular $q^8S(Y,Z)=o(p^8W^5)$. Among any $W$ choices
of $x$, all but $o(W)$ satisfy
$$
      q^8 S(Y_x,Z_x)=o\big(p^8(pW)^5\big).                    \tag{4b}
$$
Indeed the mean after normalization is $O(q^{19}/W^2)=o(1)$.
Use Markov's inequality at the square root of this bound.

## Closing a triangle with the positive spectrum

Let $X,Y,Z$ again be disjoint of equal size $W$, now with
$W/q^{15/2}\to\infty$, and all host degrees between parts
at most $4pW$. Suppose each of the three subgraph blocks differs
from $b_{ij}pJ$, $\gamma\le b_{ij}\le2$, by a matrix of
$R$ at most $\eta^4(pW)^4$. Write $F,L$ for those differences
on $XZ,YZ$. Stack $F,L$ vertically to form $T$ and let $C=TT^\top$.
Then
$$
       \|C\|_{\rm F}^2\le 2R(F)+2R(L),\qquad
       \sum_i C_{ii}^2=O(p^2 W^3).
$$
The matrix $C\circ C$ of entrywise squares is positive semidefinite,
being the Gram matrix of the tensor squares of the rows of $T$.
Extend by zero outside $X\cup Y$. The upper estimate in (2) gives
$$
 \sum_{x\in X,y\in Y}G_{xy}(FL^\top)_{xy}^2
 \le \langle A,C\circ C\rangle
 \le p\|C\|_{\rm F}^2+O(q^{9/2})\sum_i C_{ii}^2
 \le (4\eta^4+o(1))p^5W^4.                                   \tag{5}
$$
Here the last error ratio is $O(q^{15/2}/W)$. Cauchy–Schwarz
and $\sum_{xy}G_{xy}=O(p W^2)$ bound the contribution of
$FL^\top$ to the triangle count by
$O(\eta^2+o(1))p^3W^3$. Each term with one centered factor
contributes $O(\eta p^3W^3)$ since, for example,
$\sum_x |(F\mathbf1)_x|\le W\|F\|_{\rm op}\le\eta pW^2$.
The number of $XY$ edges is $(b_{XY}+O(\eta))pW^2$ by the same
operator bound. Expanding
$\langle G_{XY},G_{XZ}G_{YZ}^\top\rangle$ therefore gives at
least $(\gamma^3-O(\eta)-o(1))p^3W^3$ triangles for $\eta\le1$.

## Five parts

Fix $0<\gamma\le1$. For $h=3,4,5$ there are constants
$\eta_h,c_h>0$ depending only on $\gamma$ such that the following
holds. Take $h$ disjoint parts of size $W$ and assume
$$
  W/q^{\rho_h}\to\infty,\qquad
  (\rho_3,\rho_4,\rho_5)=(15/2,17/2,19/2).
$$
For each pair assume
$R(G_{ij}-b_{ij}pJ)\le\eta_h^4(pW)^4$ for some
$b_{ij}\in[\gamma,2]$. For $h=4$ assume in addition
$q^8 S(Y,Z)=o(p^8 W^5)$ for every ordered pair of parts.
For $h=5$ this condition holds automatically by (4a).
Then there are at least
$c_h p^{\binom h2}W^h$ cliques with one vertex in each part.

At the start of each step we can reduce the parts to a common
size $w=(1-o(1))W$ so that all host degrees between them are
at most $4pw$. Indeed for one pair the number of rows with
degree above $2pW$ is at most
$O(q^{12}W/(pW)^2)=o(W)$ by (2). Trim and equalize once.
The centered bounds still hold with $2\eta_h$ at size $w$.
The triangle calculation proves the base.

For $h=4,5$, let $X$ be the first part. Apart from at most
$O_h((\eta_h/\gamma)^2 w)$ choices, $x\in X$ has at least
$\gamma pw/2$ neighbors in $G$ in each other part, by applying
the centered operator bounds to the ones vectors. Put
$m=\lfloor\gamma pw/2\rfloor$. For each remaining pair, (4) and
Markov's inequality bound the proportion of $x$ for which
$R(F_x)>\eta_{h-1}^4(pm)^4$ by
$O_\gamma((\eta_h/\eta_{h-1})^4)+o(1)$. The $S$ conditions
survive the initial trimming by monotonicity. When $h=5$ also
discard the $o(w)$ choices failing (4b) on any ordered pair.
Take $\eta_h$ sufficiently small so at least half of $X$ meets
all requirements. Restrict each other part to any $m$ of its
$G$-neighbors of $x$. These lie among its host neighbors, so
the centered estimates persist. At $h=5$ the inherited $S$
condition at size $m$ follows from (4b), monotonicity and
$m\asymp_\gamma pw$. Since
$m/q^{\rho_{h-1}}\to\infty$, induction gives the claimed bound
after summing over $x$. The estimates are uniform over all
choices of parts and restrictions at these sizes.

## Removing the nontransverse cliques

Write $U=V(G)$ and $A_U=A[U]$. For each ordered edge $xy$ of
$D[U]$ let $B=N_D(x)\cap N_D(y)\cap U$ and $b=|B|$. Then
$$
        \sum_{xy} b=O(p^3N^3),\qquad
        \sum_{xy} b^2=O(p^5N^4).                             \tag{6}
$$
Indeed $D[U]$ has $O(pN^2)$ ordered edges by (2), and
$\|A_U^2-p^2NJ\|_{\rm F}=O(q^6\sqrt p N)$ by writing the
difference as $E[U]A_U+pJ E[U]$. Squaring and summing over the
edges gives the second bound, since $q^{12}pN^2=O(p^5N^4)$.
Cauchy–Schwarz yields the first.

Count cliques in which $xy,xz$ start on the same line from $x$.
For fixed $xy$ there are at most $d(D)/(u+1)=O(q^7)$ possibilities
for $z\in B$ by outward counting. Write $r_z=|N_D(z)\cap B|$.
Over those possibilities,
$$
     \sum_z r_z^2=O(q^7 p^2 b^2+q^{12} b)
$$
by (2) applied to $\mathbf1_B$. The last two vertices are joined
inside $N_D(z)\cap B$, giving at most $p r_z^2+O(q^{9/2} r_z)$
ordered choices by (2). Since $r_z\le b$, summing and using (6)
bounds the nontransverse count by
$$
 O(q^7 p^8 N^4+q^{12}p^4 N^3+q^{23/2}p^3 N^3)
          =o(p^{10}N^5).
$$
For the full graph this is $O(q^{39})$. This estimate applies
before any edges are deleted.

## From large sets to five parts

We show that for each fixed $0<\tau<1$ there is a constant
$\delta>0$ such that, under the theorem's hypotheses, for all
sufficiently large $q$ some $S\subseteq U$ satisfies
$$
               |S|\ge\delta N,\qquad 2e_G(S)<\tau p|S|^2.     \tag{7}
$$

We give the regularity and four-cycle steps explicitly. For
general results see [Conlon, Fox and Zhao, Theorem 1.11 and
Proposition 4.13](https://arxiv.org/pdf/1204.6645).

### A partition with small discrepancies

For parts $Y,Z$ and relative density
$b=\sum_{Y\times Z}G_{ij}/(p|Y||Z|)$, call the pair good when
$$
 \left|\sum_{i\in I,j\in J'}(G_{ij}-bp)\right|
       \le \varepsilon p|Y||Z|
 \quad\text{for all }I\subseteq Y,\ J'\subseteq Z.
$$
For fixed $0<\varepsilon<1$ and integer $m_0$ we can partition
$U$ into a bounded number of parts of sizes between $cN$ and
$2N/m_0$ for some fixed $c>0$ so that the sum of $|Y||Z|/N^2$
over bad ordered pairs of distinct parts is at most $\varepsilon$.

Start with $m_0$ nearly equal parts. The energy is the weighted
mean of $b^2$ over all ordered pairs of parts, including the
diagonal, with weights $|Y||Z|/N^2$. While the bad weight exceeds
$\varepsilon$, choose one witnessing rectangle per unordered bad
pair and split each part into atoms according to all its witness
sets. With $m$ current parts there are at most $2^m$ atoms per
part. Merge atoms of size below $\varepsilon 2^{-m}|Y|/100$
into a largest atom of their own part $Y$. Each witness set can
now be approximated by a union of new parts, changing at most
$\varepsilon |Y|/100$ vertices in $Y$. The resulting discrepancy
is still at least $\varepsilon p|Y||Z|/2$. Indeed $b\le2$ and a
changed strip of relative width at most $\varepsilon/100$ has
host edge count at most $(\varepsilon/100+o(1))p|Y||Z|$ by (2).

The energy increment on an old block is its weight times the
weighted variance of the new relative densities in it. On a bad
block this variance is at least $\varepsilon^2/4$ by testing the
approximating rectangle and using Cauchy–Schwarz. Hence the
increment exceeds $\varepsilon^3/4$. For the first
$\lceil 20/\varepsilon^3\rceil$ refinements the rounding rule
gives a fixed positive lower bound on every part's relative size,
however small. Thus all mixing estimates hold uniformly for
sufficiently large $q$, and the energy is at most 4 since all
$b\le 1+o(1)$. This proves termination and the partition claim.

### Good pairs have small centered four-cycle count

Take a good pair with $y=|Y|,z=|Z|$, both at least $cN$.
Write $w=\sqrt{yz}$, $f=(G_{YZ}-bpJ)/(pw)$, $B=A+2pJ$ and
$\Lambda=\|E\|_{\rm op}$. We show
$$
                    R(f)=O(\varepsilon^{2/3})+o(1)             \tag{8}
$$
with an absolute leading constant. First
$\|f\|_{\rm op}=O(\varepsilon^{1/3})+o(1)$. For unit vectors
on $Y,Z$, truncate by setting entries exceeding $L/\sqrt y$
and $L/\sqrt z$ in absolute value to zero. Testing the remaining
vectors against $f$ costs at most $4\varepsilon L^2$ by splitting
signs and integrating level sets. A tail on $Y$ has one-norm
at most $\sqrt y/L$. Using $|f|\le B_{YZ}/(pw)$ and (2), its
contribution against any vector of norm at most one is bounded
by $3/L+\Lambda/(pw)$, and likewise on $Z$. Take
$L=\varepsilon^{-1/3}$.

Put $K=ff^\top f$ and $Q=f^\top f$. Cauchy–Schwarz gives
$$
 R(f)^2=\langle f,K\rangle^2
 \le \left(\sum_{ij}|f_{ij}|\right)\sum_{ij}|f_{ij}|K_{ij}^2
 \le O(w)\sum_{ij}|f_{ij}|K_{ij}^2 .
$$
Let $T_f,T_Q$ have as rows the tensor squares of the rows of
$f,Q$ respectively. Then $K\circ K=T_f T_Q^\top$. We have
$$
 \|T_f\|_{\rm F}^2=O(1/(p^2y)),\qquad
 \|T_Q\|_{\rm F}^2=O(1/(p^2z)).
$$
Indeed the sum of squared host row degrees on $Y$ into $Z$ is
$O(p^2 z^2 y+\Lambda^2 z)=O(p^2 z^2 y)$ by (2). Bounding each
squared row norm of $f$ by $O((d_i+p^2z)/(pw)^2)$ for host
degree $d_i$ gives the first estimate. Interchange the parts
for $f^\top$, then use $\|Q_{j,*}\|_2\le
\|f\|_{\rm op}\|(f^\top)_{j,*}\|_2$ for the second.
Consequently
$$
 \sum_{ij}|f_{ij}|K_{ij}^2
 \le \frac{3}{w}\|K\|_{\rm F}^2+
       \frac{\Lambda}{pw}\|T_f\|_{\rm F}\|T_Q\|_{\rm F}.
$$
Since $\|K\|_{\rm F}^2\le\|f\|_{\rm op}^2R(f)$, this yields
$R(f)^2\le O(\|f\|_{\rm op}^2 R(f))+O(\Lambda/(p^3 w))$.
The final term tends to zero because $w/q^{19/2}\to\infty$.
This proves (8).

### A clique of parts

Take $\gamma=\tau/4$, $\lambda=\tau/8$, $\beta=\lambda^4$.
Choose $m_0$ large and $\varepsilon$ small in terms of $\tau$,
so that $2/m_0+\varepsilon<\tau\beta^2/8$ and the bound in (8)
is below $(\eta_5/2)^4$. Set $\delta=\beta$. Join two parts
in a reduced graph if the pair is good and $b\ge\gamma$.

Suppose (7) fails. Give each part weight equal to its fraction
of $N$. In any collection of parts of total weight $r\ge\beta$
let $L$ be the sum of the products of weights over ordered reduced
edges of the collection. Counting ordered edges inside the union,
using $b\le2$ on every block and total diagonal weight at most
$2/m_0$, gives
$$
     \tau r^2 \le \gamma r^2 + 2L + 2\varepsilon + 4/m_0.
$$
In particular $L\ge\lambda r^2$. Repeatedly choose a part whose
neighbors in the current collection have total weight at least
$L/r$ and retain those neighbors. Four steps leave weight at
least $\lambda^4$, giving five pairwise joined parts.

Let $W$ be the smallest of these five sizes and take independent
uniform $W$-subsets in the five parts. For an original pair of
sizes $y,z$, let $F=G_{YZ}-bpJ$ and $F'$ its sampled restriction.
In the expansion of $R(F)$ with two row indices and two column
indices, terms with repeated row or repeated column are nonnegative
and sum to $O(N^3)$. All other terms survive with the same
probability at most $W^4/(yz)^2$. Consequently
$$
 \mathbb E R(F')\le \frac{W^4}{(yz)^2}R(F)+O(N^3)
       \le \big((\eta_5/2)^4+o(1)\big)(pW)^4
$$
by (8), since $W\ge cN$. Sum over ten pairs. Some choice
has all ten centered counts at most $\eta_5^4(pW)^4$. The
five-part estimate gives $\Omega(p^{10}N^5)$ cliques, of which
only $o(p^{10}N^5)$ can be nontransverse by (6) and its
consequence. This contradiction proves (7).

## Sampling in the sparse set

Fix any $0<\xi<1/2$ and take $m=\lceil q^{1+\xi}\rceil$.
Select $\tau$ sufficiently small depending on $a,\xi$ and take
$S$ from (7). In a uniform $m$-subset of $S$ the expected edge
count is at most $\tau p m^2$ for large $q$, and the expected
triangle count is $O_\delta(p^3 m^3)=o(m)$ by (6). With
probability at least $1/2$ there are at most $4\tau p m^2$
edges and at most $m/4$ triangles. Delete one vertex per triangle
and all vertices of degree above $\Delta=32\tau pm$ in the
sample. At least $m/2$ vertices remain, inducing a triangle-free
graph with maximum degree at most $\Delta$.

For completeness a triangle-free graph on $M$ vertices with
maximum degree at most $\Delta\to\infty$ has an independent set
of size at least $c M\log\Delta/\Delta$ for an absolute $c>0$.
Take a uniformly random independent set $I$. At each vertex $x$,
condition on its part outside the closed neighborhood of $x$.
If $f$ neighbors are still available, the conditional probability
of $x\in I$ is $1/(1+2^f)$ and the expected number of selected
neighbors is at least $f/4$. Splitting at $f=(\log_2\Delta)/2$
gives
$$
  \Pr(x\in I)+\Delta^{-1}\mathbb E|I\cap N(x)|
      \ge c'\log\Delta/\Delta.
$$
Sum over $x$ to get the assertion.

Here $\log\Delta\sim\xi\log q$, so for sufficiently small fixed
$\tau$ the sample has an independent $k$-set with probability
at least $1/2$. Every fixed $k$-subset of $S$ occurs in the
sample with probability at most $(m/|S|)^k$. Therefore
$$
           i_k(G)\ \ge\ \tfrac12(\delta N/m)^k .
$$
Since $\binom Nk\le (eN/k)^k$, the limsup of the left side of
(1) divided by $k\log q$ is at most $\xi$. Letting $\xi$ decrease
to zero proves the theorem.

## Remaining construction question

Any successful cut confined to these distance-six edges must
start with at most $O(q^{19/2})$ points if the count uses the
order of its actual vertex set. Indeed any unbounded ratio would
give a subsequence covered by the theorem. The exponent here
comes from the second use of (4). There is no claim of sharpness.

In particular, a much thinner point set **chosen before cutting**
leaves a distinct question. For example, can one find
$N\asymp q^7$ points and a subgraph of their distance-six graph
with no five-clique and $i_k\le(Cq^4/k)^k$ on that same subgraph?
The sampling calculation in [the fixed-five target](shangguan-five.md#proof-flow-and-target)
would suffice over a sequence of $q$ with bounded successive ratio.
The theorem does not address that size, rules allowing edges
outside $D$, or a different geometry. No successful construction
at the target scale is established here.

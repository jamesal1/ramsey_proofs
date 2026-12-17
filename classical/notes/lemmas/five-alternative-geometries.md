# Edge deletions in polar spaces and the projective norm graph

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft · [Fixed-five target](shangguan-five.md#proof-flow-and-target)

**Arbitrary edge deletions fail in the symplectic space $W(7,q)$ and
the parabolic quadric $Q(8,q)$.** Both point collinearity graphs have
order $\sim q^7$, density $\sim 1/q$ and spectral error $O(q^3)$.
Even if the edge deletions are chosen *after* a uniform sample of
$\Theta(q^4\log q)$ points, with high probability every $K_5$-free
graph so obtained on a positive fraction of the sample has
independence number $\omega(q\log q)$.

A separate [norm graph theorem](#a-second-obstruction-for-the-projective-norm-graph)
rules out arbitrary cuts on the full projective norm graph $NG(q,7)$
and on typical samples with $m/(q^5\log q)\to\infty$, in all
characteristics. It uses
algebraic geometry to estimate common neighborhoods subject to
adjacency constraints.

The polar-space proof uses the way four-cliques lie in maximal singular subspaces.
It includes coordinated cuts with large spectral errors, outside
the [independent midpoint analysis](shangguan-five.md#a-random-cut-of-the-octagon-still-has-many-five-cliques).
The positive-constant Ramsey lower bound remains open.

## The polar-space theorem

Take the point collinearity graph $\Gamma$ of a finite classical polar
space over $\mathbb F_q$ of fixed rank $r\ge4$, using $q$ for the size
of the field of definition also in the Hermitian case. Write $n$
for the number of points,
$h=(q^r-1)/(q-1)$ for the number in a generator (maximal singular
subspace), and choose
$$
      c q^4\log q\le m\le n,\qquad mh/n\longrightarrow\infty
      \tag{1}
$$
for any fixed $c>0$. Let $S$ be a uniform $m$-subset. The same result
holds with independent sampling of expected order $m$.

Fix $s\ge3$, $\delta>0$ and $A>0$. With probability tending to one,
simultaneously for every $K_s$-free subgraph $G\subseteq\Gamma[S]$
on at least $\delta m$ vertices, at $k=\lceil A q\log q\rceil$,
$$
        i_k(G)\ \ge\ \left(\frac{m}{q^{1+o(1)}}\right)^k.
        \tag{2}
$$
Any fixed exponent $1+\varepsilon$ is valid with high probability.
For $s=5$ this exceeds the desired $(Cm/(kq^3))^k$ by a factor at
least $q^{(3-o(1))k}$. Taking arbitrary fixed $A$ gives the
independence assertion.

For $W(7,q)$ and $Q(8,q)$, $h\sim q^3$ and $n\sim q^7$, so (1)
covers the desired sample. In larger spaces (1) can require a larger
sample. The full-host bound (2) still rules out the
[Shangguan-style count](https://arxiv.org/pdf/2612.25127#page=2)
there. The theorem leaves deliberately chosen exceptional samples open.

## A sufficient condition on a graph and its cliques

Here is the general form used in the proof. Put $p\sim 1/q$ and
assume $n=q^{O(1)}$. Write $B=A_\Gamma-pJ$ for the centered
adjacency matrix of a simple graph. Assume the following.

1. $\|B\|=o(np^3)$, $\Delta(\Gamma)=O(np)$, and each distinct
   pair $x,y$ has common neighborhood $W_{xy}$ of order $O(np^2)$.
   After omitting $O(q)$ exceptional points of each $W_{xy}$,
   the graph on the remainder has maximum degree $O(np^3)$.
2. There is a random $h$-vertex clique $F$ such that every point
   has probability $h/n$ of membership and every edge has
   probability $(1+o(1))(h/n)^2/p$ of inclusion, uniformly.
   For ordered **distinct** quadruples $\mathbf x$, let $D(\mathbf x)$
   indicate a clique in $\Gamma$. Require
   $$
     \sum_{\mathbf x}
       \left| \Pr(\mathbf x\subseteq F)
          - \frac{(h/n)^4}{p^6}D(\mathbf x)\right|=o(h^4).
     \tag{3}
   $$

Then (1) implies (2). All the stated polar spaces except $Q^+(7,q)$
meet these hypotheses. A separate argument below treats that last
case. First we transfer the mixing estimates to the
sample. Next we show that relatively regular pairs in the sample
restrict to dense regular pairs in a typical $F$, using the four-cycle
moment. Finally, sparse regularity forces a clique in some $F$ unless
a linear-sized region is very sparse. Such a region already gives (2).

### Mixing in the sample

Let $\rho=m/n$ and $\tau=\rho h$. All estimates in this step hold
with high probability, uniformly over the indicated sets. Scalar
concentration gives $|S|\sim m$, maximum degree $O(mp)$ and
pair codegrees $O(mp^2)$ in $\Gamma[S]$.

We use the following random restriction estimate. For a fixed real
symmetric matrix $L$ indexed by at most $n$ points, with entries
of absolute value at most one and squared row norms at most $D$,
the principal restriction to $S$ satisfies
$$
 \|L[S]\|=O_b\left(\rho\|L\|+\sqrt{\rho D\log n}+\log n\right)
 \tag{4}
$$
except with probability $O_b(n^{-b})$ for every fixed $b$.
Extend by zeros as necessary. For independent Bernoulli row and
column samples, first restrict the rows. Applied to the sum of
their outer products, [matrix Chernoff, Tropp, Corollary 5.2](https://arxiv.org/pdf/1004.4389#page=20)
bounds the squared norm by $O_b(\rho\|L\|^2+D\log n)$.
Scalar concentration simultaneously bounds the squared norms of
all remaining columns by $O_b(\rho D+\log n)$. Conditional on
the rows, repeat matrix Chernoff on the columns and take square roots.

For a principal Bernoulli restriction, remove the diagonal at cost
at most one. Independently partition the indices into two fair
parts. The rectangle from the first part to the second, zero-padded,
has conditional mean one quarter of the zero-diagonal restriction
given $S$. Its norm is at most the norm of that restriction.
Thus with conditional probability at least $1/7$ it has at least
one eighth of that norm, by convexity and the bound on its maximum.
Given the partition, rows and columns of this rectangle are sampled
independently, proving (4). For exact sample size, condition on the
binomial count being its integer mean, an event of probability at
least $1/(n+1)$, increasing $b$ beforehand.

Apply (4) to $B$ with $D=O(np)$ and to the principal submatrices
on the trimmed $W_{xy}$ with $D=O(np^3)$. In the second application
the untrimmed matrix norm bound $o(np^3)$ suffices. By (1) and a
union bound,
$$
 \|B[S]\|=o(mp^2),\qquad
 \|B[S\cap W_{xy}^{\rm trim}]\|=o(mp^3).
 \tag{5}
$$
For arbitrary $U,V\subseteq W_{xy}\cap S$ this gives
$$
   \big|e_\Gamma(U,V)-p|U||V|\big|=o(m^2p^5),          \tag{6}
$$
where edges are counted as ordered pairs. Indeed the trimmed error
is $o(mp^3)O(mp^2)$, and entries touching the omitted $O(q)$ points
cost $O(qmp^2)=o(m^2p^5)$.

The total error in (3) restricted to quadruples in $S$ is
$o(\tau^4)$ with high probability by Markov's inequality, since
each survives with probability at most $\rho^4$. Also the expected
number, over $F$, of ordered quadruples in $S\cap F$ with repeated
vertices is $o(\tau^4)$ with high probability over $S$. Its joint
expectation is $O(\tau+\tau^2+\tau^3)$. Fix such an $S$ for the
rest of the proof. These estimates are independent of the cut.

### Four-cycle transfer

Let $X,Y\subset S$ be disjoint of order $\Omega(m)$, with fixed
lower bounds on their proportions. By the point and edge assumptions
and (5),
$$
      |X\cap F|=(1+o(1))\tau |X|/m
      \quad\text{in probability over }F,             \tag{7}
$$
by the second moment, and likewise for $Y$. The diagonal in that
moment contributes $O(\tau)$.

Assume the cut $G$ on $(X,Y)$ has discrepancy at most $\eta p$
relative to $dp$, $0\le d\le1$. This means
$$
 \max_{U\subseteq X,\ V\subseteq Y}
 \big|e_G(U,V)-dp|U||V|\big|\le\eta p|X||Y|.
$$
Set $Z=G-d\Gamma$ on this rectangle, using adjacency matrices.
The ordinary signed four-cycle sum satisfies
$$
 \sum_{\substack{x,x'\in X\\ y,y'\in Y}}
        Z_{xy}Z_{xy'}Z_{x'y}Z_{x'y'}
       \le (O(\sqrt\eta)+o(1))p^4 |X|^2|Y|^2          \tag{8}
$$
by [Conlon, Fox and Zhao, Proposition 4.13](https://arxiv.org/pdf/1204.6645#page=29).
Indeed use two copies of each part, with the four edges of the
cycle separately assigned $G$ or $\Gamma$ in the expansion.
Their jumbledness assumption for the majorant holds with parameter
$o(p^2\sqrt{|X||Y|})$ by (5). The main terms cancel. Discrepancy
for indicators implies the same for weights in $[0,1]$ by averaging.

Insert both host diagonals $\Gamma_{xx'}\Gamma_{yy'}$ into the sum
in (8). The result equals $p^2$ times the original sum up to
$o(m^4p^6)$. To see this, restrict to $x\ne x'$ and $y\ne y'$.
For fixed $x,x'$ the weights $Z_{xy}Z_{x'y}$ are bounded by one
in absolute value and supported on $W_{xx'}\cap S$. Replace
$\Gamma_{yy'}$ by $p$ using (6), splitting signed weights and
integrating indicators. Excluding $y=y'$ costs at most $O(mp^2)$
per pair, negligible in (6). There are $O(m^2p)$ ordered choices
of the host edge $xx'$. Next fix $y,y'$ and do the same for
$\Gamma_{xx'}$, now with $O(m^2)$ choices and a prefactor $p$.
Finally the original four-cycle sum has at most
$O(m^3p^2)$ nonzero terms with a repeated index by the degree bound.
After multiplication by $p^2$ this is negligible too.

Inside $F$, the rectangle $Z_F=Z[X\cap F,Y\cap F]$ equals
$G_F-dJ$. By (3) on the sample and the repeated-index estimate,
$$
 \mathbb E_F\operatorname{tr}((Z_F Z_F^\top)^2)
 \le (O(\sqrt\eta)+o(1))
         \tau^4 (|X||Y|/m^2)^2.                       \tag{9}
$$
Here the factor converting the sum with both diagonals into the
expectation on distinct tuples is $(h/n)^4/p^6$. Absolute errors
apply to signed terms since each product is bounded by one.
The trace is nonnegative and dominates $\|Z_F\|^4$.

Consequently, for any fixed target error $\xi>0$ and fixed number
of pairs, choosing $\eta$ small enough gives a single $F$ where
(7) holds for all parts, and each pair satisfies
$$
 \max_{U\subseteq X\cap F,\ V\subseteq Y\cap F}
    \big|e_G(U,V)-d|U||V|\big|\le \xi |X\cap F||Y\cap F|.
 \tag{10}
$$
Indeed use Markov's inequality in (9), (7), and the operator norm
bound on a rectangle sum. The required $\eta$ is independent of the
fixed lower bounds on part proportions. Those proportions only
affect how large $q$ has to be.

### From the transfer to a sparse region

Fix an arbitrarily small $0<a<1$. Every $K_s$-free cut on at least
$\delta m$ vertices has a set $T$ of at least $b m$ vertices with
$2e_G(T)\le a p|T|^2$ for some constant $b=b(a,s,\delta)>0$.
Here the size of $b$ is immaterial.

To prove this, choose $u=a/4$. Take $\xi$ such that
$\binom{s}{2}\xi<u^{\binom{s}{2}}$, and choose $\eta$ for (10)
with $\binom{s}{2}$ pairs. Any $s$ disjoint linear-sized parts with
all pairs satisfying the discrepancy hypothesis of (8) for some
$d\ge u$ on each pair give a $K_s$. Indeed in (10) count labeled
transversal cliques by replacing each edge indicator in turn by
its $d$. After fixing the other $s-2$ vertices, the remaining
factors separate into one bounded function of each endpoint, so
the normalized error is at most $\xi$ per edge. The main term
exceeds the sum of the errors.

Take $l$ large enough that $2/l<a/4$ and $R=R(s,l)$.
Apply [the sparse regularity lemma, Conlon, Fox and Zhao, Theorem 1.11](https://arxiv.org/pdf/1204.6645#page=10)
on $V(G)$ using (5), with lower bound $2R$ on the number of parts.
Choose the accuracy sufficiently small compared with $\eta,a,R^{-2}$.
Among the bounded number of equitable parts, select $R$ whose pairs
are all regular, by averaging the number of exceptions in a random
$R$-tuple. The discrepancy parameters can be taken as the actual
densities divided by $p$ and clipped to $[0,1]$, at cost at most
twice the regularity error plus $o(1)$ in normalized discrepancy,
by (5). Color each pair according as $d\ge u$ or $d<u$.
The first color has no $K_s$, so the second contains a $K_l$.
Take $T$ to be the union of these $l$ parts. Cross densities are
at most $(u+o(1))p$ and internal densities at most $(1+o(1))p$ by
(5). The latter contribute at most $(1+o(1))p/l$ to the total
density. This proves the assertion with $b$ fixed by the regularity
bound and $\delta$.

### Counting independent sets

Choose $0<\gamma<1/2$ and $z=\lceil q^{1+\gamma}\rceil$.
The whole sample has $O(m^3p^3)$ triangles by the degree and
codegree estimates. A random $z$-subset of $T$ thus has expected
triangle count $O_b(z^3p^3)=o(z)$ and expected edge count at most
$a p z^2$. With probability at least $1/2$ it has at most $z/2$
triangles and at most $4a p z^2$ edges. Delete one point per
triangle, leaving at least $z/2$ vertices and average degree at most
$16a p z$. [Shearer's triangle-free bound](https://www.sciencedirect.com/science/article/pii/0012365X8390273X)
gives independence at least $c_0\gamma q\log q/a$ for an absolute
$c_0>0$ and large $q$. Choose $a$ small enough depending on
$A,\gamma$, before selecting $T$, so that this is at least $k$.

Each independent $k$-set has probability at most $(z/|T|)^k$
to lie in the random subset. The union bound now gives
$i_k(G)\ge (b m/z)^k/2$. Taking $\gamma<\varepsilon$ gives
(2) and finishes the general proof.

## Verification for polar spaces apart from the rank-four hyperbolic case

Use the convention of [Kiermaier, Schmidt and Wassermann, §2,
Table 1 and Lemma 1](https://epub.uni-bayreuth.de/id/eprint/8265/1/s10623-024-01491-x.pdf#page=3).
Their parameter $e$ (denoted $\epsilon$ there) is $-1$ for
hyperbolic quadrics, $-1/2,1/2$ for the even and odd vector
dimensions in the Hermitian case, $0$ for the symplectic and
parabolic types, and $1$ for elliptic quadrics. Write
$$
 v_j=\frac{q^j-1}{q-1}(q^{j+e}+1).
$$
The point graph has $n=v_r\sim q^{2r-1+e}$, degree $q v_{r-1}$,
and nonprincipal eigenvalues $q^{r-1}-1,-q^{r-1+e}-1$ by the
strongly regular parameters in the same section. Set $p=q v_{r-1}/n$.
Then $p\sim1/q$, and $\|B\|=o(np^3)$ for every rank at
least four except $(r,e)=(4,-1)$. That case
has $\|B\|\asymp np^3$.

For a noncollinear pair, the orthogonal complement of its hyperbolic
plane is the same type at rank $r-1$. Thus $W_{xy}$ has order
$v_{r-1}$ and induced maximum degree $q v_{r-2}$. For a collinear
pair omit the points on their line. The remaining common neighbors
project to the quotient of its perpendicular space by that line,
a polar space of the same type at rank $r-2$. Each quotient point
has $q^2$ lifts, forming a clique. Two fibers are completely joined
precisely for collinear quotient points. The order is $q^2 v_{r-2}$
and the maximum degree is at most $q^2(1+q v_{r-3})$. These meet
the first hypothesis.

Take $F$ a uniform generator. Each singular subspace of a given
dimension belongs to the same number of generators by the quotient
formula, so the point and edge probabilities are $h/n$ and
$h(h-1)/(pn^2)$ respectively. For (3), call a quadruple independent
here only in the sense of **linear** independence of its projective
representatives. The number of ordered linearly independent
$j$-cliques for $1\le j\le4$ is
$$
          \prod_{i=0}^{j-1} q^i v_{r-i}
             \sim n^j p^{\binom{j}{2}} .
$$
Indeed, after $i$ points their singular span has a quotient of rank
$r-i$ and each quotient point has $q^i$ lifts outside that span.
The asymptotic uses $r-3+e>0$. Dependent ordered four-cliques have
order at most
$$
       O\left(\sum_{j=1}^3 n^j p^{\binom j2}
                                    q^{(j-1)(4-j)}\right)
              =o(n^4p^6),
$$
by selecting a basis and filling in from its span. Within each $F$,
a proportion $1-o(1)$ of all ordered quadruples is linearly
independent since $r\ge4$. By uniform containment of the spans,
each independent four-clique therefore has inclusion probability
$(1+o(1))(h/n)^4/p^6$. The dependent terms have total mass
$o(h^4)$ under both measures, giving (3).

## The remaining hyperbolic quadric

For $Q^+(7,q)$ we have $n\sim q^6$, $p\sim1/q$, $h\sim q^3$ and
$\|B\|=O(np^3)$. Write $u=\rho h\sim m/q^3$, $w=u/q$ and
$v=mp^2\sim qu$. In particular $w\ge c'\log q$. The first bound in (5), hence (7)
and (8), still holds. A noncollinear pair has quotient graph
$Q^+(5,q)$ on its common neighborhood, of degree $O(q^3)$ and
spectral error $O(q^2)$ around its own density $\sim p$. Thus (4)
gives (6) for such pairs, since $\rho q^2=o(mp^3)$ and the density
change costs $o(p)v^2$. For collinear pairs the quotient $Q^+(3,q)$
is a $(q+1)$ by $(q+1)$ grid with adjacency in rows and columns.
Indeed its points are rank-one $2$ by $2$ matrices up to scale,
using the determinant form. The two projective factors give the
grid coordinates.

We prove (9) directly. The key extra fact compares the four-cycle
moment inside a generator to that inside a uniform plane of the
generator, even for a cut chosen after sampling.

### A plane in a sampled projective three-space

Work in $F=\operatorname{PG}(3,q)$, with $Y=S\cap F$. The claims
below hold with high probability simultaneously for all generators.
There are only polynomially many subspaces. By scalar concentration
$|Y|=(1+o(1))u$ and every plane contains $O(w)$ sampled points.
Every line contains $o(w)$ sampled points. Indeed its expected
intersection is $O(w/q)$ and the upper tail at $w/\sqrt{\log q}$
is smaller than any fixed power of $1/q$. All constants in $O(w)$
can depend on $c$ in (1).

For distinct $x,y\in F$ write $P_{xy}(z)$ for the plane spanned
by $x,y,z$ whenever $z$ is off the line $xy$. For fixed distinct
$x,x'\in Y$ let $g_{xy}$ and $g_{x'y}$ be arbitrary real functions of
absolute value at most one on the respective $q+1$ planes through
$xy$ and $x'y$, each of uniform mean zero. Use only $y\in Y$ off
$xx'$. Define
$$
 H_y(z)=g_{xy}(P_{xy}(z))g_{x'y}(P_{x'y}(z)),
$$
extended by zero at undefined arguments. We claim that uniformly
for all these choices, and all $|f|\le1$ on $Y$,
$$
 \frac{1}{|Y|^2}\sum_{y\in Y\setminus xx'}\sum_{z\in Y}
                       f(z)H_y(z)=o(1).               \tag{11}
$$

Lift $H_y$ to a homogeneous function on $\mathbb F_q^4$, zero at
the origin. It is constant along cosets of the vector line $y$.
Its mean on the vector space is $O(1/q)$. Indeed in a basis starting
with representatives for $y,x,x'$, conditioning the fourth coordinate
to be nonzero makes the two plane labels independent, each uniform
on all but one of its possible values. For
$t=\lfloor\sqrt{\log q}\rfloor$ distinct points $y_1,\ldots,y_t$,
no four coplanar, the uniform average over $F$ satisfies
$$
     \mathbb E_{z\in F}
         \left|t^{-1}\sum_i H_{y_i}(z)\right|
             =O(t^{-1/2}+1/q).
$$
To see this, use additive Fourier series on $\mathbb F_q^4$ with
frequencies paired by a nontrivial field character of the dot
product. Each centered lift has Fourier support on nonzero
frequencies in $y_i^\perp$ by translation invariance. Each such
frequency occurs at most three times since a projective plane
contains at most three selected points. Cauchy–Schwarz at each
frequency and Parseval give squared norm at most $3/t$ for the
average of the centered lifts. Passing to projective points changes
the bound by at most a factor $(1-q^{-4})^{-1}$.

The same average of absolute values over $Y$ is $o(1)$ uniformly.
For detail, discretize real test values in $[-1,1]$ to mesh $1/t$
after the full-space estimate. The approximation costs $O(1/t)$,
and the logarithm of the number of choices, including the points,
is $O(tq\log t)$. Conditional on its size, $Y$ is a uniform subset
of $F$. The bounded sampling tail for a fixed discretized function
at error $(\log q)^{-1/10}$ is
$\exp(-\Omega(u(\log q)^{-1/5}))$, enough for a union bound even
over all generators. For a random $t$-tuple drawn with replacement
from $Y$, the chance of repetition, meeting $xx'$, or having four
coplanar points is $o(1)$ uniformly. One can expose points in
sequence, avoiding earlier points, lines on earlier pairs and
planes on earlier independent triples, using $O(t^4w/|Y|)=o(1)$.
Average the uniform bound over these random tuples, putting zero
on the excluded $y$ in (11), and use $|f|\le1$. This proves (11).

Now let $T$ be **any** real matrix on $Y$ with entries bounded by
one in absolute value. Write $C(T)=\operatorname{tr}((TT^\top)^2)$.
For a uniform plane $P$ in $F$ we have
$$
       \mathbb E_P\, C(T[P])/w^4=C(T)/u^4+o(1),         \tag{12}
$$
where $T[P]$ is restricted to sampled points of $P$. For $x\ne y$
in $Y$ put
$$
 L_{xy}(P)=\frac1w\sum_{z\in Y\cap(P\setminus xy)}
                          T_{xz}T_{yz}
$$
on the pencil of planes through $xy$, and let $\bar L_{xy}$ be the
uniform mean on that pencil. These quantities are $O(1)$, and
$\bar L_{xy}=u^{-1}\sum_{z\in Y}T_{xz}T_{yz}+o(1)$ since the pencil
partitions the complement of the line. In the left side of (12)
the contributions with $x=y$ are $O(1/w)$ by the plane size bound.
A given distinct pair is in the random plane with probability
$(1+o(1))/q^2$. Omitting points on $xy$ costs $o(1)$ in each
normalized inner sum. Thus (12) amounts to
$$
      \frac1{u^2}\sum_{x\ne y}
              \mathbb E_{P\supset xy}(L_{xy}(P)-\bar L_{xy})^2=o(1).
$$
Use $\mathbb E[(L-\bar L)^2]=\mathbb E[L(L-\bar L)]$. After
expanding the first $L$, the last display reduces, up to a bounded
factor, to showing
$$
 \mathbb E_{x,y,z\in Y} T_{xz}T_{yz}\,g_{xy}(P_{xy}(z))=o(1)
$$
for arbitrary centered bounded pencil functions, zero when undefined.
Apply Cauchy–Schwarz in $(y,z)$ to discard $T_{yz}$ and duplicate
$x$. The resulting average over $x,x',y,z$ is $o(1)$ by (11)
with $f(z)=T_{xz}T_{x'z}$. Repeated $x=x'$ and points $y$ on
$xx'$ contribute $o(1)$ by the line bound. This proves (12).

### The grid inequality

Take $Z$ as in (8), now extended by zeros to a square matrix on $S$.
Let
$$
 \mathcal A=\mathbb E_F C(Z[F])/u^4,\qquad
 \mathcal P=\mathbb E_P C(Z[P])/w^4,
$$
where $F$ is a uniform generator and $P$ a uniform singular plane.
Every such plane lies in two generators by the rank-one quotient.
Thus (12) gives $\mathcal P=\mathcal A+o(1)$.

For an ordered host edge $xy$ in $S$, let
$$
 L(U)=\sum_{z\in U\cap S} Z_{xz}Z_{yz}.
$$
For this edge the $q+1$ rows and $q+1$ columns of the quotient grid
represent precisely the generators through $xy$, and its cells
represent the planes through $xy$. Each point in $W_{xy}$ off the
line $xy$ belongs to one cell. Assign to each cell the value
$L(P\setminus xy)/w$. Its row and column means are $L(F)/u+o(1)$
for the corresponding generators. Its overall mean is
$L(W_{xy})/v+o(1)$. The errors are uniform by the plane and line
bounds. In a uniform grid the centered row and column projections
are orthogonal. Consequently
$$
 2\mathbb E_{F\supset xy} (L(F)/u)^2
 \le \mathbb E_{P\supset xy} (L(P)/w)^2
                  +(L(W_{xy})/v)^2+o(1).
$$

Sum over ordered sampled host edges and divide by $m^2p$.
The first two terms so averaged are $2\mathcal A$ and $\mathcal P$
up to $o(1)$. Indeed the probabilities of containing the edge are
asymptotic to $u^2/(m^2p)$ for $F$ and $w^2/(m^2p)$ for $P$ by
uniform incidence. Terms with repeated outer index cost $O(1/w)$.
This proves
$$
 \mathcal A\le
 \frac1{m^2p\,v^2}\sum_{x,y\in S}
       \Gamma_{xy}\left(\sum_{z\in S} Z_{xz}Z_{yz}\right)^2
       +o(1).                                          \tag{13}
$$

To remove this single host diagonal, expand the square and fix
$z,z'$. For distinct noncollinear $z,z'$ use (6) on $W_{zz'}$.
For a collinear pair we only need an $O(m^2p^5)$ bound on the
error, since there are $O(m^2p)$ such pairs. Indeed the grid has
$O(q)$ rows and columns, each lifting to at most $O(u)$ sampled
points. All its edges are covered by those cliques, and edges
meeting the exceptional line cost $O(qv)$. Thus the error is
$O(qu^2+qv+pv^2)=O(m^2p^5)$. Repeated indices $z=z'$ cost at most
$O(m^3p^2)=o(m^4p^5)$ in total by the maximum degree bound.
We can therefore replace $\Gamma_{xy}$ in (13) by $p$ at cost $o(1)$.
By (8) and $v=mp^2$ we get
$$
 \mathcal A\le
      (O(\sqrt{\eta})+o(1))(|X||Y|/m^2)^2+o(1),
$$
with $X,Y$ again denoting the parts in (8). This is (9) since their
proportions are fixed away from zero. The rest of the argument
applies unchanged, completing the last case.

## A second obstruction for the projective norm graph

The [independent-set counting argument](five-sparse-remainders.md#an-explicit-test-at-the-critical-order)
works on $NG(q,7)$ itself, which has bounded clique number. We prove
that arbitrary coordinated edge deletions on this full host cannot
supply the missing $K_5$ condition either. Here $q$ ranges over all
prime powers. The proof uses algebraic geometry and is independent of
the argument with large cliques above.

**Norm graph theorem.** For $n=q^6(q-1)$, every $K_5$-free subgraph
on at least $\delta n$ vertices of $NG(q,7)$ satisfies (2) with $m=n$,
for all fixed $\delta,A>0$. In particular no such spanning cut retains
the independent-count bound of the uncut graph. The same conclusion
with $m$ in (2) holds with high probability on uniform or Bernoulli
samples of order $m$ with $m/(q^5\log q)\to\infty$, simultaneously
for every $K_5$-free subgraph on at least $\delta m$ vertices.
The sample of order
$q^4\log q$ is still open here.

Recall that the vertices are $(a,b)\in\mathbb F_{q^6}\times
\mathbb F_q^*$ with edge condition $N(a+a')=bb'$ for distinct vertices,
using the field norm. See [Bayer, Mészáros, Rónyai and Szabó](https://arxiv.org/abs/1908.05190)
for background on common neighborhoods. Write $\Gamma$ for this graph,
$p=(q^6-1)/n\sim1/q$ and $B=\Gamma-pJ$. The
[direct second moment calculation](five-sparse-remainders.md#an-explicit-test-at-the-critical-order)
gives $\|B\|\le q^3+1$.

Here is the proof flow. For typical tuples of up to four vertices
with certain prescribed edges, the host inside their common
neighborhood is still mixing, with error little-oh of its local
average degree. To prove this we count extensions of prescribed
patterns by one universal neighbor, up to six initial vertices.
The final step follows the four-cycle idea in
[the coordinated octagon proof](five-coordinated-cuts.md#passing-a-four-cycle-estimate-into-neighborhoods).
We center each cut at a multiple of the *host matrix*, so that a
variance term is supported inside the common neighborhood of two
further vertices. Three successive restrictions then suffice.

### Which common neighborhoods are typical

Use the following list of graphs $H$ on $j$ labeled vertices, with
only the displayed edges required. Additional edges are permitted.

* For $1\le j\le4$, take a complete graph with any matching removed,
  including the empty matching.
* For $j=5$, remove one edge or two disjoint edges from $K_5$.
* For $j=6$, remove two disjoint edges from $K_6$.

For ordered tuples $U$ of distinct vertices let $D(U)$ be their
common neighborhood. We show
$$
 \begin{split}
   |D(U)|&=O(q^{7-j})\quad(1\le j\le6),\\
   |D(U)|&=q^{7-j}(1+O(q^{-1/2}))
       \quad\text{except for }O(q^{7j-e(H)-1})\text{ copies of }H.
 \end{split}                                             \tag{14}
$$
The first estimate has no pattern hypothesis. The second is for the
list above. It is important that the exceptional set be small
*within* the edge constraints. We give the geometric argument in
detail, as unrestricted random tuples would be insufficient.

Work over an algebraic closure. In a fixed $\mathbb F_q$-basis of
the extension, the six conjugate coordinates give an invertible
linear change of coordinates after scalar extension, by separability.
Thus the norm splits into six coordinate factors. Write the rows as
$(a_{i1},\ldots,a_{i6},b_i)$, $b_i\ne0$. First require that the entries
in each column of $a$ are pairwise distinct. For rational tuples this
is exactly distinctness of the first field coordinates. Repeated first
coordinates in a distinct tuple imply an empty common neighborhood.

The space of common neighbors is an open part of the projective
intersection $X$ in $(\mathbb P^1)^6$ defined by
$$
  P_1/b_1=P_2/b_2=\cdots=P_j/b_j,\qquad
  P_i=\prod_{\nu=1}^6(X_\nu+a_{i\nu}Y_\nu).             \tag{15}
$$
Use the affine chart $Y_\nu=1$ and require the common value to be
nonzero. It determines the new label. Removing coincidences with old
vertices loses at most $j$ points. The common zero set of all $P_i$
has dimension $6-j$ since different rows need different vanishing
coordinates. Each component of $X$ has dimension at least $7-j$
by the number of equations and at most $7-j$ since the additional
section $P_1=0$ is ample, hence meets each positive-dimensional
component in codimension at most one. This proves pure dimension,
and (15) is a local complete intersection. Each component projects
dominantly to each single coordinate. Indeed fixing one coordinate,
even at infinity, leaves at most dimension $6-j$ by the same
argument whenever all the remaining row factors are nonzero as
sections. If a row factor vanishes identically, the other $j-1$
products must vanish, giving the same upper bound. This proves dominance onto each coordinate.

Along the common zero set the Jacobian of (15) has full rank unless
at least two rows have two or more vanishing factors each. In fact
the nonzero differentials there use distinct coordinates, and
$j-1$ independent differentials suffice for the differences. The
exception has dimension at most $4-j$ (empty for $j>4$).
Consequently to establish geometric integrality it suffices to
show that off the common zero set the singular locus has dimension
at most $5-j$ (empty for $j=6$). Indeed a local complete intersection
is Cohen–Macaulay, so this gives normality by
[Serre's criterion](https://stacks.math.columbia.edu/tag/033P).
The intersection is connected. Its Koszul resolution has negative
terms that are sums of $\mathcal O(-l,\ldots,-l)$, $1\le l\le j-1$.
By the cohomology of $\mathbb P^1$ and Künneth these have no
cohomology below degree six, so $H^0(X,\mathcal O_X)$ consists
only of constants since $j-1\le5$. Connected normal schemes of
finite type over the algebraic closure are integral. The affine
open used above is nonempty by the dimension bounds.

### Accounting for the edge conditions

Write $\mathcal H$ for the space of the column-distinct row tuples
satisfying
$$
         \prod_\nu(a_{i\nu}+a_{k\nu})=b_i b_k
                            \qquad(ik\in E(H)).         \tag{16}
$$
For each graph on the list we prove inductively that $\mathcal H$
is irreducible of dimension $7j-e(H)$ and that (15) has the required
singular-locus bound for a generic tuple in $\mathcal H$.
Irreducibility here refers to the underlying variety.

First, to obtain irreducibility at size $j$, forget the last vertex.
The list is closed under taking nonempty induced subgraphs. The
remaining parameter space is irreducible by induction. For any
tuple there, the new row satisfying the $d$ required adjacencies
ranges in dimension at most $7-d$ by (15), or freely if $d=0$.
For the generic tuple this fiber is geometrically irreducible and
of dimension $7-d$. Indeed the tuple on the $d$ neighbors is generic
in its own pattern space. Projection onto those rows is dominant
because one can add any omitted rows in sequence over the algebraic
closure. The pure-dimension argument for (15) shows that at each
stage a new point can avoid the common zeros, the infinite coordinates
and the finitely many forbidden coordinate hyperplanes. Integrality
for the smaller neighbor pattern now gives the generic fiber assertion.
Each component of $\mathcal H$ has dimension at least $7j-e(H)$
by the number of equations. The fiber upper bound forces every
component to dominate the previous parameter space. The geometric
generic fiber then gives a unique component, of exactly this
dimension. For $j=1$ both assertions are immediate.

It remains to prove the singular-locus bound at size $j$.
The condition that the projective singular locus has dimension
at most $5-j$ is open in the parameters by
[upper semicontinuity for proper morphisms](https://stacks.math.columbia.edu/tag/0D4I)
applied to the Jacobian rank locus. We treat the two characteristics
separately.

### Odd characteristic

First fix any column-distinct $a$, with no edge constraints.
For a generic projective label vector $(b_i)$ the fiber (15) is
smooth outside the common zeros. Indeed on this open set Jacobian
dependence would give a nonzero vector $(\lambda_i)$ up to scale
such that
$$
 \sum_i\lambda_i=0,\qquad
 \sum_i\lambda_i\,d\log(X_\nu+a_{i\nu})=0
                    \quad(1\le \nu\le 6)
$$
in affine coordinates, interpreted as a rational differential on
each projective line including infinity. The zero sum makes the
expression invariant under changes of local trivialization. For
fixed $(\lambda_i)$ each differential is nonzero as a rational
differential, by its distinct poles and residues, hence has only
finitely many zeros. The possible singular points therefore range
in dimension at most $j-2$, whereas the projective label space has
dimension $j-1$. At a point off the common zeros the labels are
determined projectively.

To impose (16), assign the edges of $H$ to columns, a matching in
each column. Five columns already suffice by a one-factorization of
$K_6$ (pair the extra point with $i\in\mathbb Z/5$, and pair
$i\pm1$ and $i\pm2$). Choose the entries so each assigned pair
sums to zero in its assigned column and no other pair sums to zero
there. This is compatible with distinctness over the infinite
algebraic closure in odd characteristic. Take a generic nonzero
label vector $b$ as above. Now solve (16) with labels $t b_i$ by
a formal perturbation of $a$ at $t=0$. Use as variables one entry
of each assigned pair in its column. The Jacobian of the left hand
products in these variables is diagonal invertible there, since
each product has exactly one zero factor and the assignments are
matchings. Thus the coefficients can be solved successively in
powers of $t$. Distinctness persists. The intersection (15) depends
only on the label ratios, so it extends using labels $b$ across
$t=0$. Openness gives the required singular-locus bound over the
Laurent series field and hence on a nonempty open of $\mathcal H$.
This proves the generic assertion in odd characteristic.

### Characteristic two

Here we count singular incidences directly. Fix a point of (15)
off the common zeros. In each column send this point's coordinate
to infinity by a determinant-one change of projective coordinates.
In characteristic two the factors in (15) and (16) are determinants
of the corresponding two-vectors. Write the transformed old vectors
as $c_{i\nu}(U_{i\nu},1)$ and the transformed point coordinates
as $\xi_\nu(1,0)$ using fixed local representatives. None of the
$c_{i\nu}$ vanish. The labels satisfy $b_i=b\prod_\nu c_{i\nu}$
for one common nonzero $b$. Thus
$\prod_\nu(U_{i\nu}-U_{k\nu})=b^2$ on the required edges.
Divide one column by $b^2$ to normalize these equations to
$$
                 \prod_\nu(U_{i\nu}-U_{k\nu})=1.
                 \tag{17}
$$
At infinity, the derivatives of the differences in (15), divided
by the common value, have rows $U_i-U_1$ before this last rescaling.
Hence singularity is equivalent to affine dependence of the $j$
rows in six-space. Column distinctness is preserved.

The original tuple and point are determined by the normalized rows,
the six point coordinates and $b$. Use finitely many charts choosing
the changes of coordinates as rational functions of the point. Invert
the column scaling and the projectivities to recover the original
affine rows, then their scalars $c_{i\nu}$ and labels. Thus it suffices
to prove
$$
 \dim\{\text{column-distinct solutions of (17) with dependent rows}\}
                \le 6j-e(H)-2.                         \tag{18}
$$
Indeed adding seven parameters and subtracting $\dim\mathcal H$
gives $5-j$ as required for the generic singular fiber.

Here are the dimension facts for adding a row with $d$ previous
neighbors $A_i$. Put
$$
 Y_d=\{U\in\mathbb A^6:\prod_\nu(U_\nu-A_{i\nu})=1,\
                                           1\le i\le d\}.
$$
The $A_i$ are column-distinct. Every component has dimension $6-d$
and projects dominantly to any $6-d$ coordinates. To prove this,
fix those coordinates. In the remaining $d$ variables the right
sides become nonzero constants or the system is impossible.
At infinity in $(\mathbb P^1)^d$, one infinite coordinate would
require $d$ distinct finite coordinates to kill the $d$ products.
Thus this affine fiber is projective and finite. The dimension
assertion follows by the number of equations and the finite fibers.
Restrictions avoiding further column coincidences can only decrease
the dimensions.

Call an affine $a$-flat fully projected if projection onto every
$a$ coordinates is an affine isomorphism. Two consequences will be
useful.

* If $a\le d$, a fully projected $a$-flat meets $Y_d$ in a finite
  set. Indeed an infinite coordinate on the projective boundary
  requires $d$ finite coordinates, and any $a$ of those would
  already determine finite values for all coordinates on the flat.
* No component of $Y_d$ lies in an affine hyperplane relation with
  nonempty support of size at most $d+1$, for $d<6$. Select one
  coordinate of the support and $5-d$ outside it. By dominance and
  projectivity of the closure one can send exactly these $6-d$
  coordinates to infinity, since the other $d$ must stay finite by
  the product equations. The relation is then impossible, having
  just one infinite term. In particular no component of $Y_4$ lies
  in an affine flat of dimension at most four, since two independent
  relations yield a nonzero one supported on at most five coordinates.

We measure each drop against the sum of the fiber bounds $6-d$
for successive rows, namely $6j-e(H)$. For $j\le3$, dependence
of three rows costs at least three dimensions since the last lies
on a line and $d\le2$. Two rows are distinct. For $j=4$, if $d\le2$
for the last row, its lying in the span of three affinely independent
rows costs at least two dimensions. If $d=3$, the first three span
a fully projected plane except at cost at least one, since the third
projects dominantly on every pair of coordinates. In the fully
projected case the intersection is finite. Otherwise lying in that
plane still costs at least one more.

For $j=5$, order the rows so the last has $d=3$, choosing an endpoint
of a missing edge. Apart from a drop of at least one, the first four
span a fully projected three-flat. Indeed the first three project
noncollinearly to each triple and the fourth projects dominantly
to any three coordinates since its earlier degree is at most three.
Here and below such generic assertions hold on every component at
the full dimension bound, by dominance for each successive fiber.
Dependence of the first four has already cost two. The fifth meets
a fully projected three-flat in a finite set. For any other three-flat
membership still costs at least one since a defining relation can
be chosen on at most four coordinates. This proves (18) through five.

For $j=6$, take the endpoints of one missing edge last. The first
four have one missing edge. Order its endpoints third and fourth,
so both meet only the first two earlier rows. They range in copies
of $Y_2$. The first four therefore span a fully projected three-flat
$L$ except at cost at least one, and dependence costs at least two
by the preceding bounds. Both remaining rows $a,z$ lie in $Y_4$
for these first four.

Suppose first $L$ is fully projected. Then $a\in L$ costs two.
For $a\notin L$, failure of $\langle L,a\rangle$ to be fully projected
costs at least one, since its bad four-coordinate projection imposes
a hyperplane relation on $a$ supported on at most four coordinates.
Membership of $z$ in the resulting four-flat costs at least one,
and costs two when it is fully projected. Finally if $L$ was already
exceptional, that first drop of one is supplemented by a drop of at
least one for either $a\in L$ or $z\in\langle L,a\rangle$, using
the second consequence above. This proves (18) and completes the
induction in characteristic two.

### From the varieties to mixing on common neighborhoods

Return to rational tuples. The varieties have uniformly bounded
complexity. In particular the bad projective singular-dimension
locus is closed on the column-distinct parameter space by the same
properness argument over $\mathbb Z$. Thus finitely many fixed
equations suffice before the linear change of coordinates.
Use the [bounded-complexity point bound and Lang–Weil estimate,
Tao, Lemma 1 and Theorem 2](https://terrytao.wordpress.com/2012/08/31/the-lang-weil-bound/).
The dimension bound in (15) gives the first line of (14) always,
and for a good tuple the affine equations in the original basis
are defined over $\mathbb F_q$ and geometrically integral. Hence
they give the second line. The bad locus has dimension at most
$7j-e(H)-1$. The point upper bound applies even if the split
equations defining that locus, after the basis change, have
coefficients in the algebraic closure.

For completeness, tuples with a repeated first field coordinate
cost $O(q^{7j-e(H)-1})$ as well. Put a repeated pair first, using
at most $n q$ choices, saving at least a factor of order $q^5$
even if their edge was required. For each later row with $d$
earlier adjacencies use the first line of (14), or $n$ if $d=0$.
This finishes (14).

Put $M_j=np^j$. For $H$ a clique of size one to three or a clique
minus one edge of size two to four, we claim
$$
 \|B[D(U)]\|=o(p M_j)
       \quad\text{except on } o(n^j p^{e(H)})
                    \text{ ordered copies }U\text{ of }H.       \tag{19}
$$
Uniformly the norm is $O(pM_j)$ by (14) on $U$ and on extensions
by one neighbor. For the improvement apply (14) first on $U$,
then on $U$ extended by one and by two common neighbors with no
edge required between the added vertices. All three patterns are
on the list. The exception counts for these extensions are
$O(q^{-1} n^j p^{e(H)} M_j^l)$ for $l=0,1,2$ respectively.
By averaging, outside the exception in (19) we have
$|D(U)|\sim M_j$, degrees $(1+o(1))pM_j$ except on $o(M_j)$ points
of this neighborhood, and codegrees $(1+o(1))p^2M_j$ except on
$o(M_j^2)$ pairs. The corresponding upper bounds with an absolute
constant hold everywhere on distinct tuples.

The off-diagonal entries of $B[D(U)]^2$ are therefore $o(p^2M_j)$
except on $o(M_j^2)$ pairs where they are $O(p^2M_j)$. The diagonal
entries are $O(pM_j)$. Since $p^2M_j\to\infty$, the squared Frobenius
norm of this square is $o((pM_j)^4)$. This proves (19). For the
empty tuple take $D(\varnothing)=V$, where (19) is the global
spectral estimate.

### Three restrictions for a cut of the norm graph

Let $R$ be an ordered host clique of length $l\in\{0,1,2,3\}$.
Call it good if (19) holds on $D(R)$ and, when $l\le2$, also on
$D(R,i,j)$ for all but $o(M_l^2)$ ordered pairs of distinct points
of $D(R)$. Require in addition for $l\le2$ that all but $o(M_l)$
points $x\in D(R)$ give good $R+x$, defining this last condition
backwards from length three. All but $o(n^l p^{\binom l2})$ host
cliques are good at each length. Indeed the pair condition comes
from (19) for a clique of size $l+2$ missing the edge $ij$, and
the last condition follows by averaging since the next scale is
$n^l p^{\binom l2}M_l$. At length zero this proves the empty tuple
is good. All the little-oh tolerances here can be chosen uniformly,
using the square root of each vanishing error fraction at an
averaging step.

Fix good $R$ with $l\le2$, put $W=M_l$ and $D=D(R)$. For any real
matrix $T$ supported on host edges of $D$, with $|T|\le\Gamma$
entrywise, let $T_x$ be the restriction on both sides to $D(R,x)$.
Then
$$
         \sum_{x\in D} C(T_x)
            \le O(p^4W) C(T) + o(p^8 W^5),             \tag{20}
$$
with $C(T)=\operatorname{tr}((TT^\top)^2)$. To prove this fix
distinct $i,j\in D$. Write $V_{ij}=D(R,i,j)$,
$u_{ij}(z)=T_{iz}T_{jz}$ and $c_{ij}=\sum_z u_{ij}(z)$.
The contribution with outer indices $i,j$ is precisely
$$
 \sum_{x\in V_{ij}}\left(p c_{ij}+
                         (B[V_{ij}]u_{ij})_x\right)^2,
$$
since $u_{ij}$ is supported there. Bound this by
$2p^2 |V_{ij}| c_{ij}^2+2\|B[V_{ij}]\|^2 |V_{ij}|$.
We have $|V_{ij}|=O(p^2 W)$. In the second term the norm is
$o(p^3W)$ on good pairs and $O(p^3W)$ on the rest. This gives
(20) off the diagonal. For $i=j$ there are $O(pW)$ possible $x$
per $i$ and the inner sum before squaring is $O(p^2 W)$, by
(14) for $R,i,x$. The total $O(p^5W^4)$ is negligible since
$p^3W\to\infty$.

To finish, repeat the argument [producing a sparse region](#from-the-transfer-to-a-sparse-region)
with $s=5$. It suffices to find a clique across five disjoint parts
of fixed positive proportions whose pairs have discrepancy at most
$\eta p$ about $d_{ij}p$, with $u\le d_{ij}\le1$. On each pair
put $T=G-d_{ij}\Gamma$, extended by zeros. Equation (8) holds here
too by the global norm bound. We explain the constants since
$\eta$ must be chosen before the regularity bound on part sizes.

Keep the parts of equal size $w_0$ (trim at most one point from
equitable parts). After $l$ choices put $W=M_l$. The surviving parts have equal
size $w_l$, a fixed positive fraction of $M_l$, inside $D(R)$
for a good $R$. On each remaining pair require
$$
                 C(T)\le \theta_l^4(pw_l)^4 .
$$
The same proof as (20), summing $x$ only in the next part and
using matrices supported on the corresponding parts, needs
$|V_{ij}\cap X|=O(p^2 w_l)$ in its first term, with an absolute
constant, where $X$ is that next part and $D=D(R)$. A uniform bound from (14)
would have the unwanted ratio $M_l/w_l$ here. Instead use
$\|B[D]\|=o(p M_l)$ and the centered four-cycle bound as follows.

In the derivation of (19) we obtained $C(B[D])=o((pW)^4)$
for typical roots. Include this bound in goodness at the outset.
For the empty root it follows from
$\|B\|^2\|B\|_{\rm F}^2=O(q^6 p n^2)=o((pn)^4)$.
Deleting columns cannot increase $C$, by the sum of squares in
the column Gram matrix. Expanding the Gram matrix of
$\Gamma[D,X]=pJ+B[D,X]$ now gives
$$
 \left\|\Gamma[D,X]\Gamma[D,X]^\top-p^2w_lJ\right\|_{\rm F}
                          =o(p^2 W^2).
$$
Indeed the two linear terms are bounded by
$O(pW)\|B[D]\|$, and the quadratic one by $C(B[D])^{1/2}$.
Thus all but $o(W^2)$ pairs have $|V_{ij}\cap X|\le2p^2w_l$.
For the other pairs use $|c_{ij}|\le |V_{ij}|=O(p^2W)$, so their
whole first-term contribution is $o(p^8 W^5)$. Consequently
$$
     \sum_{x\in X} C(T_x)\le4p^4 w_l C(T)+o(p^8 w_l^5),
$$
where the vanishing error may depend on the fixed part proportion.

For $l<3$, all but $O((\theta_l/u)^2)w_l+o(w_l)$ points of $X$
have at least $up w_l/2$ neighbors in $G$ in each other part.
This follows by applying $\|T\|\le\theta_l p w_l$ and
$\|B[D]\|=o(pw_l)$ to the ones vectors. For each pair among
those other parts, Markov's inequality above shows the proportion
failing $C(T_x)\le\theta_{l+1}^4(pw_{l+1})^4$ is
$O_u((\theta_l/\theta_{l+1})^4)+o(1)$, with
$w_{l+1}=\lfloor up w_l/2\rfloor$. Restriction to any $w_{l+1}$
cut-neighbors on each side can only decrease $C$, by the two Gram
formulas. Also $o(w_l)$ choices fail goodness of the next root.
At $l=3$ there are two parts left and their edge count is at least
$(u-\theta_3-o(1))p w_3^2$ by the operator bounds. Taking
$\theta_3<u/2$, then successively small earlier $\theta_l$,
ensures a successful choice at each stage. Equation (8) supplies
the initial bound with $\eta$ depending only on $u$.
This gives a $K_5$ and hence proves the sparse-region assertion
for norm graph cuts. Finally (14) gives the same global triangle
upper bound used [in counting independent sets](#counting-independent-sets).
This proves the norm graph theorem.

### Samples of the norm graph larger than $q^5\log q$

Let $m/(q^5\log q)\to\infty$ and $\rho=m/n$.
The preceding proof applies on a uniform sample $S$ of size $m$,
or a Bernoulli sample of that expected size, with $n$ replaced by
$m$ and $M_j$ by $m p^j$. Here are the checks for the restrictions.

* The upper bounds in (14) for $j\le5$ survive with the new scales,
  simultaneously for every tuple, by scalar concentration since
  $mp^5\gg\log q$ with diverging ratio. The asymptotics in (14)
  on good tuples also survive for these $j$, now with relative
  error $o(1)$. For example, the extra sampling error can be taken
  of order $(\log q/(mp^5))^{1/4}$ by a union bound.
* For each fixed exceptional family of $o(n^j p^{e(H)})$ labeled
  tuples, its surviving size is $o(m^j p^{e(H)})$ with high probability
  by Markov's inequality. Apply this to the exceptional sets in
  (14) up to $j=5$ and (19) up to $j=4$. Repeating the Frobenius
  argument with the sampled (14) gives the centered four-cycle
  estimates for typical root cliques of lengths one through three,
  since $p^2mp^3\to\infty$.
* For typical four-tuples from (19), apply (4) on the **original**
  $D(U)$ using $L=B[D(U)]$ and squared row norm $O(np^5)$
  from (14). A union bound gives
  $$
    \|B[S\cap D(U)]\|
        \le o(mp^5)+O(\sqrt{mp^5\log n}+\log n)=o(mp^5).
  $$
  The same argument works for (19) at every smaller $j$, with
  $p^5$ replaced by $p^{j+1}$. For the empty root, (4) on the
  whole host gives $\|B[S]\|=o(mp^2)$, enough for (8) and for
  $C(B[S])=o((mp)^4)$ by the Frobenius bound.

These estimates give the same good-root induction and (20).
In particular at $l=2$ the diagonal error there has relative size
$O(1/(mp^5))$. The sparse-region and sampling arguments now prove
(2) in this range. At $m=\Theta(q^4\log q)$ the expected sampled
degree inside a typical fourfold common neighborhood is only of
order $\log q/q$. Both the last variance estimate and that diagonal
error cease to give the needed control.

## Where this leaves the construction

For $W(7,q)$, $Q(8,q)$ or $Q^+(7,q)$, a construction cannot use an arbitrary
subgraph of the full point graph and obtain the required count.
It also cannot rely on an ordinary random sample followed by
coordinated deletion of edges and a bounded loss of vertices.
Condition (3) identifies a geometric feature to avoid. It requires
large cliques that collectively see almost the uniform law on
four-cliques, a stronger condition than the right density and
spectrum. A host of bounded clique number escapes that argument.
For $NG(q,7)$, however, typical common neighborhoods still have
enough mixing for three consecutive restrictions. The full-host
count cannot survive the elimination of five-cliques there either.
The two obstructions give separate tests for future constructions.

# How large can the pool of possible fingerprints be?

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft · [Earlier transfer](shangguan-five.md#a-transfer-criterion-for-a-different-host) · [Fixed rows](../../README.md)

**The fixed-five lower bound remains open here.** The results below
are counting theorems. They give two tests for a proposed host and
a sharp example for the first test. The arguments have not been
formalized or independently checked.

* When a sparse remainder has size comparable to $M$, the set of
  possible fingerprint vertices may have size
  $M\exp(O(\sqrt{\log q}))$. A second greedy scan pays for this
  set. The square root is sharp, up to constant factors in the
  exponent, for deleting the edges between two sets.
* In a graph with the stated mixing bound, one can dispense with
  constructing a list of sparse remainders. It suffices to bound the
  number of vertices adjacent to a large fraction of a test set,
  as in (7) below. A sufficient condition
  uses just common neighborhoods of a fixed number of vertices.
  This step adapts the centered Poisson statistic and successive
  restrictions of [Shangguan, §§4–6](https://arxiv.org/pdf/2612.25127#page=11).
* The tests apply to the projective norm graph $NG(q,7)$, including
  a family of perturbations outside the stated mixing bound. This is
  an example with independent sets of the target scale. It also
  has a genuine [three-color application](#a-three-color-application).

All constants in $O,\Omega,\asymp$ are independent of $q$. Let
$n=q^{O(1)}$, $L=\log q$, $M=n/q^3$, $M/(qL)\to\infty$ and
$k=\lceil A qL\rceil$. The desired estimate is
$$
                 i_k(G)\le (C M/k)^k.                  \tag{1}
$$
Sampling with probability $k/(2CM)$ then gives, with high probability,
$\Theta(k q^3)$ vertices and no independent $k$-set. For $K_5$-free
hosts along a sequence of $q$ with bounded successive ratios this
would yield $R(5,t)=\Omega(t^4/\log^3 t)$ for all large $t$.

## A second scan and a quadratic budget

Suppose that
$$
 \Delta(G[X])\ge c_0 |X|/q\qquad(|X|>C_0M)               \tag{2}
$$
for fixed $c_0>0$ and $C_0\ge1$. Write $u(Z)=\log_+(|Z|/M)$,
setting $u(\varnothing)=0$.

**Lemma 1.** Uniformly over $Z\subseteq V$ and $f\ge0$,
$$
 i_f(G[Z])\le \frac{(C_1 M)^f}{f!}\,
              \exp\{C_2 q(1+u(Z))^2\}.                  \tag{3}
$$

**Proof.** Fix tie breaks. Test the current maximum-degree vertex
for membership in the independent set. If absent, delete it. If
present, record it and delete it with its neighbors. Stop at size
$C_0M$ or smaller. Every recording leaves at most a $1-c_0/q$
fraction. Thus the number $j$ recorded is at most $1+q u(Z)/c_0$.
The unordered recorded set determines every decision up to the stop.
The contribution for $j$ is at most
$$
 \frac{|Z|^j(C_0 M)^{f-j}}{j!(f-j)!}
 \le \frac{(C_0 M)^f}{f!}\binom fj e^{j u(Z)}.
$$
Sum over $j$. One can also use $|Z|^f/f!$ when this is cheaper. $\square$

Now run the same scan on $V$, stopping instead at the first
remainder $R$ with either $r=|R|<M q^{-a}$ or
$\Delta(G[R])\le \eta r/q$, for fixed $a>0$ and $0<\eta<c_0$.
For the fingerprint $F$,
$$
 f=|F|\le B qL,\qquad r\le C_0M,\qquad
 E(F,R)=\varnothing,\qquad I\setminus F\subseteq R .
$$
Here $B$ is independent of $A$, since every recording contracts by
at least $\eta/q$ before the stop. For $r>0$ put
$b=\log_+(M/r)$. The case $r=0$ is impossible for $A>B$.

**Theorem 2.** Use constants uniform in $A$. For each $f,r$ with
$r\ge M q^{-a}$ suppose there is a single public distribution $P$
on sets $Z\subseteq V$. For
every possible fingerprint $F$ with those parameters, suppose some
distribution $Q_F$ supported on $Z\supseteq F$ satisfies
$$
 D_{\rm KL}(Q_F\Vert P)+C_2 q\,\mathbb E_{Q_F}(1+u(Z))^2
                \le C_3 qL(1+b).                       \tag{4}
$$
Use the constant $C_2$ of (3). Then (1) holds for sufficiently large
fixed $A$. Equivalently for this proof it suffices that
$$
 \mathbb E_P[\mathbf1_{F\subseteq Z}
        e^{-C_2 q(1+u(Z))^2}]\ge e^{-C_3 qL(1+b)}.
$$
Only the fingerprints that occur need to pass the test.

**Proof.** The displayed lower bound follows by changing measure
to $Q_F$ and applying Jensen to the exponential, restricting first
to the support of $Q_F$. Conversely use the indicated weight times
$P$, normalized to be a probability, as $Q_F$. Sum the lower bound
over the possible $F$. The integrand summed over $F$ is bounded by
$(C_1M)^f/f!$ by (3), since every fingerprint is independent.
Thus the number of fingerprints is at most
$e^{C_3 qL(1+b)}(C_1 M)^f/f!$. For $r<M q^{-a}$ the crude count
$n^f/f!$ gives this with an enlarged $C_3$, since $b>aL$.

For each $F$ the rest costs at most
$(C_0M e^{-b})^{k-f}/(k-f)!$. Choose $A>B+C_3+1$. Then the
factor $e^{-(k-f)b}$ absorbs $e^{C_3 qL b}$. Sum the binomial
factors over $f$ and allow at most $n$ choices of $r$. The remaining
$e^{O(qL)}$ and $n$ are $e^{O(k)}$, proving (1). $\square$

### How to supply the distribution

A convenient test for (4) is a publicly sampled set $W$. For each
reachable $R$ with $r\ge M q^{-a}$ require probability at least
$e^{-C qL(1+b)}$ of
a choice for which some nonempty $H\subseteq R\cap W$ has
$$
 \frac{|H|}{|W|}\ge e^{-C(1+b)},\qquad
 \#\{v:d_H(v)<c |H|/q\}
       \le M\exp\{C\sqrt{(1+b)L}\}.                      \tag{5}
$$
Here $d_H(v)=|N_G(v)\cap H|$. Choose $\lceil KqL\rceil$ independent
uniform points from $W$ and take $Z$ to be the vertices missing all
these points in their neighborhoods. Empty $W$ may be declared a
failure. For fixed $F$ the successful choice and all draws landing
in the associated $H$ cost $e^{-O(qL(1+b))}$ in probability.
Conditional on this event and $W$, the draws are uniform on $H$,
$F\subseteq Z$, and a union bound leaves only the exceptions in (5)
with probability at least $1/2$ for large $K$. This proves the
weighted test. The procedure generating $Z$ needs no access to $H$.

The earlier [one-scan criterion](shangguan-five.md#a-transfer-criterion-for-a-different-host)
requires an exception exponent $O(1+b)$. Here one pays for the
**independent subsets** of the exceptional pool. Its size alone is
not charged once per fingerprint vertex.

If there are $N$ proposed sets and each $R$ has at least $m$ good
ones, the list costs $\log(N/m)$ by uniform sampling. More generally
one can put nonnegative weights on the proposals, of total mass
$T$, requiring good mass at least one for each $R$. The cost is
$\log T$. Overlap between the $R$'s causes no extra factor. For
example, $O(q)$ common neighborhoods, each of size $O(M/q)$ and
specified by a bounded number of vertices, can be sent as one union
for $O(qL)$ nats. No enumeration of all the subsets of that union
is involved.

### Larger covers for independent or very sparse patches

The same square-root allowance can be made on **both** sides of
the validation. Keep the proposal probability for $W$ and the
exception bound of (5). In place of its ratio condition, take
$t_0=\lceil K qL\rceil$ for sufficiently large fixed $K$ and
require some $H\subseteq R\cap W$ satisfying
$$
 \begin{aligned}
 |W|&\le M\exp(C\sqrt{(1+b)L}),&
 |H|&\ge M e^{-C(1+b)},\\
 |H|&\ge 16t_0,&
 \Delta(G[H])&\le |H|/(16t_0).
 \end{aligned}
$$
In particular this applies to an independent patch of size
$\Theta(M)$. The maximum-degree requirement here is stronger
than the stopping rule for $R$.

Draw a uniform independent $t_0$-set from $W$, declaring failure
if none exists. By greedily extending an ordered set in $H$
there are at least $(|H|/2)^{t_0}/t_0!$ possible sets inside
$H$. By (3) the probability of landing in $H$ is at least
$e^{-O(qL(1+b))}$. Conditional on landing there the set is uniform
among its independent $t_0$-sets.

For any $Y\subseteq H$ of size at least $|H|/2$, every vertex of
$Y$ has inclusion probability at least $t_0/(2|Y|)$ in a uniform
independent $t_0$-set of $Y$. To see this, order the set uniformly.
Given the other positions, any one position is uniform among at
least $|Y|-(t_0-1)(1+\Delta(G[H]))\ge |Y|/2$ possible points.
For a fixed $v$ the probability that the first $t_0-1$ positions
contain $v$ or a neighbor of $v$ is at most
$2(t_0-1)(1+\Delta(G[H]))/|Y|\le 1/2$. Otherwise $v$ is
available in the last position, where its conditional probability
is at least $1/|Y|$. Exchangeability gives the stated lower bound.
Excluding previously missed points preserves uniformity on the
remaining induced graph. Expose successive exclusions of up to
$\lceil c|H|/q\rceil$ neighbors of each vertex meeting the
contact threshold. Its chance of being missed is at most
$\exp(-ct_0/(2q))$. The union bound and (4) now apply as before.

## A test using only edges and common neighborhoods

Here $n\ge c_* q^7$, $p\asymp 1/q$ and $D=\max(1,n/q^7)$.
In particular $D\asymp pM^2/n$ and $D/(pM)=O(q^{-3})$. Write
$e(X,Y)=\sum_{x\in X}d_Y(x)$, allowing overlap.

**Theorem 3.** Suppose a graph satisfies
$$
 \big|e(X,Y)-p\,|X|\,|Y|\big|\le C pM\sqrt{|X|\,|Y|}
                   \quad(X,Y\subseteq V).                 \tag{6}
$$
For some fixed $\delta>0$, integer $h\ge 1$ and constant $C$,
assume the following bound for tests $T$ and thresholds $z$.
$$
 \begin{gathered}
    pM q^{-\delta}\le |T|\le pM L^3,\qquad q^{-\delta}\le z\le1,
    \\
    \#\{v:d_T(v)\ge z|T|\}\le C D z^{-h}.
 \end{gathered}
 \tag{7}
$$
Then (1) holds for every sufficiently large fixed $A$.

It suffices to check (7) for $T$ contained in one neighborhood.
The usual operator bound $\|A_G-pJ\|\le C pM$ implies (6).
The proof of the cover below uses (6) only through the consequence
$$
 \#\{v:|d_X(v)/(p|X|)-1|>t\}\le C' M^2/(|X|t^2)
                  \qquad(X\ne\varnothing,\ t>0),          \tag{8}
$$
obtained by applying (6) separately to the two tails. In particular,
if $|X|\le U/2$, at most $O(M^2 |X|/U^2)$ vertices have
$d_X(v)>pU$, using $t=U/(2|X|)$ when $X$ is nonempty.
Equation (8) implies
(2) and the contact bound in (5), the latter whenever
$|H|\ge M e^{-O(1+b)}$ and $b=O(L)$.

**Common-neighborhood version.** For some fixed $h$ and $\xi>0$,
let a tuple be bad if its $h$ entries have more than $pM q^{-\xi}$
common neighbors. Suppose that for every nonempty $Y\subseteq V$
there are at most
$$
                      C D |Y|^{h-1}                       \tag{9}
$$
bad ordered tuples in $Y^h$. This allows repeats. In particular it
suffices that every $h$ **distinct** vertices pass the bound. It also
suffices to have a sequential test where each accepted prefix of
length less than $h$ has at most $C D$ rejected next vertices, and
each fully accepted tuple passes. A first rejection accounts for
all failures. For $n\asymp q^{10}$ one can therefore allow
$O(q^3)$ rejected extensions per prefix.

To deduce (7), take $Y$ to be the set on its left. For $Y$ nonempty
convexity and (9) give
$$
 |T|(z|Y|)^h\le \sum_{x\in T}d_Y(x)^h
    \le pM q^{-\xi}|Y|^h+C D |Y|^{h-1}|T|.
$$
Take $(h+1)\delta<\xi$. The first term on the right is negligible,
proving (7). The common-neighborhood and test bounds pass to all
subgraphs at the same scales. Mixing must still be checked.

### Proof of Theorem 3

We give the details because the $O(q)$ sample budget when $r\asymp M$
is essential. The issue is to control the covariance of the statistics
on overlapping neighborhoods. In place of a classification of
geometric degeneracies, (7) gives an integrable upper tail.

Fix $0<u<\min(\delta,1)/(100(h+1))$. Take $a=u/4$ in the first
scan. Write $S=R$, $s=r\ge M q^{-a}$, $b=\log_+(M/s)$. Use
$$
 H_y=N_G(y),\quad
 \lambda_y=|S\cap H_y|/(ps),\quad
 \theta_{yz}=|S\cap H_y\cap H_z|/(ps).
$$
Let $d$ be an even integer with $du>20$ and take $\epsilon>0$
small enough that $(1-2\epsilon)^d>.99$. Choose $\eta$ so small
that every $y\in S$ has $\lambda_y\le\epsilon/10000$. We will
describe a set $W$ with
$$
               |W|\le M e^{O(1+b)},\qquad
               |W\cap S|\ge .9s                         \tag{10}
$$
in $O(qL(1+b))$ nats. This will prove (5) by (8).

**Intersection tails.** If $\lambda_y\le L^2$ and
$q^{-20u}\le t\le\lambda_y$, (7) applied to $T=S\cap H_y$
gives
$$
        \#\{z:\theta_{yz}\ge t\}
            \le C D(\lambda_y/t)^h.                      \tag{11}
$$
Indeed $|T|\ge pM q^{-20u-a}$ and $t/\lambda_y\ge q^{-20u}/L^2$,
and $s\le C_0M$. An empty range needs no bound. When
$\lambda_y\le2$, summing the $d$-th powers over
$\theta_{yz}\ge q^{-20u}$ costs $O(D)$ by dyadic intervals,
since $d>h$. For all rows with $\lambda_y\le L^2$ there are at
most $O(D q^{20uh}L^{2h})$ such entries.

**A centered test.** For $0<\rho\le1$ draw $d$ independent lists,
each consisting of a Poisson number of independent uniform elements
of $S$, of mean list length $\rho/p$. Put $I_{yj}=1$ when list $j$
misses $H_y$, and use
$$
 Y_y=\prod_{j=1}^d\frac{I_{yj}-e^{-\rho}}{1-e^{-\rho}},
 \qquad g(v)=\frac{e^{-\rho v}-e^{-\rho}}{1-e^{-\rho}},
 \qquad T_x(W)=\sum_{y\in W\cap H_x}Y_y.
$$
Then $\mathbb E Y_y=g(\lambda_y)^d\ge0$,
$|g(v)|\le2|v-1|$, and $1\ge g(v)^d\ge.99$ for
$0\le v\le\epsilon$.

The covariance of the two normalized factors for $y,z$ in one
list is
$$
 c_{yz}=\frac{e^{-\rho(\lambda_y+\lambda_z-\theta_{yz})}
                 (1-e^{-\rho\theta_{yz}})}{(1-e^{-\rho})^2}
        \le 4\theta_{yz}/\rho.
$$
Thus $\operatorname{Cov}(Y_y,Y_z)$ is the difference between the
$d$-th powers of $g(\lambda_y)g(\lambda_z)+c_{yz}$ and
$g(\lambda_y)g(\lambda_z)$. Each base is at most $4/\rho^2$ in
absolute value. The difference is bounded in absolute value by
$C\rho^{-2d}\min(1,\theta_{yz})$ by factoring or using the trivial
bound. If both $|\lambda-1|\le q^{-u}$, bounding both powers instead
gives $C\rho^{-2d}(q^{-2du}+\theta_{yz}^d)$.

For every $W\subseteq\{y:\lambda_y\le L^2\}$, apart from $o(s)$
vertices $x$ independent of $W$,
$$
 \operatorname{Var}(T_x(W))\le
 C\rho^{-2d}\big[D|W\cap H_x| + (pM)^2 q^{-2u}\big].     \tag{12}
$$
To see this, split the sum into indices in
$P=\{y:|\lambda_y-1|>q^{-u}\}$ and the rest, using twice the sum
of the variances. By (8), $|P|=O(M q^{3u})$. Applying (8) again
with $U=Mq^{4u}$ shows that vertices with $d_P(x)>pM q^{4u}$
number $O(M q^{-5u})=o(s)$. On the rest put $m=pM q^{4u}$.
The contribution from $P$ after stripping the factor $C\rho^{-2d}$
is bounded by
$$
    m D q^{20uh}L^{2h}+m^2 q^{-20u}
                   = O((pM)^2 q^{-2u})
$$
by (11) and $D/(pM)=O(q^{-3})$. Outside $P$, (11) and the
$d$-th power covariance bound give
$O(D|W\cap H_x|+n^2 q^{-2du})$. The last term is negligible
since $n/(pM)=O(q^4)$. This proves (12).

**Preparing the first set.** Choose a sufficiently large constant
$K_0$ and put
$$
 a_0=K_0(1+b),\qquad a_*=3L-K_0(1+b).
$$
If $a_0\ge a_*$ then $n\le M e^{2K_0(1+b)}$ and $W=V$
already works. Otherwise put $P_0=K_1(1+b)$ with $K_1$ large
relative to $K_0$. Take $\lceil P_0/p\rceil$ uniform draws from
$S$. Let $W_0$ consist of the vertices whose neighborhoods receive
at most $\epsilon P_0/2$ hits. There is a choice such that
$$
 \begin{split}
 |W_0|&\le n e^{-a_0},\qquad |S\cap W_0|\ge .99s,
      \qquad \max_{W_0}\lambda_y\le L^2,\\
 \sum_{y\in W_0:\lambda_y>\epsilon}
         \lambda_y(2|\lambda_y-1|)^d&\le 10^{-6}s .
 \end{split}
 \tag{13}
$$
Indeed the expected lost fraction of $S$ is at most $4/10000$
by Markov. For $\lambda_y>\epsilon$ inclusion has probability at
most $e^{-P_0\lambda_y/8}$ by Chernoff. This excludes any value
above $L^2$ with high probability. The expected size is at most
$O(M^2/s)+n e^{-P_0/16}$ using (8) below $1/2$. The first term
is $o(n e^{-a_0})$ since $a_0<1.5L$ and $b\le uL/4$.

For the weighted sum, group $|\lambda_y-1|$ into dyadic intervals
$[t,2t)$. Their sizes are $O(M^2/(st^2))$ by (8). For $t\le1$
the expected contributions sum to $O(e^{-P_0\epsilon/8} M^2/s)$
since $d>2$. Above one the polynomial in $t$ is summable against
$e^{-P_0 t/8}$ with a remaining factor $O(e^{-P_0/16})$. Since
$M^2/s\le e^{2b}s$, Markov and a union bound give (13).

**Successive restrictions.** Starting with $W_0$, suppose
$W_i\subseteq W_0$, $|W_i|\le n e^{-a_i}$ and
$|W_i\cap S|\ge .9s$. Take $a_{i+1}=\min(2a_i,a_*)$ and
$\rho=(i+1)^{-2}$. Let $Z_i=\{y\in W_i:\lambda_y\le\epsilon\}$
and send the integer $z_i=|Z_i|\ge .9s$. Write
$\mu_x=\mathbb E T_x(W_i)$. By (13),
$$
 \mu_x\ge .99 d_{Z_i}(x),\qquad
 \sum_{x\in S}\mu_x\le ps(\epsilon z_i+10^{-6}s).
$$
Hence at most $.001s$ points of $S$ have $\mu_x>pz_i/4$
(take $\epsilon$ small enough), and at most $O(M^2/z_i)$
vertices of the graph have $\mu_x<3pz_i/4$, by (8).

The number of $x$ with $d_{W_i}(x)>3pn e^{-a_i}$ is
$O(M^2 e^{a_i}/n)$ by (8). Since $a_i\le a_*$, this is at
most $.001s$ for large $K_0$. Outside these and the $o(s)$
exceptions in (12), Chebyshev gives
$$
 \Pr(|T_x(W_i)-\mu_x|\ge pz_i/4)
 \le C(i+1)^{4d} e^{2b}(e^{-a_i}+q^{-2u})
 \le e^{-a_i/2}+q^{-u}.
$$
Here $Dp n\asymp (pM)^2$, $a_i=2^iK_0(1+b)$ before termination,
and $i=O(\log L)$. For a sufficiently large fixed odd number of
independent repetitions the median fails this tolerance with
probability at most $e^{-4a_i}+q^{-6}$, by the binomial bound.

Let $W_{i+1}$ consist of all $x\in W_0$ with median below $pz_i/2$.
Retesting $W_0$ avoids accumulating missed points. The expected
loss from $S$ is below $.02s$. The expected size is at most
$$
 O(M^2/z_i + M^2 e^{a_i}/n)+o(s)+n(e^{-4a_i}+q^{-6})
                      < .1 n e^{-a_{i+1}}
$$
for sufficiently large $K_0$, since $n e^{-a_*}=M e^{K_0(1+b)}$.
By Markov there is a simultaneous success with at most ten times
the expected number of draws, $O(\rho q)$.

The lists, their lengths and $z_i$ determine each next set without
knowing $S$. The initial list and all repetitions together take
$O(q(1+b))+O(q)\sum_{i\ge0}(i+1)^{-2}=O(q(1+b))$ entries.
Each takes $O(L)$ nats and the extra integers take $O(L\log L)$
in total. A uniform proposal over records of the permitted length
therefore gives (10) at the required cost. This proves Theorem 3.
$\square$

### Separating the graph from the test relation

The proof allows a useful variation. Use (2) and the second
condition of (5) in the actual graph $G$. For each large stopped
$R$, it suffices to have a subset $S\subseteq R$ of size at least
$c r$ on which an auxiliary graph $B$ has
$\Delta(B[S])\le \eta' |S|/q$ for sufficiently small fixed $\eta'$.
The auxiliary graph must satisfy (6) and (7) with uniform constants,
and its index must cost $O(qL(1+b))$ nats. Use the smaller stopping
exponent $a=u/8$ so $s\ge Mq^{-u/4}$ for large $q$. Encode $s$
and the index, run the proof of (10) in $B$, and validate using
$H=S\cap W$ in $G$. The vertices of $S$ never need to be specified
as a list. Another allowed branch is direct capture by (5). This
permits different explanations for sparse sets in different parts
of a graph.

## An explicit test at the critical order

Let $Q=q^6$, $V=\mathbb F_Q\times\mathbb F_q^*$ and join distinct
$(x,a),(y,b)$ when $N(x+y)=ab$, with $N$ the norm to $\mathbb F_q$.
This is the projective norm graph $NG(q,7)$, of order
$n=Q(q-1)$. By the Alon–Rónyai–Szabó theorem, seven distinct
vertices have at most $6!=720$ common neighbors. See
[Bayer, Mészáros, Rónyai and Szabó, §1](https://arxiv.org/pdf/1908.05190#page=3)
for this input. Thus (9) holds, for example with $h=7$, $\xi=1$.

Here is a direct mixing check. Keep loops temporarily and let $B$
denote the resulting matrix. Every row sum is $Q-1$. Two rows
with the same first coordinate and different labels have disjoint
supports. For $x\ne y$, the ratio $(x+z)/(y+z)$ as $z$ ranges
outside $\{-x,-y\}$ runs through $\mathbb F_Q^*\setminus\{1\}$.
Its norm must equal $a/b$, and the label of a common neighbor
is then determined. Consequently
$$
 B^2=(Q-1)I+(J_Q-I_Q)\otimes
       \left(\frac{Q-1}{q-1}J_{q-1}-I_{q-1}\right).
$$
On the orthogonal complement of the constants the eigenvalues
of $B^2$ are among $0,1,Q$. Removing loops changes the norm by
at most one. Thus (6) holds with $p=(Q-1)/n$ and error at most
$q^3+1=O(pM)$. Theorem 3 gives (1). It also gives (1) for
**every spanning subgraph** satisfying (6) at any
$p'\asymp 1/q$, since (9) persists with room.

For odd $q$, choose $d\in\mathbb F_Q^*$ of nonsquare norm. The set
$$
    P=d\mathbb F_{q^3}\times\{a^2:a\in\mathbb F_q^*\}
$$
uses square labels and is independent. Sums of first coordinates
have norm zero or a nonsquare, since the norm restricted to the
subfield is a square. Its size is exactly $M/2$. Thus
$i_k\ge\binom{M/2}{k}\ge (M/(2k))^k$, matching (1) up to the
constant in the base. The same construction gives many overlapping
examples by varying the one-dimensional subspace over
$\mathbb F_{q^3}$.

There is an elementary five-clique for every $q=7^j$ with $j$ odd.
Use label one and first coordinates
$$
                 1,\quad 2,\quad 3,\quad -2+i,\quad -2-i,
         \qquad i^2=-1,\quad i\in\mathbb F_{49}.
$$
On this subfield the norm to $\mathbb F_q$ is the cube of the
quadratic norm to $\mathbb F_7$. Nonzero sums in $\mathbb F_7$
have sixth power one. The other pair sums have quadratic norm
one or two, whose cubes are one. This example verifies the
count at a natural independent-set scale while exhibiting the
separate clique obstruction.

## The square root is sharp for a deleted rectangle

**Proposition 4.** Let $G_0$ satisfy Theorem 3 and let $P$ be
an independent set of size $m\le M$ with $b_0=\log(M/m)=o(L)$.
Take $U\subseteq V\setminus P$, $|U|=M e^v$, $0\le v\le3L$.

* Delete any edges between $P$ and $U$. If
  $v=O(\sqrt{(1+b_0)L})$, then (1) still holds with changed
  constants.
* Delete all edges between $P$ and $U$. If
  $v/\sqrt{(1+b_0)L}\to\infty$, then (1) fails for **every**
  fixed $A,C>0$.

For example take any $m$ vertices from the subfield patch above
and arbitrary disjoint $U$ of the permitted size. The estimate
below the threshold also holds for arbitrary further deletions
inside $P$ if one starts with a patch that is not independent.

**Proof of sufficiency.** In the edited graph (2) holds by applying
(6) in $X\setminus P$ for $|X|$ sufficiently large compared to $M$.
For the first scan take $a=u/8$ and sufficiently small $\eta$.
If $|R\cap P|\ge r/2$, use $W=P$ and $H=R\cap P$. The exceptional
set in (5) has size at most $|U|+|P|+O(M^2/r)$ by (8) in the original
graph. This is affordable since $b_0\le b+\log 2$.
Otherwise use $S=R\setminus P$ in $G_0$. Its maximum degree there
is at most $2\eta s/q$, so the auxiliary-graph variation gives
(10), with $H=S\cap W$ of size at least $.45r$. Now at most
$|P|+O(M^2/r)$ vertices can have too few neighbors in $H$.
Theorem 2 applies in both cases. One bit distinguishes the branches.

**Proof of necessity.** The argument needs only
$2e(X)\le C_4 |X|^2/q$ for $X\subseteq U$ of size at least $C_5M$.
This follows from (6). At least half the vertices of each such
$X$ have degree at most $2C_4|X|/q$. Starting at $U$, choose one
of these vertices and delete its closed neighborhood, repeatedly.
Each step leaves a fraction at least $1-C_6/q$ for fixed $C_6$.
For $v\to\infty$ take $j=\lfloor c q v\rfloor$ with $c>0$
sufficiently small, also $3c<A/2$. Throughout these steps at
least $M e^{v/2}$ vertices remain, so
$$
          i_j(G[U])\ge (M e^{v/2}/2)^j/j!.
$$
As $m=M q^{-o(1)}\gg k$, appending any $k-j$ points from $P$ gives
$$
 i_k(G)\ge i_j(G[U])\binom{m}{k-j}
     \ge (M/k)^k
           \exp\{\Omega_A(qv^2)-O_A(qL(1+b_0))\}.
$$
This proves the second assertion. The same lower bound holds if
every vertex of $U$ sees at most $m/(2j)$ points of $P$, since
each selected $j$-set still misses at least half of $P$. $\square$

This establishes a necessary condition on *actual independent*
patches when the ambient upper density holds. It does not claim
that every sparse remainder contains such a patch. In the example,
(2), (9) and $\alpha(G)=O(M)$ persist even above the threshold,
yet (1) fails. Below the threshold $v\to\infty$ is possible at
$m=M/2$, although (6) on $P,U$ would require
$\sqrt{m|U|}=O(M)$, which fails. Thus the second scan genuinely
applies outside the mixing theorem.

For these particular edits the **sampling conclusion** survives
even above the threshold. Sample the original graph at a small
constant times $k_0/M$ for $k_0=\lceil A_0qL\rceil$ as in (1).
With high probability fewer than $k_0$ independent vertices can be
selected outside $P$ and fewer than $k_0$ sampled vertices lie in
$P$ by Chernoff. Thus $2k_0$ suffices after the edit too. A failure
of (1) alone cannot rule out a host for sampling.

## What a five-clique-free host would force

Suppose (6) holds and $G$ is $K_5$-free. For a triangle $T$ write
$J_T=\bigcap_{x\in T}N_G(x)$. These sets must be independent.
In fact
$$
 \#\{\text{triangles}\}=(1+o(1))p^3 n^3/6,\qquad
 |J_T|=(1+o(1))p^3 n=\Theta(M)
                   \quad\text{for almost all triangles}.   \tag{14}
$$
To verify this, use relative tolerance $q^{-1/4}$ in (8). All
but $O(nq^{-11/2})$ vertices have degree $(1+o(1))pn$. For each
such $x$, (6) counts $(1+o(1))p^3 n^2$ ordered edges inside
$N(x)$. The exceptional vertices cost at most $O(n^3q^{-11/2})$
ordered triangles. For typical $x$, all but $O(nq^{-9/2})$ choices
of $y$ have $|N(x)\cap N(y)|=(1+o(1))p^2n$ by (8). The atypical
pairs again cost $o(p^3n^3)$ triangles. For each remaining edge,
apply (8) to its common neighborhood. Only $O(nq^{-7/2})$ choices
of the third vertex fail the assertion on $|J_T|$. This proves (14).

If also (7) holds, then for any one such typical $T$ and any fixed
$0<\gamma<1$, at most $O_\gamma(D^3)$ triangles $T'$ satisfy
$$
                       |J_T\cap J_{T'}|\ge\gamma |J_T|.
$$
Indeed every vertex of $T'$ sees at least a $\gamma$ fraction of
$J_T$. Partition $J_T$ into parts of size between $pM/2$ and
$2pM$ (possible for large $q$). Each such vertex sees at least a
$\gamma/2$ fraction on at least a $\gamma/2$ fraction by mass of
the parts. By (7) each part has $O_\gamma(D)$ such vertices.
Averaging gives $O_\gamma(D)$ possible vertices in total.
Consequently greedy selection gives
$\Omega(p^3 n^3/D^3)=\Omega(q^{18})$ typical links with pairwise
intersections below half the smaller size, using e.g. $\gamma=1/5$
and (14).

Thus one should expect many different patches, even after grouping
large overlaps. Their full list costs only $O(L)$ nats per selected
link. A sparse remainder largely inside one of them meets (5) using
that link and (8). Theorem 3 handles remainders not visibly inside
a link as well. The arity condition is sufficient and is not claimed
necessary. The outstanding construction problem is to achieve clique
avoidance and the counting hypotheses in the **same** graph.

## A three-color application

The norm graph gives an unconditional application of the independent-set
count. With the conventions of
[Alon and Rödl, §§3.2–3.4](https://www.math.tau.ac.il/~nogaa/PDFS/arodl4.pdf#page=9),
the following uses two copies of the forbidden graph. It is separate
from the open two-color $K_5$ problem.

**Corollary 5.** For fixed $H$ in the following table,
$$
            R(H,H,K_t)=\Theta_H((t/\log t)^\nu).
$$

| $H$ | $\nu$ |
|---|---:|
| $K_{s,b}$, $s\ge2$, $b>(s-1)!$ | $s$ |
| $C_6$ | $3/2$ |
| $C_{10}$ | $5/4$ |

This includes $C_4=K_{2,2}$ and $K_{7,721}$. The upper bounds follow
by omitting one of the first three colors in Alon and Rödl's
Theorems 3.7(ii), 3.8(ii) and 3.9(ii). We give the lower argument
without a claim of priority.

**Scale check.** For any fixed $w>0$, Theorem 3 holds with
$M=n/q^w$, $n\asymp q^{2w+1}$ and $D=1$. Here $pM\asymp q^w$.
To check the powers in the proof, take
$u<\min(\delta,1,w)/(100(h+1))$ and $du>20+2w$.

* In Theorem 2 the crude charge is now $wLf$ nats. In (12) use
  $D/(pM)=O(q^{-w})$ and $n/(pM)=O(q^{w+1})$. The first term
  involving $m$ after division by $(pM)^2$ is
  $O(q^{-w+4u+20uh}L^{2h})=O(q^{-2u})$.
* Use $a_*=wL-K_0(1+b)$. When a first sample is needed,
  $a_0<wL/2$, so $M^2/s\le M q^{u/4}=o(n e^{-a_0})$.
  The Chebyshev step still has $Dp n\asymp (pM)^2$.
  Increase the fixed median repetition count to replace $q^{-6}$
  by $q^{-2w-2}$. The sample and record lengths are unchanged.

**Graphs.** Use $w=(\nu-1)/2$. For the first line take $NG(q,s)$.
The previous matrix calculation holds with $Q=q^{s-1}$, giving
error $\sqrt Q+1=O(pM)$. The bound of $(s-1)!$ on every distinct
$s$-fold common neighborhood gives (9) with $h=s$, $\xi=w/2$
and also excludes $H$. For $s=2$ this common-neighbor bound is
already in the matrix calculation.

For the last two lines use the polarity graphs in
[Alon and Rödl, §3.4](https://www.math.tau.ac.il/~nogaa/PDFS/arodl4.pdf#page=11).
For $C_6$ use field order $x$ an odd power of two and $q=x^2$.
For $C_{10}$ use $x$ an odd power of three and $q=x^4$.
Their orders are $1+x+\cdots+x^3$ and $1+x+\cdots+x^5$,
respectively, their degrees with loops are $x+1$, and the
nonprincipal absolute spectral bounds are $\sqrt{2x},\sqrt{3x}$.
Thus $p=(x+1)/n\asymp 1/q$ and the errors are $O(pM)$ even
after removing loops. They exclude the stated cycles. Excluding
$C_{2\ell}$ excludes $K_{\ell,\ell}$, so (9) follows with
$h=\ell$, $\xi=w/2$.

**Two copies.** In each case take the graph $G$ and a uniformly
random permutation of it. The expected number of common independent
$k$-sets for $k=\lceil A q\log q\rceil$ is
$$
 \frac{i_k(G)^2}{\binom nk}
  \le \left(\frac{C^2 M^2}{n k}\right)^k
  \le \left(\frac{C'}{\log q}\right)^k
$$
since $M^2/n\asymp q$. Choose a permutation with zero such sets.
Color the first graph red, the remaining edges of the second blue
and all other pairs green. Both red and blue avoid $H$ and green
avoids $K_k$. All the parameter sequences may be taken with bounded
successive ratios. Taking the largest $q$ with $k\le t$ proves
the lower bounds. $\square$

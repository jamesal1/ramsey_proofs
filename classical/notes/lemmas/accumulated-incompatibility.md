# Testing accumulation through saturated links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · Mathematical draft · Factorial gap · [Uniformity down the links](uniform-links.md)

**Result.** A chain of low-contact tests keeps almost all neighbors
of one marked vertex. Equations (12)–(16) show that if the surviving
pools retain a fixed power of $t$ more vertices than a neighborhood,
their density or edge codegrees must incur an excess summing to
$\Omega(\log m)$ across the rows. The order losses alone sum to
at most one. I cannot exclude that excess or force the pools to
stay large. A second result, (4)–(5), bounds a further moment of
common-neighborhood orders with a logarithmic loss. The draft uses
the linked stability inputs and has no independent formal check.

## Proof flow

Fix the top row $m$ before letting $t$ grow. Work on a putative
$K_{m+2}$-free sequence of order $n\sim s_m$ and independence number
below $t$, where $L=\log t$ and $s_j=t^{j+1}/(j!L^j)$. Follow an ordered
clique down to the last nonempty link and expose a common pair of
vertices at different stages. Use the link ceilings and contact
concentration to identify the loss in common neighbors on edges.
Compare that information with the cost of conditioning just once on
an edge. Test both the dependence between different stages and the
role of the terminal independent sets. All estimates are at fixed
depth, with a separate comparison of the limiting constants as the
depth increases.

## A gain of one moment per link

Put $q=L/t$, $p_j=jq$. For $2\le b\le j$ let $X$ be an ordered
$b$-tuple of iid uniform vertices of a row $j$ graph, **including**
coincidences. Put
$$
 F_X=\bigcap_{x\in X} N(x),\qquad
 S_{j,b}=s_jp_j^b,\qquad Z_{j,b}=|F_X|/S_{j,b}.
$$
At the ceiling, under the [contact theorem](uniform-links.md#statements),
$$
 \boxed{\qquad \mathbb E |Z_{j,b}-1|^{j-b+1}=o(1).\qquad} \tag{1}
$$
In particular, for a fixed $a,b\ge2$ with $a+b\le j+1$, the number
of labeled homomorphisms of $K_{a,b}$ is
$(1+o(1))n^{a+b}p_j^{ab}$. This includes all degeneracies, so at
$j\ge3$ the normalized adjacency matrix $A/(np_j)$ has fourth trace
$1+o(1)$. Its top eigenvalue tends to one by the degree estimates,
and the fourth powers of the other eigenvalues sum to $o(1)$.
The new input in (1) is the control of exceptional tuples, even in
the unbounded moment. No speed of contact concentration is used.

**First moment.** The $b=1$ assertion of convergence in mean absolute
error holds by degree saturation. Given the assertion for $b-1$, the
set $B=F_{(x_1,\ldots,x_{b-1})}$ has order $\sim S_{j,b-1}$ with
probability tending to one. Its expected ordered edge count is
$$
 \sum_{uv\in E^\to(G)}
       \left(\frac{|N(u)\cap N(v)|}{n}\right)^{b-1}
 \le O_j(p_j S_{j,b-1}^2)
$$
by the adjacent codegree cap $O(s_{j-2})$. For $b\le j$ we have
$S_{j,b-1}=t^{j+2-b+o(1)}\ge t^{2-o(1)}$. Outside a fraction
$O_j(1/K)+o(1)$ we have the order estimate and
$2e(B)\le Kp_j S_{j,b-1}^2$. The [contact estimate for smaller
subsets](group-capture.md#contact-estimates-on-smaller-subsets)
therefore gives $d_B(x_b)\sim p_j S_{j,b-1}$ in probability, taking
$t\to\infty$ before $K\to\infty$. Since
$\mathbb E|F_X|=\sum_v(d_v/n)^b\sim S_{j,b}$, this proves convergence
in mean absolute error. The argument does not require $B$ to be
independent.

**Moment transfer.** Use the fixed-clique independence input of
[group capture](group-capture.md#contact-estimates-on-smaller-subsets)
in the following weak form. Every $K_{j+2}$-free graph of independence
number below $t$ and order $h\ge t^{3/2}$ has average degree at
least $c_j qh$, for some constant $c_j>0$. Indeed restrict to at
least half the vertices with degree at most twice the mean and
apply the cited bound of order $h\log D/D$ there with
$D=2c_j qh$ if the mean is at most $c_j qh$. Here
$\log D\ge(1/2-o(1))L$ and a small enough $c_j$ is impossible.

We use unnormalized sums divided by $s_j^b$, so that exceptional
links of small order cause no change of convention. For a graph
$G$ satisfying the row exclusions, define
$$
 U_{j,r}(G,T)=s_j^{-b}\sum_{X\in V(G)^b}
       Z_{j,b}(X)^r\mathbf1_{Z_{j,b}(X)>T}.
$$
For $j>b$, $r\ge1$, $T\ge1$, there are positive constants
$C,c$ depending only on the fixed indices such that
$$
 U_{j,r+1}(G,T)
 \le \frac{C}{s_j}\sum_{v\in V(G)}
          U_{j-1,r}(G[N(v)],cT). \tag{2}
$$
Indeed $f=|F_X|>T S_{j,b}$ implies $f\ge t^{3/2}$, so the sum
of $d_{F_X}(v)$ over vertices of $F_X$ with degree at least
$c_jq f/2$ is at least $c_j q f^2/2$. By convexity their $r$th
powers sum to at least $f(c_j q f/2)^r$. For every $v\in F_X$
this degree is exactly the common-neighbor count of $X$ inside
$G[N(v)]$. Also
$$
 \frac{S_{j-1,b}}{qS_{j,b}}=j(1-1/j)^b,\qquad
 s_j^{b} S_{j,b}=s_j s_{j-1}^{b}.
$$
Thus each retained degree passes the threshold in the child with
$c=c_j/[2j(1-1/j)^b]$. Sum over the same tuples in the two orders
to get (2), with $C=c^{-r}$.

In **every** row $j$ graph the full moment
$U_{j,j-b+1}(G,0)$ is bounded by a constant depending only on $j,b$.
For $j=b$ use $\sum_X |F_X|=\sum_v d_v^b$ and the order and degree
caps. At larger $j$ apply (2) at $T=1$ and bound the rest by the
order cap. Now in a ceiling sequence the first moment at $j=b$
has $U_{b,1}(G,2)=o(1)$. Inductively choose a fixed threshold at
each successive level large enough that $cT$ exceeds the preceding
threshold. Almost every link has order $(1+o(1))s_{j-1}$, so its
tail tends to zero by induction, uniformly for a deterministic
tolerance tending sufficiently slowly to zero, by subsequence
selection. The other links cost $o(1)$ by the full moment bound.
Equation (2) proves vanishing of the new tail. On the bounded
part use convergence in probability. This proves (1).

**Internal degrees.** There is a related identity for $2\le b<j$.
With $D_{j,b}=S_{j-1,b}$ we have
$$
 \mathbb E\frac{\sum_{v\in F_X}
         |d_{F_X}(v)-D_{j,b}|}{S_{j,b}D_{j,b}}=o(1),
 \qquad
 D_{j,b}=p_j(1-1/j)^b S_{j,b}. \tag{3}
$$
Recount the sum at $v$ using the first moment in $G[N(v)]$.
The exceptional links contribute negligibly by the uniform
unnormalized first-moment bound above. Consequently the common
neighborhood of $b$ random roots has this mean degree and this
degree concentration in probability. The density constant in units
of $q$ is $j(1-1/j)^b$, exceeding the naive logarithmic target
$j-b$ for $b\ge2$. The excess at $b=2$ is $1/j$.

The last restriction $b<j$ in (3) matters. At $b=j$ the child
has too few powers of $t$ left for the first-moment argument.
Likewise (2) does not improve the critical moment for $j=b$,
where $S_{b,b}=\Theta_b(t)$. In (1) the growth of the available
moment with the row incurs no uniformity claim in $j$.

## One further moment with a logarithmic loss

The [chordal-root proof](simultaneous-factorial-links.md#chordal-roots-and-the-moment-range)
gives the same biclique moment range as (1) and applies more generally
to prescribed edges. The direct recurrence (2) also gives an endpoint
estimate **beyond** that range. For fixed $a,b\ge2$,
$$
 \boxed{\quad a+b=j+2
 \quad\Longrightarrow\quad
 \mathbb E Z_{j,b}^a=o_j(L/\log L).\quad} \tag{4}
$$
Here is the stronger pair estimate underlying (4). For any fixed
$\epsilon>0$,
$$
 \mathbb E\left[ Z_{j,2}^j\log Z_{j,2}\,
               \mathbf1_{Z_{j,2}>1+\epsilon}\right]=o_j(L).
 \tag{5}
$$
In particular even at power $j$, the contribution from pair
codegrees at least $t^\delta$ times the typical value tends to zero
for every fixed $\delta>0$. A failure of convergence of the $j$th
moment must occur strictly between fixed multipliers and polynomial
multipliers.

Start at $j=b=2$, so $S_{2,2}=2t$. For $f=|F_X|\ge4t$ the
fixed-clique independence input gives
$$
 f^2\log(f/t)\le C t\cdot 2e(F_X).
$$
Indeed the mean degree $d$ is at least $f/t-1$ and the half of
the vertices of degree at most $2d$ gives
$t\ge c f\log(2d)/(2d)$, with a smaller constant covering bounded
$d$. In this row
$$
 \sum_{X\in V(G)^2}2e(F_X)=
 \sum_{uv\in E^\to(G)} |N(u)\cap N(v)|^2=O(s_2^2 tL).
$$
At saturation [terminal pair incidence](simultaneous-factorial-links.md#two-vertices-from-a-terminal-independent-set)
gives $2e(F_X)/(2tL)\to1$ in mean absolute error. In fact this
case follows directly by summing pair codegrees in each triangle-free
link, using the contact theorem for its independent neighborhoods.
Since $f>4t$ has probability $o(1)$, its share of the edge sum is
$o(1)$. This proves (5) at the first level. Without saturation it
proves $O(L)$ in place of $o(L)$ with sums normalized by $s_2^2$.

For the induction integrate (2) with $b=2$, $r=j-1$ and measure
$dT/T$ over $T\ge1$. The left side is exactly the $s_j^{-2}$-sum
of $Z_{j,2}^j\log_+ Z_{j,2}$, with zero contribution at zero.
On the right a fixed threshold shift only costs a bounded multiple
of the full child moment of order $j-1$. This moment is $O_j(L)$
in any child by the corresponding logarithmic bound and the order
cap, and is $o_j(L)$ in a saturated child. This proves the two
claims by the same typical-link and exceptional-link argument as
in (2).

Split the full pair moment at $Z_{j,2}=\sqrt L$. The lower part
costs $O_j(\sqrt L)$ by the bounded $(j-1)$st moment. On the upper
part use (5) divided by $(\log L)/2$. This gives (4) at $b=2$,
and $O_j(L/\log L)$ without saturation under the same unnormalized
convention. Now for *any* graph the $s_j^{-b}$-normalized moment
of order $a$ equals the $s_j^{-a}$-normalized moment of order $b$
with the two sides reversed. Both are the homomorphism count divided
by $s_j^{a+b}p_j^{ab}$. This gives (4) at $j=b$, $a=2$ for each
$b$. Apply (2) once per further level, at $T=1$, bounding the
part below the threshold by the order cap. The simultaneous
$O_j(L/\log L)$ bound for arbitrary links handles the exceptional
links at every step. This proves (4).

This argument uses the independence cap **inside** the exceptional
intersections even at the last rank. At order $Kt$ it buys only
$\log K$ in the numerator. The loss in (4) allows, for instance,
subpolynomial codegree spikes contributing a fixed excess to the
endpoint moment.

## The same pair at every depth

There is a genuine bounded information budget for the following
experiment. Fix a top row $m\ge2$ and sample a uniform ordered
$(m-1)$-clique $C$. Let $G_j$ be the link of the first $m-j$
vertices, so $H=G_1$ is triangle-free. Choose $x$ uniformly in $H$.
For each $2\le j\le m$ choose an independent set
$$
 I_j\subset N_{G_j}(x),\qquad |I_j|\sim t.
$$
The rule can use the *entire host graph*, the first $m-j$ roots and
$x$, but no later roots. For example take a largest independent set
in that link, breaking ties by a fixed order. Take arbitrary defaults
if a sample is impossible. The prescribed size holds with probability
$1-o(1)$ because the link is typically at its ceiling, and applying
the preceding factorial bound with threshold $(1-\epsilon)t$ there
gives the lower bound for each fixed $\epsilon>0$. The common
neighborhood of a maximum-size clique there need not be used.
Independent coins at each level are also allowed.

Compare two laws with these same initial choices.

* Under $Q$, draw $y$ uniformly in $H$.
* Under $P$, draw $y$ uniformly in $N_H(x)$.

On exceptional empty neighborhoods use the $Q$ convention for $P$.
With $K_j=|I_j\cap N(y)|$, simultaneously for all $j$,
$$
 \frac{K_j}L\ \xrightarrow[Q]{\mathbb P}\ j,\qquad
 \frac{K_j}L\ \xrightarrow[P]{\mathbb P}\ j-1. \tag{6}
$$
In fact the common density tilt is exactly
$$
 \frac{dP}{dQ}=\frac{|H|}{d_H(x)}\mathbf1_{xy\in E(H)}
 \quad(d_H(x)>0),\qquad
 D(P\Vert Q)=(1+o(1))L . \tag{7}
$$

**Checking the two marginals.** Under $P$ the full law of the
ordered roots and $(x,y)$ is within $o(1)$ in total variation of a
uniform ordered $(m+1)$-clique. Indeed both terminal extension
counts have their prescribed orders on typical prefixes, with
matching upper ceilings everywhere. Equivalently one first draws a
uniform $(m-1)$-clique, then a uniform edge in its link, then changes
the degree-biased first endpoint to uniform at $o(1)$ cost.
Permute the clique to put $x,y$ immediately after the prefix at
level $j$. Thus at that level one can use an asymptotically uniform
prefix and a uniform edge of $G_j$. Now apply the contact theorem
in $G_j[N_{G_j}(x)]$.

Under $Q$, forget one last root $z$ at a time. In a typical
parent $J=G_i$ of order $\sim s_i$, choosing uniform $z$ followed
by iid $x,y$ in $N_J(z)$ is within $o(1)$ of choosing a uniform
triple with those incidences. Indeed the latter biases $z$ by
$d_J(z)^2$ and degree saturation with the ceiling controls that
bias in total variation. Its endpoint law is the uniform product
law tilted by the pair codegree. This costs $o(1)$ by mean absolute
pair concentration. The prefix law may itself be taken uniform at
every fixed stage by the extension ceilings. Applying this one-step
argument to successive *marginals*, at each step forgetting the
extra root, proves the earlier product laws. This is why the choices
of $I_j$ must ignore later roots. Apply the contact theorem in
$G_j$. In both experiments a union bound over the fixed number of
levels gives (6). Equation (7) follows upon conditioning on the
initial choices, since $|H|\sim t^2/L$, $d_H(x)\sim t$ typically,
and $\log |H|=O(L)$ even in exceptional nonempty links.

## How much dependence is necessary?

Fix a sequence of tolerances $\epsilon_t\downarrow0$ sufficiently
slowly that the edge assertions in (6) all hold within $\epsilon_t$.
For fixed initial data let
$$
 B_j=\{y\in H:|K_j/L-(j-1)|\le\epsilon_t\},\qquad
 B_{\le i}=\bigcap_{2\le j\le i}B_j,\qquad B_{\le1}=H .
$$
With probability $1-o(1)$ over the initial data, $B_{\le m}$
contains $(1-o(1))t$ neighbors of $x$, while each $B_j$ has size
$o(|H|)$. This follows by averaging the two errors in (6) separately
and using degree saturation. Put
$$
 a_j=\frac1L\log\frac{|B_{\le j-1}|}{|B_{\le j}|}.
$$
On these data all $a_j$ are defined, and
$$
 a_j\ge0,\qquad
 \sum_{j=2}^m a_j\le1+o(1). \tag{8}
$$
The same bound holds in every order of intersection, and even for
a bounded list of choices at each level. It holds pointwise on the
good initial data. No convergence for very small probabilities is
being inferred from total variation here.

For comparison let
$$
 h_j=1-(j-1)\log\frac j{j-1},\qquad
 H_m=\sum_{j=2}^m h_j=m-1+\log((m-1)!)-(m-1)\log m .
$$
This is the lower-tail rate for a Poisson variable of mean $jL$ near
$(j-1)L$, by the factorial formula, provided the window contains a
nearest integer. Also $h_j\ge1/(2j)$ by integrating
$-\log(1-u)\ge u$ over $0\le u\le1/j$ and multiplying by $j$.
For every fixed $\eta>0$, (8) gives
$$
 \sum_{j:\ a_j\ge\eta h_j} h_j\le(1+o(1))/\eta. \tag{9}
$$
Consequently almost all the harmonic mass of levels must have a
conditional rarity exponent less than $\eta h_j$ in the iterated
limit. First take $t$ large for each fixed $m$, then let $m$
increase. In particular $H_9=8+\log(8!)-8\log9>1$.
The Poisson upper bounds on these **conditional** probabilities
cannot all hold even at $m=9$. Unconditional Poisson rates for
one test at a time give no such conclusion.

The same calculation has a form without windows. Set
$\theta_j=\log(j/(j-1))$. On typical initial data,
$$
 \boxed{\quad
 \frac1{|H|}\sum_{y\in H}
     \prod_{j=2}^m \exp\{L-\theta_j K_j(y)\}
       \ge t^{H_m-1-o(1)} .
 \quad} \tag{10}
$$
Indeed restrict the sum to the neighbors meeting all the tests.
Independent Poisson counts at the product means would give one
on the left in expectation. For actual graphs (10) is necessary
even when the independent sets are picked to minimize this
expectation, subject to the stated restriction on later roots.

## Charging the surviving pools in their own links

The experiments above leave open whether the same hidden edge could
explain all the observations. There is a stronger test using the
independence cap again on the *successive pools*. A non-summable
price occurs while the pool is polynomially larger than a
neighborhood. The alternatives to paying that price are excess
density, concentration of the triangles on edges, or approaching
the neighborhood size exponent.

Use the same initial data as in (6), now working downwards in $j$.
In $G_m$ put $U_m=V(G_m)$. At level $j\ge2$ take
$$
 W_j=\{y\in U_j\setminus(I_j\cup\{x\}):
    |N(y)\cap I_j|\le(j-1+\epsilon_t)L,\quad
    |N_{G_j}(x)\cap N_{G_j}(y)|
        \le (j-1+\epsilon_t)q s_{j-1}\}.
$$
Put $U_{j-1}=W_j\cap V(G_{j-1})$. This uses the next root only
after the current test. With high probability, at every fixed
$j\ge2$,
$$
 |W_j\cap N_{G_j}(x)|\sim s_{j-1},\qquad
 |U_{j-1}|\le t^{o(1)}q|W_j|. \tag{11}
$$
For the first assertion draw an auxiliary uniform neighbor $y$ of
$x$ in $G_j$. The prefix, $x$, $y$ are within $o(1)$ of a uniform
ordered clique of that length. Forgetting any later roots back to
level $k\ge j$ gives a typical oriented edge in $G_k$. The contact
test there follows as in (6), the codegree test from the row ceiling.
The chance of landing in $I_k$ is $o(1)$, since $s_{k-1}\gg t$.
Take the tolerances slowly and average out the auxiliary neighbor.
For the second assertion, the next root has the uniform law in
$N_{G_j}(x)$ up to $o(1)$ in total variation for the joint law
with the past, by putting $x$ first in the uniform clique. The
conditional mean of $|U_{j-1}|$ in that uniform experiment is at
most $(j-1+o(1))q |W_j|$ on the typical degree event, by the
codegree test. Use Markov at factor $L$ before transferring back.
No comparison of expectations of unbounded functions using total
variation is required.

For paths meeting these estimates put
$$
 u_j=\frac{\log(s_j/|U_j|)}L,\qquad
 a_j'=\frac{\log(s_j/|W_j|)}L,\qquad
 D_j=\frac{2e(W_j)}{q|W_j|^2},\qquad
 b_j=\frac1{2L}\log_+\!
   \left(\frac{\sum_{vw\in E(G[W_j])}
         |N(v)\cap N(w)\cap W_j|^2}{|W_j|^4 q^5}\right).
$$
Use $\log_+ z=\max(0,\log z)$ with value zero at zero. The prime
distinguishes this pool exponent from the earlier $a_j$ measured
in $H$. Use the same symbols for subsequential limits, allowing
$D_j=+\infty$. We have
$$
 0=u_m\le a_m'\le u_{m-1}\le\cdots\le u_2\le a_2'\le1 .
$$
Indeed $s_{j-1}=p_j s_j$ and (11) bounds the changes of order
in the projection. Define
$$
 \delta_j=a_j'-u_j,\qquad
 g_j=(D_j-j+u_j)_+ +2b_j.
$$
Then the following necessary inequality holds at every level.
$$
 \boxed{\qquad
 \delta_j+g_j\ \ge\ \frac{(1-a_j')^2}{8(j-1)}.
 \qquad} \tag{12}
$$
In particular $\sum_j\delta_j\le1$. For any fixed $\sigma>0$,
the levels leaving order at least $t^{j+\sigma+o(1)}$ must satisfy
$$
 \sum_{j:\,a_j'\le 1-\sigma} g_j
 \ge \frac{\sigma^2}8
      \sum_{j:\,a_j'\le 1-\sigma}\frac1{j-1}-1 . \tag{13}
$$
This test has no assumed distribution of the low-contact classes
and no stochastic independence of the tests at successive levels.

### A deletion estimate for the proof of (12)

Here are the details of the polynomial margins. Let $J$ have
$M\le t^{O(1)}$ vertices, $\alpha(J)\le t$, mean degree at most
$U=t^{d+o(1)}$ with fixed $d>1$, maximum edge codegree at most
$U t^{-\gamma}$ with fixed $\gamma>0$, and
$$
 6T(J)/(M U^2)\le t^{-1+\beta+o(1)},\qquad 0\le\beta<1 ,
$$
where $T$ counts triangles. Then
$$
 \alpha(J)\ge(d-\beta-o(1))ML/U. \tag{14}
$$
Use the [two-hit proof](two-hit.md#target-and-clock). For clarity,
the changes needed to use the smaller margins are given here.
Write $H_0=\log U$, use $F=U(1+1/H_0)$, stop at
$w=\tfrac12\log(4H_0)$ or clock
$X=(d-\beta-\zeta)L$ for an arbitrary small fixed $\zeta>0$.
Take $0<\tau<\min(\zeta/4,(d-1)/2)$ and use the moving cap
$$
 B(r)=C\max\{U t^{-\gamma}e^{-r},t^{1+\tau}\}
$$
with fixed $C\ge8$. When the first part is active,
$B/D\le O(\sqrt{H_0}\,t^{-\gamma})$, where $D=F e^{-r-w}$ is
the target degree. For a monitored set of size $s\ge B/2$, the
[two-hit inequality](two-hit.md#two-random-hits) can use $k$
independent moves from the same size-biased law. In its notation
$\mathbb E Z\ge s\theta^k$ by convexity, and
$(\mathbb E Z)^2\le t\mathbb E Z+ts^2((B+2)/D)^k$. Thus
$$
 \theta\le (t/s)^{1/k}
     + t^{1/(2k)}\sqrt{(B+2)/D}.
$$
Fix $k>2/\gamma$. This is polynomially small until the moving
part ends. With power $R=\lceil A L\rceil$, the ratio drift above
half the cap is at most $R^2\theta$ times the ratio power, and
below half it is at most $R2^{-R}$. Freeze as in the linked proof
at first crossing or the end of the moving part. The union bound
over all original edges costs at most
$M^2(C^{-R}+RX2^{-R})\exp(o(1))$, smaller than any prescribed
inverse power by choosing $A$ sufficiently large. After the moving
part the cap is constant and counts can only decrease.

In [the triangle estimate](two-hit.md#controlling-triangles) use
$b=\log(F/(Ct^{1+\tau}))-\tfrac12\log(4H_0)$, which is positive
eventually. Up to $\min(b,X)$ the integrated $3B/D$ is bounded.
After $b$ use the second inequality there. The transformed triangle
quantity $6\mathbb E T_r\,e^{3r}/(MF^2)$ is at most
$$
 t^{-1+\beta+o(1)}\exp((r-b)_+)
$$
throughout, choosing the preceding inverse power to absorb bad paths.
The bound is polynomially small since $X-b=(1+\tau-\beta-\zeta+o(1))L$.
The polynomial-in-$L$ factors in the quadratic potential therefore
cost $o(1/H_0)$, and so does the degree term $O(e^X/F)$. As in
[the quadratic potential](two-hit.md#the-quadratic-potential) this
excludes a $w$ stop and earns $MX/F$ in expected selections. Send
$\zeta$ to zero, proving (14).

### Sampling a low-contact pool

Fix a level with $a=a_j'<1$, finite $D_j$ and $b=b_j<1/2$.
The other cases of (12) are immediate. Write $W=W_j$, $N=|W|$,
$c=j-1$, $h=(1-a)/4$ and $z=t^{-h}$. We prove
$$
 D_j\ge (j-a-h-b)\,e^{h/c}. \tag{15}
$$
Apply [equalized contact sampling](uniform-links.md#a-contact-estimate-for-higher-rows)
to $I_j$ and $W$. Retain each point of $I_j$ with probability
$r=e^{-h/(c+\epsilon_t)}$, and keep $y\in W$ only if all its contacts
are retained, then thin independently by a factor
$z/r^{|N(y)\cap I_j|}\le1$ to give marginal $z$.
Call the sampled pool $V$. Then
$\alpha(V)\le (e^{-h/c}+o(1))t$ with high probability, by adding
the unretained independent vertices.

For order concentration the number of pairs sharing a contact is
at most $O(N L s_{j-1})$ by the degree cap. Their joint inclusion
probability is at most $z$, so
$\operatorname{Var}|V|/(zN)^2\le O((1+L s_{j-1})/(zN))=o(1)$.
The number $M_*$ of edges sharing a contact is at most
$O(N L s_{j-2})$, by applying the edge codegree cap to the edge
from one endpoint to a contact. Thus
$$
 M_*\le N^2q\,t^{-1+a+o(1)},\qquad
 \mathbb E\,2e(V)\le z^2 N^2 q(D_j+o(1)).
$$
Cauchy and the definition of $b$ bound the total triangle count
in $W$ by $N^3q^3 t^{b+o(1)}$. Counting only triangles with a
shared-contact edge gives the stronger bound
$N^3q^3 t^{b-(1-a)/2+o(1)}$ by using $M_*$ in the first
Cauchy factor. The other triangles survive with probability $z^3$.
The marked ones cost at most $z$, whence
$$
 \mathbb E T(V)\le (zN)^3 q^3 t^{b+o(1)}
$$
because $2h=(1-a)/2$. For any $D_0>D_j$ we can therefore realize
the typical sizes and the cap on $\alpha(V)$ together with mean
degree at most $U=D_0 zNq$ and triangle count at most the displayed
bound with an extra factor $L$. Use Markov for the edge count with
a fixed intermediate coefficient and for the triangle count with
a diverging multiplier. Here $d=j-a-h>1$, the inherited maximum
edge codegree is at most $U t^{-1+a+h+o(1)}$, and the normalized
triangle count is at most $t^{-1+b+o(1)}$. Apply (14) and send
$D_0$ down to $D_j$. This proves (15).

Finally $e^{h/c}\le2$ and
$$
 (j-a-h)e^{h/c}-(j-a)
 \ge \frac{h(1-a-h)}{c}
 =\frac{3(1-a)^2}{16(j-1)} .
$$
Since $j-a=j-u_j-\delta_j$, this proves (12), with slack.

**A single-level consequence without a second-moment assumption.**
For any independent $I$ of size $\sim t$ in row $j\ge2$, consider
any $W$ outside $I$ with at most $(j-1+o(1))L$ contacts per vertex
and $2e(W)\le(j+o(1))q |W|^2$. Then
$$
 |W|\le s_j\,t^{-1/(26j)+o(1)} .
$$
Indeed set $U_j$ to the full graph and use $u_j=0$ when the graph
is at the ceiling. More generally use $s_j$ itself as the reference
order. Neither (14) nor the sampling proof of (15) requires saturation
of the host. If $|W|=s_j t^{-a+o(1)}$ with $0\le a<1$, the inherited
edge codegree bound $O(s_{j-2})$ gives $b_j\le a$ by summing over
the edges. Hence $3a\ge (1-a)^2/(8(j-1))$, which implies
$a\ge1/(24(j-1)+2)$. This proves the stated weaker bound, with
the cases $a\ge1$ immediate. In particular a test whose low-contact
pool is as large as $s_j t^{-o(1)}$ must produce a genuine density
increase even if that pool has vanishing relative order.

### How close to a neighborhood?

If $g_j=0$ for $i\le j\le m$, (12) gives the explicit bound
$$
 1-a_i'\ \le\
 \left(1+\frac1{16}\sum_{j=i}^m\frac1{j-1}\right)^{-1}. \tag{16}
$$
Indeed with $s=1-u_j$, $w=1-a_j'$ we have $s-w\ge w^2/(8(j-1))$.
When $w\ge s/2$ and $w>0$, $1/w-1/s\ge1/(16(j-1))$.
When $0<w<s/2$ the increase is at least one, and $w=0$ gives
the conclusion directly for all later steps. Sum in descending
order, using (11). This is an iterated limit. For every fixed
$i$ and $\epsilon>0$ a sufficiently large fixed starting row
makes $|W_i|\le t^{i+\epsilon+o(1)}$ in this branch.

One can test how many different lists are needed there. In one
typical row $i$ suppose candidate lists $W(x)$ have order at most
$t^{i+\epsilon+o(1)}$ and include all but $o(s_{i-1})$ neighbors
of $x$ for almost all $x$. Take $0<\epsilon<1$. Suppose a positive
fraction of $x$ could be divided into disjoint independent classes
of size $t^{\rho+o(1)}$, $\epsilon<\rho\le1$, with the same
list throughout each class. This is impossible. Apply
[group capture](group-capture.md#a-statement-for-arbitrary-groups)
to those classes with $r=t^{1+\eta}/n_i$, where $n_i$ is the
row order and $0<\eta<\rho-\epsilon$. The total target size is
at most $n_i t^{i+\epsilon-\rho+o(1)}=o(n_i/r)$, while the lists
must capture a positive proportion of the edges. Equivalently the
rows attaining (16) cannot admit this repetition. To apply the
claim to our paths fix the ordered prefix defining $G_i$ and use
all possible next choices of $x$. The joint prefix and $x$ law is
within $o(1)$ of uniform prefix and uniform vertex. Thus if the
hypotheses hold with high path probability they apply to almost
all vertices of almost every such link by averaging. Merely finding
one path at which the lists are small is insufficient.

## Controls, limitations and the next test

A single binary latent variable already shows why marginal
lower-tail asymptotics would be insufficient for (8). Take
$B$ Bernoulli with parameter $q=L/t$. Given $B$, draw independent
counts $K_j$ of Poisson means $(j-B)L$. Conditioning on $B=1$
costs $\log(1/q)$. The version before conditioning and that after
conditioning have exactly the two probability limits (6).
For any fixed subcollection $J$ the probability of passing the
windows on $J$ in the unconditioned model is
$$
 t^{-\min(1,\sum_{j\in J}h_j)+o(1)}
$$
for slowly vanishing windows containing the typical conditioned
counts, by Stirling and conditioning on the bit. In particular the
one-test rates have their Poisson values, even though (10) and
(9) hold. This is a model of counts only. There is no incidence
structure or independence cap in it.

The actual graph condition (12) still permits immediate collapse
onto the true neighborhood. In the scalar tests put $a_j'=1$ at
every level, $u_m=0$ and $u_j=1$ thereafter, $D_j=j-1$, $b_j=0$.
These are precisely the order and density constants of
$N_{G_j}(x)$, whose internal edge codegrees are at most the
required scale by clique exclusion and the lower row ceilings
(or zero at $j=2$). They obey (12)–(16). A second escape is excess
density. For example at a fixed $a\in(0,1)$ the values
$u_j=a_j'=a$ after the first step and $D_j=j$, $b_j=0$ satisfy
(12) for large $j$, with no shrinking on those steps. The general
moment estimates (1) and (4) average over unconditioned tuples and
do not imply the small $g_j$ required in these conditioned sets.

A sufficient new target would be to choose the witnesses so that
$W_2$ contains $t^{2+\sigma}$ candidates for some fixed
$\sigma>0$ at arbitrarily large fixed depths, with
$\sum g_j=o(\log m)$ on the same good paths. Equation (13)
would contradict this. One can replace the second requirement by
an upper bound strictly below $(\sigma^2/8)\log m-O(1)$ with
a fixed coefficient gap. A different target in the small-list
case is to force the repetitions just excluded. Neither property
follows from independent-set size or the currently available
macroscopic cuts.

An attempted shortcut would maximize the usual vertex reward
$2x_v\sqrt{\log(c/x_v)}$ separately at each vertex, with
multilinear edge and higher clique penalties. At an interior
maximum the one-vertex loss is $x_v/\sqrt{\log(c/x_v)}$.
The sum of these single losses on a maximum-$x$ pivot's neighbors
is at most one from the edge part of the stationarity inequality.
But a penalized clique with just two vertices hit by the pivot
already creates a joint-deletion correction. The whole clique
need not extend by the pivot, so the next clique penalty does
not directly control that correction. No multiscale inequality
from this argument is assumed here.

Thus the extra moment and the harmonic conditional obstruction
are necessary conditions in the draft. An unconditional strict
gain on a fixed row remains open.

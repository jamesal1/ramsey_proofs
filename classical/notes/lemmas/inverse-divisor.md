# Tracking a common neighbor while exposing a clique

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Inverse argument](explore-inverse.md) · [Clique entropy](clique-entropy.md) · [Previous divisor](entropy-divisor.md) · [Growing divisor](growing-divisor.md)

**Paper draft.** Conditional on the earlier clique moment, entropy and
deletion drafts. Natural logarithms throughout. The improvement is in
the constant multiplying the logarithmic divisor.

## Result

Write $Q(k,t)=\binom{t+k-2}{k-1}$ and
$A_k=\log(t/(k^{3/2}\log t))$. As $k,A_k\to\infty$,
$$
 \boxed{R(k,t)\le
 \left\lceil Q(k,t)(2.85/A_k)^{k-2}\right\rceil .} \tag{1}
$$
For $t\le k^3$ use the stronger
$$
 \begin{aligned}
 z_j&=A_j/\log(t/j),\\
 c(z)&=1.425+.575z+\sqrt{(1.425+.575z)^2-4z},\qquad
 P_j=A_j/c(z_j),\\
 R(k,t)&\le\left\lceil Q(k,t)P_k^{-(k-1)}\right\rceil .
 \end{aligned} \tag{2}
$$
The [earlier entropy estimate](entropy-divisor.md) has $3.08$
and $1.54+.46z$ in the corresponding formulas. For $t\sim k^{1.88}$
the new divisor exceeds $.140\log k$ eventually. Indeed the limiting
$z$ is $19/44$, where $c(z)<19/7$ by the quadratic test below.
The previous asymptotic coefficient is about $.1321$.

**Stronger version.** The [asymmetric estimate](#a-smaller-charge-for-the-clique-vertex)
below replaces $2.85$ in (1) by **$2.81$** and $1.425+.575z$
in both places in (2) by $1.405+.595z$. At power $1.88$ the divisor
then exceeds $.141\log k$ eventually, by substituting $z=19/44$
and checking that the larger root is below $380/141$.

**Proof flow.** A candidate failure of the deletion step would supply
a dense rectangle. Test its clique links by counting a clique together
with several common neighbors, as in the [inverse proof](explore-inverse.md#a-single-rank-controls-the-earlier-links).
The previous upper bound on this count charged the entropy of the
clique and used the link cap separately for all the common neighbors.
Here weight the clique by the number of choices for those neighbors.
As its prefix grows, track the entropy of one neighbor as well as
that of the next clique vertex. Any extra loss of entropy in the next
vertex can help reduce the deficit of the neighbor. Retain just enough
of the terminal neighbor deficit to pay for that trade. Iterate the
resulting rectangle estimate in links, then apply the existing
growing-divisor induction. In an avoiding graph the independent count
is already zero, so no preliminary thinning of the rectangle is needed.

## The joint count

Use the [clique entropy setup](clique-entropy.md#setup-and-statement)
with $h=j/t$, $L=\log(1/h)\to\infty$, $t\le j^4$,
$M_s=M h^s$, $\log M\ge jL$, and link caps $M_s$ through
$s\le(1-1/2048)j$. The graph has independence number at most $t$.
Inside the link of an $s$-clique let $m=j-s$, and take nonempty
sets $U,V$ in it, possibly overlapping. Put
$$
 D_U=m^{-1}\log(M_s/|U|),\quad D_V=m^{-1}\log(M_s/|V|),
 \qquad W=\log(p(U,V)/h),
$$
using open adjacency. We need only $m\ge j/1024$ and
$D_U,D_V=O(L)$ when testing violations. Zero density is harmless.
Set $E=1$ in two colors. We keep $E\ge1$ explicit to show tolerance
to uniform errors as in the [color moment](color-moment.md#sampling-and-entropy).

Let $r=\lfloor am\rfloor$, $l=\lfloor bm\rfloor$, with $0<a\le1/2$
and $b>0$ in fixed compact subintervals. Count configurations
$(X_1,\ldots,X_r,Y_1,\ldots,Y_l)$ where the $X$ form an ordered
clique in $V$ and all $Y$ lie in $U$ adjacent to every $X$. Repeated
$Y$ are permitted. Denote their number by $Z$. Provided
$$
 (1-a-b)L+bW-D_V\ge K E \tag{3}
$$
for a sufficiently large absolute constant $K$, we have
$$
 \log Z\ge r\log |V|+l\log |U|
 -\left(\binom r2+rl\right)L+rlW-O(m^2E). \tag{4}
$$
Indeed $Z/(|V|^r|U|^l)$ is the expected ordered clique probability
retained by $l$ independent uniform centers. Use the lower side of
[center sampling](sparse-clique-moment.md#sampling-centers) before
bounding common links. The atom test (3) and the log coefficient
calculation are exactly the [sampling step](clique-entropy.md#the-sampling-step).
For the color moment, the additional atom log cost is $f\log B$
and the count log cost is $fr\log B$ in its notation. Thus
$E=1+f\log B/j$ suffices since $m\ge j/1024$.

## Two entropy deficits

Suppose that in every link reached by exposing up to $r-1$ more
clique vertices we have the uniform rectangle estimate
$$
 W'\le (c/2)(D'_U+D'_V)+O(E) \tag{5}
$$
with $2.85\le c\le3.08$ and the corresponding remaining dimension.
Then in such a link of dimension $m'$ and size cap $M'$, any two
random vertices $X,Y$ forced to be adjacent satisfy
$$
 I(X;Y)\ge L-\frac{c}{2m'}
 \bigl(2\log M'-H(X)-H(Y)\bigr)-O(E). \tag{6}
$$
The marginals may differ. In the [probability bucketing proof](clique-entropy.md#conditional-entropy-inside-a-clique)
bucket each law separately by $\lfloor\log(M'\nu(x))\rfloor$.
Relative entropy against the product of the two original laws is at
least the average negative log of the probability of adjacency under
the two separately conditioned bucket laws, by the chain rule. Each
is bounded by $e$ times its bucket uniform law. Apply (5) and average.
For each marginal with deficit $g=\log M'-H(\nu)$ the mean log size
of its bucket is at least $H(\nu)-H(\text{bucket})$. The latter
entropy cost is $O(\log(g+4))$ by the exponential lower tail of
$\log(M'\nu(X))$. We may assume each $g\le 2m'L$ since otherwise (6)
is trivial. This costs $O(\log j/m')=O(1)$ in (6), even for
arbitrarily large $M$.

Sample a configuration uniformly among the $Z$ choices. Write $X^i$
for the first $i$ clique vertices and let
$$
 g_i=\log M_{s+i}-H(X_{i+1}\mid X^i)\quad(0\le i<r),\qquad
 y_i=\log M_{s+i}-H(Y_1\mid X^i)\quad(0\le i\le r).
$$
Both deficits are nonnegative by the link caps. Initially
$g_0\ge mD_V$, $y_0\ge mD_U$. Given the clique, the centers are iid
uniform on the common neighbors in $U$. Consequently
$$
 \log Z=(r+l)\log M_s-\left(\binom r2+rl\right)L
       -\sum_{i<r}g_i-l y_r. \tag{7}
$$
The unrevealed clique vertices are exchangeable given each prefix.
Apply (6) conditional on the prefix to the next two clique vertices,
then to the next vertex and $Y_1$. With $d=c/2$ this gives
$$
 \begin{aligned}
 g_{i+1}&\ge (1-c/(m-i))g_i-O(E) &&(i<r-1),\\
 y_{i+1}&\ge (1-d/(m-i))y_i-dg_i/(m-i)-O(E) &&(i<r).
 \end{aligned} \tag{8}
$$
In particular the second inequality retains the actual clique law
biased by the $l$ centers.

## Paying for concentration in the clique

Set $F=(1-a)^d$ and
$I_c(a)=(1-(1-a)^{c+1})/(c+1)$. For any constant
$0\le\lambda\le\min\{b,(1-a)/d\}$, we claim
$$
 \sum_{i<r}g_i+l y_r\ge
 m^2\left[I_c(a)D_V+\lambda F\{D_U-(1-F)D_V\}\right]
 -O(m^2 E). \tag{9}
$$
To check signs, put $w=\min\{l,\lambda m\}$ and replace $l y_r$
by the lower bound $w y_r$. Unrolling the second line of (8), the
coefficient of $g_i$ after adding the first sum is
$$
 1-\frac{wd}{m-i}\prod_{i<v<r}(1-d/(m-v))\ge0,
$$
since $m-i\ge(1-a)m$. This is the reason for reducing the weight.
Only now substitute
$g_i\ge m D_V(1-i/m)^c-O(mE)$ from the first line.
Indeed the product from $v=0$ to $i-1$ differs from $(1-i/m)^c$
by $O(1/m)$ via taking logs, and $D_V=O(L)=o(m)$.
The analogous product with exponent $d$ after $i$ is
$F(1-i/m)^{-d}+O(1/m)$. The positive sum gives $I_c(a)D_V$
after division by $m^2$. The subtracted integral is
$$
 \lambda dF D_V\int_0^a(1-x)^{c-d-1}dx
 =\lambda F(1-F)D_V .
$$
The initial center term gives $\lambda F D_U$. The floors and
Riemann sums cost $O(mL)$ before division, and the accumulated
errors in (8) cost $O(m^2E)$. This proves (9).

Combining (4), (7) and (9) gives the new sampling inequality
$$
 W\le\frac{(b-\lambda F)D_U+
 (a-I_c(a)+\lambda F(1-F))D_V}{ab}+O(E). \tag{10}
$$
When the two deficits equal $D$, the previous numerator coefficient
$b+a-I_c(a)$ drops by $\lambda F^2$. In particular this gain is
available even when both sides are the same set.

## Uniform density iteration

Start with (5) at $c=3.08$ for $m\ge j/64$. To locate the needed
caps precisely, use the [earlier four updates](clique-entropy.md#returning-to-the-density-estimate)
starting with $c=4$ at $m\ge j/1024$ and doubling the threshold
four times. The initial center step then needs ranks leaving at
least $j/2048$ dimensions. These arguments use only $L=O(\log j)$,
all dimensions a fixed fraction of $j$, and (3)–(4) with the
indicated errors. For $E>1$ use additive constants times $E$
in every update as in the [color moment](color-moment.md#sampling-and-entropy).

Double the dimension threshold at each of four further updates
$$
 3.08\longrightarrow 2.96\longrightarrow2.90
 \longrightarrow2.87\longrightarrow2.85.
$$
Order the sets so $D_U\le D_V$ and test a violation
$W>(c'/2)(D_U+D_V)+K'E$ for the next coefficient $c'$.
Since $W\le L$, all deficits tested are $O(L)$.

* If $D_U\le.41D_V$, take $a=.29$, $b=.71$, $\lambda=0$.
  We have $.71(2.85/2)>1$, so (3) holds for large enough $K'$.
  Since $I_c(.29)\ge I_{3.08}(.29)>(1-.71^4)/4.08>.18$,
  (10) gives at most
  $D_U/.29+.11D_V/(.29\cdot.71)+O(E)$.
  At $D_U/D_V=.41$ the linear part divided by $D_U+D_V$ is
  less than $1.39$ and this ratio increases up to that endpoint.
* Otherwise take $a=b=.5$ and $\lambda=1/c$.
  Now $.5(2.85/2)(1+.41)>1$ gives (3).
  In (10) the larger coefficient multiplies $D_U$, since
  $I_c(.5)> .2305$ by the earlier integral bound and
  $F(2-F)/c\le .39(2-.39)/2.85<.2305$.
  Here $F\le2^{-1.4}<.39$, checked by raising to the fifth power.
  Thus (10) costs at most $(T(c)/2)(D_U+D_V)+O(E)$ where
  $$
   T(c)=4\left(1-\frac1{c+1}
        -2^{-c}\frac{c+2}{2c(c+1)}\right).
  $$

For an arithmetic check, $T(2.85)<2.84$ follows by
$2^{-2.85}\ge(1+.15\cdot2/3)/8=.1375$ using $\log2>2/3$.
For $G(c)=2^{-c}(c+2)/(2c(c+1))$ we have
$G(c)<.034$ on the interval by $F<.39$, and
$-G'(c)\le G(c)(.7+1/c+1/(c+1))$.
Hence $T'(c)\le4(1/3.85^2+.034(.7+1/2.85+1/3.85))<.5$.
It follows that $T(c)<2.84+.5(c-2.85)$, sufficient at all four
arrows. Taking $K'$ large enough absorbs the new $O(E)$ in each
case. We have proved (5) with $c=2.85$ throughout $m\ge j/4$.

## The final rectangle test

For the deletion row take $A=A_j$, $z=A/L$, $P=P_j$ and
$0<z\le.75$. Write $c_*=c(z)$ from (2). This is the larger root of
$$
 (c_*-2)(.5-z/c_*)=.425(1-z).
$$
At $2.5$ the left minus right is negative on the interval and at
$2.85$ it is nonnegative. Thus $2.5<c_*\le2.85$ and $P/L<.3$.
The larger root decreases with $z$, by differentiating
$c_*^2-2(1.425+.575z)c_*+4z=0$.

Put $\varepsilon=10^{-6}$, $\delta=10^{-5}$,
$D=(1+\varepsilon)P$, $b_0=(.5-z/c_*)/(1-z)$ and
$b=(1-\delta)b_0$. We have $.5\le b_0\le2$.
Test any sets of size at least $M e^{-Dj}$ at the root.
Assume $W>(1-\varepsilon)A$ and $E=o(A)$.
Use $a=.5$, so the left of (3) divided by $L$ is at least
$$
 .5-b(1-z)-\varepsilon b z-(1+\varepsilon)z/c_*
 \ge .2\delta-\varepsilon(2\cdot.75+.3)>0.
$$
This pays the atom cost uniformly. In (10) use the new link
coefficient $c=2.85$ and $\lambda=1/c<b$. Both coefficients are
nonnegative, so insert $D_U,D_V\le D$. The effective clique cost
$J=.5-I_c(.5)-2^{-c}/c=T(c)/4-.5<.21$.
Consequently
$$
 W\le D(2+.42/b)+O(E)
 \le P\frac{1+\varepsilon}{1-\delta}
         (c_*-.005/b_0)+O(E)<(1-\varepsilon)A .
$$
For the last inequality use $.005/b_0\ge.0025$, $c_*\le2.85$
and $E=o(P)$. This contradiction establishes the desired density
cap $h\exp((1-\varepsilon)A)$.

## Closing the two-color induction

For $t\le k^3$ freeze $P_*=P_k$ in the
[deletion induction](entropy-divisor.md#uniformity-in-the-deletion-induction).
Above $j_0=\lfloor t^{1/3}\rfloor$, both $A_j$ and $z_j$ decrease
with $j$, so $P_*\le P_j$. Also $A_j\le.5\log t$ and
$P_j\le.2\log t$. Thus the same seed holds. At each tested order
$n=\lceil Q(j,t)P_*^{-(j-1)}\rceil$ the preceding row gives
initial looped density at most $q+1/n$ for $q=P_*j/t$.
The binomial tangent bound with
$M=(et/j)^j\exp(j^2/t+\sqrt j)$ applies to all required links,
including the increased depth, and
$\log(M/n)=O(j\log P_*+j)=o(jP_j)$.

Use precisely the [potential and trims](entropy-divisor.md#uniformity-in-the-deletion-induction)
there with $\omega=\varepsilon/10$. The atom cutoff margin per
dimension is at least
$(\varepsilon-4\omega)P_j-40-o(P_j)\to\infty$, and
$\log n\ge jL-o(jP_j)$ keeps the potential coefficient above one.
Our rectangle test gives its diffuse bound at
$C=\exp((1-\varepsilon)A_j)$, with
$Cq\le P_j/(\sqrt j\log t)=o(1)$.
The [large observation estimate](growing-divisor.md#paying-only-for-large-observations)
and [survivor calculation](growing-divisor.md#selection-and-closure)
give total relative drift $O(P_j^2e^{-\varepsilon A_j})=o(1)$.
This yields $t$ independent vertices, excluding the tested order.
The argument proves (2), hence (1) in this range.

For $t\ge k^3$ retain more of the [half product](uniform-sparse.md#inductive-estimate).
Each factor $\log t-(1+5/i)\log(i\log t)$ for $1\le i\le k-2$
is at least $.5\log t$ eventually. For $i<30$ the subtracted cost
is $O(\log\log t)$, otherwise at most
$(7/6)(\log t/3+\log\log t)$. The unrounded ratio to $Q(k,t)$
is therefore at most $(k-1)(2/\log t)^{k-2}$, sufficient for (1)
since $A_k\le\log t$. This also supplies the seed at $j_0$.

## A smaller charge for the clique vertex

This optional improvement uses unequal coefficients in the mixed
line of (8). In all links with $m\ge j/2$ we have
$$
 W\le 1.20 D_V+1.65 D_U+O(E). \tag{11}
$$
There is no ordering assumption on $U,V$. Write $x=D_V$, $y=D_U$,
$S=1.20x+1.65y$. Test a violation $W>S+K'E$.
In all the following cases $a+b=1$ and $bS\ge x$, so (3) holds.
Each use of (10) has the requisite $c=2.85$ estimate above since
we leave at least $j/4$ dimensions.

* For $x\le3y$ use $a=.42$, $b=.58$, $\lambda=.39$.
  Indeed $.58S-x=.957y-.304x\ge0$. Here
  $.458<F=.58^{1.425}<.47$. For the lower bound use
  $\sqrt{.58}>.76$ and $\log(1/.58)\ge42/79$, hence
  $F>.58\cdot.76(1+.075\cdot42/79)$. For the upper bound use
  $.58^7<.47^5$. Thus $I_c(.42)=(1-.58F^2)/3.85>.226$.
  In (10) the coefficient of $x$ is at most
  $(.42-.226+.39/4)/.2436<1.20$ and that of $y$ is at most
  $(.58-.39\cdot.458)/.2436<1.65$.
* For $3y\le x\le6y$ use $a=.29$, $b=.71$, $\lambda=0$.
  Here $.71S-x=1.1715y-.148x\ge0$. The earlier linear estimate
  $y/.29+.11x/(.29\cdot.71)$ is at most $S$ since $x\ge3y$.
* For $x\ge6y$ take $a=.16$, $b=.84$, $\lambda=0$.
  We have $.84\cdot1.20>1$ and
  $I_c(.16)\ge I_{3.08}(.16)>(1-.84^4)/4.08>.123$.
  Hence (10) costs at most $6.25y+.28x+O(E)\le S+O(E)$.

For the root sampling calculation keep $c=2.85$ on successive
clique vertices. In (6) for the mixed pair use (11), with the
next clique vertex on the $V$ side. Writing $u=1.20$, $v=1.65$,
we now have
$$
 y_{i+1}\ge (1-v/(m-i))y_i-u g_i/(m-i)-O(E).
$$
The nonnegative coefficient check for (9) now permits
$\lambda\le\min\{b,(1-a)/u\}$. Its integral becomes
$$
 u(1-a)^v\int_0^a(1-x)^{c-v-1}dx
 =(1-a)^v(1-(1-a)^u)
$$
since $u+v=c$. Thus the numerator coefficients in (10) become
$b-\lambda(1-a)^v$ and
$a-I_c(a)+\lambda(1-a)^v(1-(1-a)^u)$. Both are nonnegative.
When both deficits are at most $D$, their sum is
$b+a-I_c(a)-\lambda(1-a)^c$.

Take $a=.5$, $\lambda=5/12$. The effective clique cost satisfies
$$
 .5-I_c(.5)-\lambda2^{-c}
 =.5-\frac1{3.85}-2^{-2.85}\left(\frac5{12}-\frac1{7.7}\right)
 <.201
$$
using $2^{-2.85}\ge.1375$. Use the larger root of
$(c_*-2)(.5-z/c_*)=.405(1-z)$ in the final rectangle test.
It is decreasing and $2.5<c_*\le2.81$ since at $2.5$ the left
minus right is $-.155+.205z<0$ through $.75$. Thus $b$ still
exceeds $5/12$ and the same atom margin holds. In the last
comparison replace $.42/b$ by $.402/b$ and $.005/b_0$ by
$.003/b_0\ge.0015$. This still absorbs all rounding and $O(E)$
errors. The size and drift checks of the induction are unchanged.
This proves the stronger version.

## Scope and remaining loss

All checks here are on paper. A complete graph on at most $j-1$
vertices with caps $M_s$ as above has trivial deep-link bounds.
More informatively, for a disjoint union of equal cliques and
$U=V$ the whole graph, $Z$ at $r\ge1$ is the number of components
times the falling factorial of a component size at $r$, times the
remaining component size to power $l$. Conditional on the clique,
the latter size is exactly the center support in (7). At rank zero
the centers have full support. These checks distinguish common open
neighbors from independently chosen vertices with repetition allowed
only among the centers.

The improvement does not move the $3/2$ threshold power. The term
discarded in (9) is $(l-w)y_r$. To use more of it one needs a
restriction on the final conditional clique entropies beyond (8).
The last coefficient $1-wd/(m-r+1)$ becomes negative at full
weight when $a=b=.5$ and $c>2$. Substituting a lower estimate
for every $g_i$ after that change would reverse an inequality.

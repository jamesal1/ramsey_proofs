# A single middle subspace for diverging ratios

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Regime comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. Logs have base $q$ unless marked $\ln$.

Take the [iid nonincident list](nonbinary-threshold.md) over a fixed
prime power $q>2$, with $t/k=r\to\infty$, $k\to\infty$ and
$$
 u=\frac{\ln q}{\ln(q/(q-1))},\qquad
 G_q=\max\{2u-8/3,\ 2.56u-5,\ 2u(\ln(2u)-2)\}.
$$
For any fixed $0<c<G_q$, the list contains an independent $t$-set
with probability tending to one at
$$
 \boxed{N=\left\lceil C t\,q^{k-k/(2(r-c))}\right\rceil .} \tag{1}
$$
Here $C$ may depend on $q,c$. Thus the saving in the base-$q$ log over
$t q^{k-k/(2r)}$ is at least $c k/(2r^2)-O(1)$, diverging throughout
$r=o(\sqrt k)$. The upper bound is on the threshold for the iid list
before deletion. It does not bound general Ramsey numbers from above.

Use two changes to the [two-end transfer](extended-witnesses.md).
Choose the entire middle inside one subspace and its annihilator.
Then split recursively to obtain roughly equal leaf dimensions,
allowing the number of leaves to vary through all integers. The
middle lengths telescope, so rounding and the stream lost by
thinning can be charged over the whole tree.

## Leaf parameters

We need fixed $p\ge1$ and $X\ge5$ such that
$$
 p-X/2>c,\qquad
 (p,1/X)\ \text{holds in the notation of the two-end transfer}.
$$
The latter means existence with high probability at exponent
$1-1/X+\epsilon$ for every fixed $\epsilon>0$ at ratio $p$.
The [two multiplicity examples](extended-witnesses.md#two-examples-and-the-harmonic-sum)
give $(p,X)=(2u,16/3),(2.56u,10)$.
For the third option put $X=4u$, $z=1/X$, $a=(1-z)/2$ and
$m(x)=\lfloor(1-x)/(z+x)\rfloor$ on $[0,a]$. Then
$1/(2u)<a<1-z$, $m(x)\ge1$ and $1-m(x)(z+x)\ge x$,
which implies the [integral criterion](extended-witnesses.md#variable-multiplicities).
Take $p=2u\int_0^a m(x)\,dx$. We have
$$
 \int_0^a m(x)\,dx\ge
 (1+z)\ln((1+z)/(2z))-(1-z)>\ln(2u)-1.
$$
Hence $p-X/2>2u(\ln(2u)-2)$ as required. Choose $X'>X$
sufficiently close to $X$ that $p-X'/2>c$ still holds.

## The tree

Put $n=k-2$, $B=k/(2(r-c))$ and $M=10000+10c$.
Use $C=q^{2M+4}$. When $B\le2M$,
pigeonholing points gives $t$ equal points, which are independent.
Below assume $B>2M$, so $t=O(k^2)$.

The root has parameter $n$. A node of parameter $s$ uses the
nonincident law on a vector space of dimension $s+1$. Set the
number of leaves to
$$
 L=\begin{cases}
 \text{nearest integer to } n/(X' B),&r\le\sqrt k,\\
 \lfloor n/(10r)\rfloor,&r>\sqrt k .
 \end{cases}
$$
It is at least two for large $k$ by $r\to\infty$ and $B>2M$.
Let $v=n/L$. In the first case $v/B\to X'$ and in the second
$10r\le v\le20r$. In both cases $v=\Omega_q(\sqrt k)$ and
$v\ge 5B$ eventually.

Split a node with $l>1$ leaves into two with $l_1=\lfloor l/2\rfloor$
and $l_2=l-l_1$. Set $j=\lfloor s l_1/l\rfloor$. The new
parameters are $j-2,s-j-2$. At every node $|s-vl|\le9$ by
induction, since this error shrinks by a factor at most $2/3$
and increases by at most three at each split. Thus internal nodes
have $s\ge 2v-9$, $j/s\in[.32,.5]$ eventually, and the depth
is $O(\log k)$. At depth $i$ maintain at least
$$
 t q^{s-B+M-10 i}
$$
independent samples of the node law. This holds initially by (1).
For the middle part of the node, put
$$
 H=B-M+10i+20,\qquad m=\lfloor j(s-j)/H\rfloor.
$$
We have $M<H<s/6$ for large $k$, and $m\le n^2/(2B)\le t$.

## Selecting the middle

Split the samples into three consecutive parts as equally as
possible. Split the middle part further into $m$ consecutive
blocks of equal length $P$, discarding leftovers. Thus
$P\ge q^{s-B+M-10i}/5$. Write the ambient vector space as
$\mathbb F_q e_0\oplus U$, $\dim U=s$. A $j$-space $W\subset U$
allows precisely the pairs with representatives
$$
 x=e_0+a,\quad a\in W,\qquad y=e_0^*+b,\quad b\in W^\perp .
$$
All required pairings are one. There are $q^s$ such pairs out
of $Qq^s$, with $Q=(q^{s+1}-1)/(q-1)$.

Count choices of $W$ and one index per block satisfying these
tests. Two independent uniform $j$-spaces with intersection of
dimension $j-d$ have overlap ratio $Q q^{-2d}$ at a common index,
by counting both the intersection and the annihilator of the sum.
The probability of this intersection dimension is at most
$$
 O_q(1)q^{-(j-d)(s-j-d)} .
$$
Indeed choose a $(j-d)$-subspace of the first space and a
$j$-space containing it. In dimension $h$, the number of $a$-spaces
is between constant multiples of $q^{a(h-a)}$ uniformly by counting
ordered bases and using $\prod_{b\ge1}(1-q^{-b})>0$.

Consequently the contribution to the second moment divided by the
square of the mean from $\ell\ge1$ common indices and this value of
$d$ is at most
$$
 O_q(1)\binom m\ell
 q^{(H-15-2d)\ell-(j-d)(s-j-d)},                             \tag{2}
$$
using $Q\le2q^s$ and the common-index cost $P^{-\ell}$.
For $\ell\le s/2$ the exponent is at most $-s\ell/5$.
Indeed it is affine in $\ell$, nonpositive at zero and at $s/2$
at most $H s/2-j(s-j)$, which suffices by the bounds on $H,j$.
For $\ell\ge s/2$ the exponent is at most
$(H-15)\ell-j(s-j)$, since the terms $d(s-2\ell)-d^2$
are nonpositive. Up to $\ell=m/2$ this gives at most $-Hm/2$,
and above $m/2$ at most $-15m/2$.
Sum using $\binom m\ell\le t^\ell$ for the first range and
$\binom m\ell\le2^m$ for the others. As $s=\Omega_q(\sqrt k)$
and $m\ge s$ eventually, the total is $q^{-\Omega(s)}$.
Disjoint choices contribute at most one. Thus with failure
probability $q^{-\Omega(s)}$ a suitable middle exists.

Choose it using only the middle part. For the first and last
parts perform the [coordinate cancellation](extended-witnesses.md#two-end-transfer)
in a basis adapted to $W$. Explicitly the first part requires
coordinates $0,1$ equal to $1,1$ on the point and $1,-1$ on
the form, with point coordinates above $j$ zero. The retained
pairs project onto the $j-1$ coordinates $2,\ldots,j$ as iid
nonincident pairs since the contributions of the first two
coordinates cancel. The number of allowed pairs is
$(q^{j-1}-1)(q-1)q^{j-2}q^{s-j}$, so the retention probability
is at least $q^{j-s-4}$. In the last part exchange points and
forms in the restrictions and use the last $s-j$ coordinates in
place of the first $j$ coordinates of $U$. Keep the original
point and form roles for the projected list in both children.
These restrictions ensure all cross
pairings are one, and the two projected streams are fresh
conditional on the middle. The expected retained count on each
side exceeds twice the required child count. These counts grow
exponentially in $v$ since $v\ge5B$. Binomial concentration and
a union bound over the $O(L)$ nodes prove simultaneous success
with probability tending to one.

## Total length

For $r\le\sqrt k$, every leaf has $s/B\to X'$ uniformly.
Its supply exceeds $q^{(1-1/X+\epsilon)(s+2)}$ by a factor
$q^{\Omega_{q,c}(s)}$ for some sufficiently small fixed $\epsilon>0$,
since $X'>X$ and the depth is $O(\log k)$. Use disjoint batches
of that size, each successful with probability at least one half
eventually by the leaf guarantee. Thus simultaneously each leaf
gives $\lceil p(s+2)\rceil$ positions with high probability.
For $r>\sqrt k$ we use no positions in the leaves.

Write $A=j(s-j)$ at an internal node. At depth $i$ the sum
of all $s$ is at most $n$, and every $s$ there is at most
$n(2/3)^i$. Thus $\sum i A\le6 n^2$ over internal nodes.
The root has $A\ge n^2/5$. By the tangent inequality
$1/H\ge1/B+(B-H)/B^2$,
$$
 \sum m\ge \frac{\sum A}B+
 \left(\frac{M-20}{5}-60\right)\frac{n^2}{B^2}-L.
$$
Here $L=O(n/B)$. Each split uses
$2A=s^2-(j-2)^2-(s-j-2)^2-4s+8$. The sum of $s$ over
internal nodes is $O(n\log k)$ by depth. Hence the middle
positions alone number at least
$$
 \frac{n^2}{2B}-\frac{\sum_{\rm leaves}s^2}{2B}
 +(1000+2c)\frac{n^2}{B^2}-O(n\log k/B+L).                        \tag{3}
$$
The first term is $t-ck-O(k/B)$.

When $r\le\sqrt k$, the error in (3) is $o(k)$. The leaf
parameters sum to $n-4(L-1)=k-o(k)$. Since $s/B\to X'$
at the leaves, adding their positions and subtracting the
leaf square term gives $(p-X'/2+o(1))k$, exceeding $ck$
by a fixed positive multiple of $k$.

When $r>\sqrt k$, one has $B\le\sqrt k$ for large $k$ and
$n^2/B^2\ge k$ eventually, in fact $n^2/B^2\sim4r^2$.
The error term is $o(n^2/B^2)$ and the leaf square term is
at most $(20r+9)n/(2B)\le 12 n^2/B^2$.
This leaves at least $t$ positions. All retained sequences are
independent by construction, proving (1).

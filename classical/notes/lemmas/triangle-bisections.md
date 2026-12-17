# A cut test for triangle-free graphs near the Ramsey order bound

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft. This application of the external contact integral
requires no hypothesis on independent-pair counts. Let
$a=\alpha(G)\to\infty$, $L=\log a$, $p=L/a$, $n=|G|$ and
$nL/a^2\to c>0$. All graphs are triangle-free.

## Results

At $c=1$ every cut $A,B$ with both limiting proportions positive
has
$$
 \boxed{\liminf\frac{e(A,B)}{p|A||B|}>0.26.} \tag{1}
$$
After deleting a single exceptional set of $o(n)$ vertices
with independence $o(a)$, the bound holds simultaneously for
**every** nontrivial cut of the remaining induced graph.

For an asymptotic bisection put $x=\lim 2e(A,B)/(na)$ along
a convergent subsequence. The table gives pairs of conditions
$c\ge c_0$ and $x\le x_0$ that are incompatible. For example
a bisection with $e(A,B)\le(0.05+o(1))na$ forces $c<0.95$.
The last three columns give the two rates and an upper bound
on the right side of (3).

| $c_0$ | $x_0$ | $h$ | $g$ | Upper bound |
|---:|---:|---:|---:|---:|
| 1 | 0.130 | 1.4 | 0.1 | 0.9974 |
| 0.99 | 0.125 | 1.4 | 0.1 | 0.9975 |
| 0.95 | 0.100 | 1.5 | 0.05 | 0.9787 |
| 0.90 | 0.080 | 1.5 | 0.025 | 0.9799 |
| 0.80 | 0.050 | 1.75 | 0 | 0.9938 |
| 0.70 | 0.020 | 3 | 0 | 0.9778 |
| 0.60 | 0.005 | 5 | 0 | 0.9811 |

## Sampling the two parts of an independent neighborhood

Take $v$ uniform in $A$ and $y$ independently uniform in $B$.
Write $d_A,d_B$ for degrees into each part. Give
$w\in N(v)\cap A$ rate $h$ and $w\in N(v)\cap B$ rate $g$.
Set
$$
 C(v,y)=\frac{h|N(v)\cap N(y)\cap A|+
                    g|N(v)\cap N(y)\cap B|}{L}.
$$
Write $r=\mathbb E d_A(v)/a$, $x_A=\mathbb E d_B(v)/a$
and $D_B=2e(B)/(p|B|^2)$, taking limits on a subsequence.
Then, with $F$ as in the external contact integral,
$$
 1\le\limsup\mathbb E C+
 \sqrt{D_B[1-r(1-F(h))-x_A(1-F(g))]}. \tag{2}
$$
Indeed at parameter $T$ select each neighbor with probability
$1-e^{-\mathrm{rate}/T}$. The neighbors are independent in
the graph and adjacent vertices have disjoint contact sets.
Apply the variable-rate contact inequality
to $B$, whose order exponent is 2. Average over roots and
integrate $T$ against $(2/\pi)\sqrt{T/(1-T)}\,dT$. The left
side after integration is the mean of $(1-C)_+\ge1-C$.
Use Jensen for the square root in both averages, passing to
limits as in that proof. There is no division by the size of
a residual neighborhood.

## Bisections below the threshold

Choose $A$ with larger mean total degree. The average degree
of the graph is at least $(c-o(1))a$ by the
[one-class bound](residual-contacts.md#an-independence-bound-for-several-order-scales).
Thus $x_A=x$, $r\ge c-x$ and $D_B\le2r/c$ in the limit,
since mean cross degrees agree to $o(a)$ across a bisection.
The sum of common-neighbor counts through $A$ over all pairs
in $A\times B$ is $\sum_{w\in A}d_A(w)d_B(w)$. This is at
most $\sum_{w\in A}(a-d_B(w))d_B(w)$, hence at most
$(x(1-x)+o(1))a^2|A|$ by concavity. The analogous bound
holds through $B$. Therefore with $P=1-F(h)$, $Q=1-F(g)$,
$$
 \boxed{1\le\frac{2(h+g)x(1-x)}{c}
       +\sqrt{\frac{2r}{c}(1-rP-xQ)}.} \tag{3}
$$
In each row use rational upper bounds for $F$ and the
corresponding lower bounds for $P,Q$. They satisfy
$0\le Q\le P$ and $(c_0-x_0)(2P-Q)>1$. The radicand decreases
for $r\ge c_0-x_0$ since $2rP>1$. Replace $c$ in denominators
by $c_0$ and $r$ by $c_0-x$. The resulting radicand increases
in $x$ since the derivative of
$(c_0-x)(1-(c_0-x)P-xQ)$ is
$(c_0-x)(2P-Q)+xQ-1>0$. The first term increases there too.
Substitute $x_0$ to obtain the rational checks.

## All macroscopic cuts at the threshold

Let $|B|/n\to\beta\ge1/2$, $\alpha=1-\beta>0$, and let the
normalized cross density tend to $D\le0.26$ on a putative
violating subsequence. Average degrees on both sides are
$(1+o(1))a$ since the whole graph has that average and
$\Delta\le a$. Hence
$$
 x_A=\beta D,\qquad r=1-\beta D,\qquad D_B=(1-\alpha D)/\beta.
$$
The same concavity argument through the two sides gives
$$
 \limsup\mathbb E C\le
 D[h(1-\beta D)+g(1-\alpha D)].
$$
Use $h=1.4,g=0.1$. This last expression is nonincreasing in
$\beta$. With $U=F(h)$ and $V=F(g)-F(h)$ the radicand in
(2) becomes
$$
 ((1-D)/\beta+D)(U+\beta DV).
$$
Its derivative in $\beta$ is $-(1-D)U/\beta^2+D^2V<0$
since $U>0.1$, $V\le1$ and $D\le0.26$. For the bound on
$U$, use the explicit formula for $F$ or the rational series
check. Thus both upper bounds are largest at $\beta=1/2$,
which is the first row of (3) with $x=D/2\le0.13$.
This contradicts (2), proving (1).

## Extending the estimate to small sets

At $c=1$, for any $S$ with $|S|=o(n)$, the complement is
tight in the sense of [residual contacts](residual-contacts.md#results).
Its size is $(1-o(1))n$, and its normalized density tends to one
by the degree ceiling and the class bound. Thus every independent
$I$ has at least $(|I|/a-o(1))L(n-|S|)$ edges into the complement.
Since its total degree is at most $a|I|$, uniformly
$$
 e^\to(I,S)=o(a^2).
$$
This also controls high internal degrees. For each fixed
$\epsilon>0$ the vertices with $d_S(v)>\epsilon a$ induce
a graph of independence $o(a)$, by the last assertion.
Every vertex therefore has $o(a)$ neighbors among those
vertices, since each neighborhood is independent. Within
$S$, count the edges touching a high-degree vertex by summing
these last bounds over $S$ and all remaining edges by the
degree threshold. Letting $\epsilon\downarrow0$ gives
$2e(S)=o(a|S|)$ for all nonempty $S$ of vanishing relative size.

Apply [the low-degree deletion](residual-contacts.md#low-degrees-in-a-threshold-graph)
once to obtain a core of order $(1-o(1))n$ and minimum degree
$(1-o(1))a$, losing $o(n)$ vertices of independence $o(a)$.
For a cut of this core with smaller side of order $o(n)$,
the normalized cross density tends to one by the internal
edge bound. For two sides of positive limiting proportion,
put the deleted vertices back on one side, changing the
cross count by $o(na)$, and use (1). A sequence of minimum
normalized cuts has a subsequence with convergent proportions,
so these two arguments give the simultaneous claim.

These are restrictions on candidate graphs. A cut with
asymptotic normalized density one passes (1). No argument
here forces a sufficiently sparse cut in every candidate.

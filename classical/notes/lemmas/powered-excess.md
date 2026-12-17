# An exponential comparison across the sparse off-diagonal range

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026. Mathematical draft, outside Lean. Proof flow · Diagnostic.

## Result

For integers $t,k\ge1$ we obtain
$$
 \boxed{\displaystyle R(k,t)\le\left\lceil
 k^{10}\left(\frac{(e-1)(t+20k)}k\right)^k\right\rceil .} \tag{1}
$$
Consequently whenever $k\to\infty$ and $k=o(t)$,
$$
 \boxed{\displaystyle R(k,t)\le
 \binom{t+k-2}{k-1}
 \exp\left(-\big(\log(e/(e-1))-o(1)\big)k\right).} \tag{2}
$$
Here $\log(e/(e-1))=0.4586751453\ldots$. In particular (2) applies at
$k\asymp\sqrt t$, at $k=\lfloor t^\beta\rfloor$ for $1/2<\beta<1$,
and at $k=\lfloor t/\log\log t\rfloor$. The [product](renewed-marks.md)
is much sharper where it applies. This argument extends the exponential
comparison with the binomial coefficient. It leaves open the extension
of the full product to those larger clique sizes.

The starting point is the two-set method of
[Gupta, Ndiaye, Norin and Wei, Lemmas 2 and 4 and Corollary 6](https://arxiv.org/pdf/2407.19026#page=4).
Their Corollary 6 gives the base $(1+\sqrt5)/4=0.809016\ldots$ relative
to the binomial coefficient when $\log t\ll k\ll t$, in the convention
of (2). We use a power of the excess, linear dependence on the first
set size, and the bound being proved as the estimate on the second set.
This is a comparison to that specific corollary. No priority claim is intended.

## A two-set inequality

Use red for the target of size $t$ and blue for size $k$.
In a fixed coloring let $X,Y$ be possibly overlapping sets. Red
neighborhoods exclude the vertex itself, and $e_R(X,Y)$ counts ordered
incidences. For $0<p<1$ and $r\ge1$ set
$$
 f(X,Y)=e_R(X,Y)-p|X||Y|,\qquad
 F(X,Y)=|X|\left(\frac{f(X,Y)_+}{|X|}\right)^r
$$
with value zero for empty $X$. For any partition of $X$ the sum of
the part scores dominates $F(X,Y)$ by convexity. For nonempty $X$,
$$
 \sum_{v\in X} f(X,Y\cap N_R(v))-p|X| f(X,Y)
 =\sum_{w\in Y}(|X\cap N_R(w)|-p|X|)^2 .
$$
Thus some $v\in X$ has $F(X,Y')\ge p^r F(X,Y)$ for
$Y'=Y\cap N_R(v)$. Partitioning $X$ at this pivot gives
$$
 p^r F(X,Y)\le F(X\cap N_R(v),Y')+F(X\cap N_B(v),Y')
                    +(1-p)^r|Y|^r . \tag{3}
$$
The singleton contribution uses $|Y'|\le |Y|$.

Suppose $X\cup Y$ contains no red clique of size $j$, $X$ contains
no blue clique of size $l$, and $Y$ contains no blue clique of size $k$.
The first child in (3) lowers $j$ by one. The second lowers $l$ by one
and keeps $j$ unchanged. Suppose all such second sets in the recursion
satisfy $|Y|\le A x^{-j/r}$ for constants $A>0$, $0<x<p^r$.
Write $y=p^r-x$. Then
$$
 F(X,Y)\le(j+l)(1-p)^r A^r x^{-j}y^{-(l-1)} . \tag{4}
$$
Indeed when $j=1$ or $l=1$ the score is zero. For the induction,
factor $(1-p)^r A^r x^{-j}y^{-(l-1)}$ from (3). The children cost
at most $(j+l-1)(x+y)$ and the singleton at most $y^{l-1}\le p^r$
because $l\ge2$. Divide by $p^r$.

## Feeding the estimate back into itself

Set
$$
 b=1-1/e,\quad r=1/(e-2),\quad T=t+20k,\quad h=k/T,\quad
 P=k^{10},\qquad N=P(eb/h)^k.
$$
Induct on $t+k$ in (1). The cases with $t=1$ or $k=1$ are immediate.
Assume an avoiding coloring on $n=\lceil N\rceil$ vertices, so
$N\le n\le2N$. Set
$$
 q=h/b,\qquad p=1-qe^{-8h},\qquad z=eh,\qquad
 x=e^{-rz},\qquad y=p^r-x .
$$
The useful finite bounds are
$$
 q\le y\le re h<4h . \tag{5}
$$
Indeed $1<r<1.4$, $0<h\le1/20$ and $r(e-1/b)=1/b$.
By Bernoulli's inequality and $e^{-u}\le1-u+u^2/2$ for $u\ge0$,
$$
 y\ge reh-rq e^{-8h}-(reh)^2/2
   =q+r h\left((1-e^{-8h})/b-r e^2 h/2\right)\ge q .
$$
Here $1-e^{-8h}\ge8h-32h^2\ge6h$ and $re^2/2<6$.
The upper bound follows from $y\le1-x$.

Each blue neighborhood has size strictly below the unrounded
inductive envelope $N_-$ at $(t,k-1)$. We have
$$
 \frac{N_-}{N}
 =q(1-1/k)^{10}\frac{(1+1/(k-1))^{k-1}}e
          (1-20/T)^{k-1}
 \le q(1-1/k)e^{-10h}.
$$
This uses $20(k-1)\ge10k$. Since $N\ge6T$ and $e^{-8h}>2/3$,
the red density $d=e_R(V,V)/n^2$ satisfies
$$
 d-p\ge q e^{-8h}/k-1/n\ge q/(2k).
$$
Here $N\ge 6T$ follows from
$N/T=k^9(e-1)^k h^{1-k}$ for $k\ge2$.
Hence $F(V,V)\ge N^{1+r}(q/(2k))^r$.

For every descendant with red parameter $j<t$, induction bounds $|Y|$
by $P(eb(j+20k)/k)^k$. At $j=t$ simply use $|Y|\le2N$.
The tangent bound $\log u\le u-1$ gives, simultaneously,
$$
 |Y|\le 2P(b/z)^k e^{z(j+20k)}=2A x^{-j/r},
 \qquad A=P(b/z)^k e^{20kz}.
$$
Thus (4) applies with constant $2A$ even at the root, without using (1)
at the same pair of parameters. The choice of $r$ gives the exact identity
$$
 A^r x^{-t}q^{-k}=\frac{N^{1+r}}{P}. \tag{6}
$$
Indeed the exponential from $x^{-t}$ and the shift in $A^r$ is
$e^{re k}$, and $(b/z)^k=(eb/h)^k e^{-2k}$, with $r(e-2)=1$.

Now apply (4) at $j=t,l=k$ and use (5), (6), $(t+k)y\le4k$
and $1-p\le q$. We obtain
$$
 N^{1+r}(q/(2k))^r\le F(V,V)
 \le (t+k)(2q)^r y\, N^{1+r}/P .
$$
This requires $k^{10}\le4k(4k)^r\le64 k^3$, impossible for $k\ge2$.
This completes the simultaneous induction.

## The uniform consequence and choice of power

When $t\le k^4$, use $\binom{t+k-2}{k-1}\ge t^{k-1}/(k-1)!$
and Stirling's estimate in (1). The log ratio is at most
$k\log b+O(\log k+k^2/t)$. For $t>k^4$ and $k\to\infty$ the
[Lean cubic product](../../../off-diagonal/Discard/WideProduct.lean)
applies since $(k-2)^3(\log t)^4/t=o(1)$ uniformly there.
Its ratio to the binomial bound is at most
$2(k-1)(2/\log t)^{k-2}$ eventually, since every factor
$L-(1+5/i)\log(iL)$ is at least $L/2$ in this range.
Together these give (2).

For the small-ratio optimization, replace $z=eh$ by $z=vh$ and leave
$b,r$ free. As $h\to0$, $y/h\to r(v-1/b)$. The exponential comparison
in (6) requires
$$
 b\ge \frac1v+\frac{\exp(r(v-1-\log v))}{e r v}.
$$
For $v>1$ use $e^a\ge e a$ at $a=r(v-1-\log v)$ to bound the right
side below by $1-\log(v)/v\ge1-1/e$. Both equalities hold at
$v=e$, $r=1/(e-2)$. This identifies the limit of this scalar comparison
with the specified initial density and tangent estimate.

## Checks

The finite test verified
1,440 pivot identities and splits including overlapping sets. Of 535
positive-excess tests, 358 had two nonempty children. Counts and linear
identities use rationals. The real powers and the 63 finite parameter
checks use 105-digit decimal arithmetic. At 65 digits the test of (6)
lost precision when multiplying $\log x$ by a large $t$. Increasing
precision with the same tolerance resolved it. job
**powerexcess1216b** exited 0. The checks illustrate the algebra and
are separate from the proof.

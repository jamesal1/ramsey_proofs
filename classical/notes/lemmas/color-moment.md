# A weighted clique moment with auxiliary colors

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Proof flow · [Two-color count](sparse-clique-moment.md) · Application

**Mathematical draft.** Edges have a main color, auxiliary colors with
targets $s_i\ge3$, and a last color. A target of two can be removed
because its color is then absent. Assume no auxiliary target occurs
and the largest last-color clique has size at most $a$. There is
no exclusion in the main color. Write $f=\sum_i(s_i-2)$, and give
each vertex a nonnegative weight, with largest atom $\delta$ and
total weight $w$. Let $C_r$ be the sum over ordered main-color
$r$-cliques of the products of vertex weights.

Fix $B\ge6(a+r)\max(1,f)$. For $r\ge1$ define
$$
 D_r(a)=6^{r-1}\binom{a+r}{r-1},\qquad
 c_r(a)=\prod_{i=1}^{r-1}\left(\frac{i}{6(a+r)}\right)^i.
$$
Then
$$
 \boxed{\displaystyle
 C_r\ge B^{-fr}c_r(a)\,(w-B^fD_r(a)\delta)_+^r .} \tag{1}
$$
The slack in $B$ lets us use a single penalty in induced subgraphs.
Relative to the two-color count the extra colors cost $fr\log B$
in the log comparison and $f\log B$ in the log atom bound.

## Proof

Induct on $a+r+f$, keeping $B$ fixed. The claims at $r=1$ and
$a=0$ are immediate. Write $D=B^fD_r(a)$ and assume $w>D\delta$.
Set $z=(r-1)/(6(a+r))$. Consider the following three cases.

1. A vertex has main neighborhood weight below $zw$ and total
   auxiliary neighborhood weight below $zw$. Delete the vertex and
   all these neighbors. Every remaining vertex is its last-color
   neighbor, so $a$ drops by one. The new mass is at least
   $(1-2z)w-\delta$. The new atom coefficient equals $(1-6z)D$,
   and $4zD\ge1$, so the new effective mass is at least
   $(1-2z)(w-D\delta)$. Moreover
   $c_r(a-1)(1-2z)^r\ge c_r(a)$, since
   $-\log(1-2z)\le 2z/(1-2z)\le (r-1)/(2(a+r))$.
   Apply induction to the remainder.
2. A vertex has main neighborhood weight below $zw$ and auxiliary
   neighborhood weight at least $zw$. Some auxiliary neighborhood
   has mass at least $zw/f\ge w/B$. Inside it the corresponding
   target drops by one, decreasing $f$ by one. The new atom
   coefficient is $D/B$. Apply induction there. Raising the
   effective mass loss $1/B$ to the power $r$ is paid for by the
   change from $B^{-fr}$ to $B^{-(f-1)r}$.
3. Otherwise every main neighborhood has mass at least $zw$.
   Apply induction for $r-1$ inside each one. The atom coefficient
   there is $zD$, and $c_{r-1}(a) z^{r-1}\ge c_r(a)$.
   Multiply by the weight of the first vertex and sum. The result
   implies (1) since $w\ge w-D\delta$ and $B^{-f(r-1)}\ge B^{-fr}$.

## Sampling and entropy

Choose $l$ independent uniform centers from a set $U$ and start
with uniform probability weights on $V$, retaining those weights
on the common main neighborhood. Let $p$ be the main cross density.
If every main $r$-clique in $V$ has at most $H_r$ common main
neighbors in $U$, then Jensen and (1) give
$$
 B^{-fr}c_r(a)(p^l-B^fD_r(a)/|V|)_+^r
 \le C_r(V)(H_r/|U|)^l . \tag{2}
$$
Here $C_r(V)$ uses the original uniform probability weights.
This argument allows the sets to overlap and uses open neighborhoods.

In the [clique entropy proof](clique-entropy.md) take $a=t$ in
(2) here and use the letter $a$ there for its rank fraction.
Suppose $t\le j^4$, $L=\log(t/j)\to\infty$, and take
$B=6(t+j)\max(1,f)$. Put $E=1+f\log B/j$, with $E=o(L)$.
The same estimates hold with the following explicit changes.

* The atom test (3) there now requires $K E$ for an absolute $K$.
  The error in (4) is $O(E)$ because $fr\log B/(rl)=O(E)$.
  The change from 3 to 6 in the lower count costs only $O(1)$
  after division. Every remaining dimension used is at least $j/64$.
* The starting bound and the four density updates consequently
  have additive error $O(E)$. In the information step, the error
  in (7) is $O(E)$ and hence the summed loss in (6) is $O(m^2 E)$.
  All constants remain absolute since there are only four updates.
  The estimate $L=O(\log j)$ used for floors and marginal entropy
  holds throughout the enlarged range $t\le j^4$.
* Thus at rank $\lfloor j/2\rfloor$ the upper log clique bound
  retains the coefficient $.2695$ with error $O(j^2 E)$.
  Only main-color cliques and their main neighborhoods enter the
  conditional entropy proof, so no mixed clique cap is required.

The finite check
uses rational blow-ups with main-color fibers to ensure the positive
part of (1) is nonzero. It also checks the scalar induction transitions.

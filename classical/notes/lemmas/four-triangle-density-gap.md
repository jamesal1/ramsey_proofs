# Triangle density and two different order scales at four

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft · Factorial gap · [Construction tests](constructions-to-factorial-gap.md)

**No unconditional strict gain.** The first two inequalities below squeeze
the normalized triangle count from opposite sides. The additional test
looks for a sparse set of order $t^{3-o(1)}$, possibly a vanishing
fraction of the graph, with low common degrees against one root.
A weighted version of [the static book potential](static-books.md)
gives a necessary condition even when the set is chosen after the root.
The weighted argument has not been verified in Lean.

## Cover and first filters

Let $G$ be $K_4$-free, $\alpha(G)<t$, $L=\log t$, $q=L/t$,
$n\sim ct^3/L^2$ with $c>0$, $D$ the mean degree, $A$ adjacency,
$\rho=\operatorname{tr}(A^3)/D^3$, and $a=D/(nq)$.
First use the parent independence estimate, then the independence
estimate inside every link. Finally test a full link against an
arbitrary sparse set using the book count below. The exceptional
case concerns the common neighborhoods of pairs of pages.

For the first step [Ma and Yang, Theorem 4.1](https://arxiv.org/pdf/2612.22250#page=7)
applies with any fixed positive multiple of $nq$ as a degree upper
bound when it bounds $D$. A subsequence with $D\le(2-\epsilon)nq$
for fixed small $\epsilon>0$ would give $\alpha>t$. Every link
is triangle-free, of maximum degree less than $t$, hence order
at most $(1+o(1))t/q$ by [Shearer's bound](https://doi.org/10.1016/0012-365X(83)90273-X).
Thus $2-o(1)\le a\le 1/c+o(1)$. Each edge has an independent
common neighborhood, so
$$
 \rho D^3\le nDt,\qquad c a^2\rho\le 1+o(1),\qquad
 4c\rho\le1+o(1).
$$

In the opposite direction let $v_d=\sum_x(d_x-D)^2/(nD^2)$.
For any link of order $d_x\ge t^2/L^2$ the mean degree $b$
there satisfies $t\ge d_x/(1+b)$ and $b<t$. Thus $\log b\sim L$
uniformly, and the triangle-free bound gives $b\ge(1-o(1))q d_x$.
The other links cost $o(nD^2)$ in the sum of squares. Therefore
$$
 \rho D^3\ge q\sum_x d_x^2-o(qnD^2),\qquad
 1+v_d\le a\rho+o(1).
$$
In particular $\rho\ge c(1+v_d)-o(1)$. At $c=1/2$ we necessarily
have $a\to2$, $v_d\to0$, $\rho\to1/2$, and almost every edge has
$(1+o(1))t$ common neighbors. Away from this ceiling the lower
bound need not give $1/2$.

## A test at two scales

Assume the ceiling $c=1/2$. For a vertex $x$ write $H=N(x)$,
and for an unordered edge $ij$ put $P_{ij}=N(i)\cap N(j)$.
Suppose $|H|\sim t^2/L$ and
$$
 B_x=\sum_{ij\in E(G)}\binom{|P_{ij}\cap H|}{2}
      \le t^{5+o(1)}.                                      \tag{1}
$$
For **every** $Y$ outside $H\cup\{x\}$ with
$|Y|=t^{3-o(1)}$ and $2e(Y)\le(2+o(1))q|Y|^2$, we get
$$
 e(H,Y)\ge (\sqrt2-o(1))q|H||Y|.                             \tag{2}
$$
Thus such a $Y$ cannot consist entirely of $y$ with
$|N(x)\cap N(y)|\le(\sqrt2-\epsilon)t$ for fixed $\epsilon>0$.
This is a lower bound on a cut with both sides allowed to be sublinear.
The test only needs the part of (1) with $ij$ in $Y$.

Write $S_{ab}=N(a)\cap N(b)$ for distinct vertices. Counting the two
pages first gives exactly
$$
 \sum_x B_x=\sum_{a<b}|S_{ab}|e(S_{ab}),\qquad
 \sum_{a<b} e(S_{ab})=\sum_{ij\in E}\binom{|P_{ij}|}{2}
 \le t^{7+o(1)}.
$$
Hence (1) holds for almost every root if the first sum is at most
$t^{8+o(1)}$, in particular if all distinct pairs have codegree
$t^{1+o(1)}$ or smaller. Use Markov with a slowly diverging
subpolynomial factor. The order condition holds for almost every
root by degree saturation. Conversely, if a positive fraction of
roots have sets violating (2) by a fixed margin along a sequence,
then on a subsequence the first sum is at least $t^{8+\delta}$ for
some fixed $\delta>0$. The part with $|S_{ab}|\le t^{1+\delta/2}$
is negligible there. This alternative involves the actual number
of edges on the common neighbors, not merely the largest codegree.

## Weighted deletion bound

Here the graph is arbitrary of order at most $t^4$. Put $Q=L^{-6}$.
On any induced subgraph assign weights $t^{-10}\le z_i\le Q$ and put
$$
 s_i=\sqrt{1/2+\log(Q/z_i)},\qquad M_i=2z_i s_i.
$$
A book consists of an unordered edge $ij$ and two distinct unordered
pages $a,b\in P_{ij}$. Write
$$
 m=\min(\max(z_i,z_j),\min(z_a,z_b)),\qquad
 W=L^8 z_i z_j z_a z_b/m.
$$
Then for all large $t$
$$
 (1+O(L^{-3}))\alpha(G)\ \ge \Phi=\sum_i M_i-2\sum_{ij\in E}z_i z_j-\sum_{\rm books} W. \tag{3}
$$
The choice of omitted factor $m$ has two uses. It makes the price
at least $L^8\min(z_i,z_j)z_a z_b$, and it leaves a derivative
credit large enough to pay for hitting both pages.

To prove (3) take a smallest counterexample to the bound with
factor $1+C L^{-3}$ for a sufficiently large absolute $C$, and
maximize $\Phi$ on the weight box. Put $Z_i=\Phi(G)-\Phi(G-i)$
at the same remaining weights. By minimality $Z_i>0$. Consequently
$d_i^z=\sum_{j\sim i}z_j\le s_i$, and the sum of prices of books
incident to $i$ is at most $M_i$. For each edge use its smaller
weight endpoint in the latter estimate. With $r_{ij}=\sum_{a\in P_{ij}}z_a$,
$$
 (L^8/2)(r_{ij}^2-Qr_{ij})\le 2\max_i s_i=O(\sqrt L).
$$
It follows that $r=\max_{ij\in E}r_{ij}=O(L^{-15/4})$, taking
zero for no edges.

No coordinate is at $Q$, since $M'(Q)=2s-1/s=0$ there,
and decreasing that coordinate has a strictly positive first-order
benefit from an incident edge, with all book prices nonincreasing.
Indeed $W/L^8=\min(z_i,z_j)\max(z_a,z_b)
\max(\max(z_i,z_j),\min(z_a,z_b))$. An isolated vertex can instead
be removed since $M_i\le M(Q)<1$ and it adds one to independence.
Thus the direction $\dot z_i=z_i s_i$ is feasible even at the
lower endpoint. It preserves ties and each book has logarithmic
derivative $\sum_{v\in\{i,j,a,b\}} s_v-s(m)$, where
$s(m)=\sqrt{1/2+\log(Q/m)}$. As $M_i-z_i M_i'=z_i/s_i$,
nonpositivity of the directional derivative gives
$$
 \sum_i s_i Z_i\le\sum_i z_i-\sum_{\rm books} W s(m).
$$

Delete the open neighborhood of $v$ and sum the losses weighted
by $z_v$. The individual costs contribute $\sum_i d_i^z Z_i$.
For a penalty hit in $h$ vertices the additional loss is
$(h-1)_+$ times the price, at most $\binom h2$ times it.
For edges this adds at most $2r\sum_{ij\in E} z_i z_j$.
For a book five pairs are edges, and the page pair has weighted
codegree at most $\min(s_a,s_b)\le s(m)$. Thus the additional book
cost is at most $\sum W(5r+s(m))$. Since $Z_i>0$ we have
$2\sum_{ij\in E}z_i z_j+\sum W\le\sum M_i=O(\sqrt L\sum z_i)$.
Deleting the pivot after its neighbors costs at most $M(Q)$.
Altogether the weighted closed-neighborhood loss is at most
$(1+O(r\sqrt L+Q))\sum z_i$. Some pivot therefore costs at most
$1+C L^{-3}$. Take it into the independent set and apply
minimality to the remainder. This proves (3).

## Passing to sets of different orders

Take finitely many disjoint classes $V_i$ of orders
$n_i=t^{1+b_i+o(1)}$, $0<b_i\le 2$. Set
$D_{ij}=e^\to(V_i,V_j)/(qn_i n_j)$ using ordered adjacency and
assign each member of $V_i$ weight $z_v=t u_i/(n_i\sqrt L)$
for fixed $u_i>0$. If $\sum W\le t^{1+o(1)}$ on their union, then
$$
 \frac{\alpha(G)}t\ge 2\sum_i u_i\sqrt{b_i}
             -\sum_{ij}u_i D_{ij}u_j-o(1).                   \tag{4}
$$
Indeed sample vertices independently with probability
$\pi=1/(L(1+\sum W/t))=t^{-o(1)}$. Then $\pi\sum W=o(t)$.
Give each retained vertex weight $z_v/\pi$,
which lies in the box for large $t$. Edge costs in expectation
are unchanged, each book costs $\pi W$ since it has four vertices
and a cubic price, and $s(z_v/\pi)\sim\sqrt{b_i L}$. Apply (3)
and average. This argument also works when the original graph is
larger but the tested union has order at most $t^4$.

For (2) use classes $H,Y$ of exponents $b_H=1,b_Y=2$.
The weights on $H,Y$ have orders $t^{-1+o(1)},t^{-2+o(1)}$.
Here are the required upper exponents, suppressing $o(1)$.

| Spine | Pages | Number of books | Price per book |
|---|---|---:|---:|
| $YY$ | $YY$ | 7 | $-6$ |
| $YY$ | $HY$ | 6 | $-5$ |
| $YY$ | $HH$ | 5 by (1) | $-4$ |
| $HY$ | $YY$ | 6 | $-5$ |
| $HY$ | $HY$ or $HH$ | 5 | $-4$ |
| $HH$ | $YY$ | 5 | $-4$ |

There are at most $t^{5+o(1)}$ total edges, $t^{4+o(1)}$
incident with $H$, and $t^{3+o(1)}$ within $H$. Each permits at
most $t$ pages. For $YY$ with an $H$ page count triangles at
that page first, at most $|H|\Delta t$. For $HY$ with an $H$
page count triangles on the internal $HH$ edge first, at most
$e(H)t$ up to orientation. In each case allow $t$ choices of the
other page. No $HH$ spine has a page in $H$ by triangle-freeness.
Each row thus contributes at most $t^{1+o(1)}$.
Since $D_{HH}\le1+o(1)$ and $D_{YY}\le2+o(1)$, (4) at
$u_H=1,u_Y=v$ gives $2v(\sqrt2-D_{HY})\le2v^2+o(1)$.
Send fixed $v>0$ to zero after taking the limit. This proves (2).

## Construction checks and limit of the argument

* The regular host in [Shangguan, Theorem 1.2](https://arxiv.org/pdf/2612.25127#page=2)
  has order $N\sim r^5$, degree $d\sim r^4/2$ and nonprincipal
  eigenvalues $O(r^2)$ for field size $r$. Thus the cubic trace
  differs from $d^3$ by $O(r^2Nd)=o(d^3)$. The
  [sample variance estimate](constructions-to-factorial-gap.md#a-factor-of-two-lost-in-the-random-sample)
  transfers $\rho\to1$ to the usual random sample. Its upper
  coefficient under the independence cap is at most $1/4$.
* For the [hexagon with words](constructions-to-factorial-gap.md#a-counterexample-to-forcing-the-overlap-from-local-counts)
  take $Y$ to be the first-letter class of $x$, excluding $x$.
  It has full order exponent with high probability, is independent
  and lies outside $H$.
  The first letter alone does not force a small cut to $H$.
  Already (4) on $Y$ alone has no book or edge cost and contradicts
  the independence cap. This example passes the near-half trace test.
* Ordered flags with the earlier/later cut obstruction are covered
  by the [existing link-cut test](flag-link-cuts.md). Neither a
  restriction on how the host was sampled nor a particular
  representation of the graph is assumed in (1)–(4).

The remaining possibility includes graphs in which every such
sparse pool has at least the stated crossing density. For example
the ordinary value $2q$ for the cut passes (2) with room to spare.
No argument here forces the required low cut from $\rho\to1/2$.
A proof by this route also needs to handle roots with large (1),
or bypass that price. This is a family reduction and leaves the
universal strict gain open.

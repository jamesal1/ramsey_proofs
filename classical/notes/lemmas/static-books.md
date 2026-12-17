# A static deletion potential for pairs of triangles

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026. Mathematical draft, outside Lean. Proof flow.
The idea combines the optimized marginal costs of [Ma and Yang, §4](https://arxiv.org/pdf/2612.22250v1#page=8)
with [clique thinning](clique-thinning.md) and [joint survival of two pages](page-pair-survival.md).
The potential bound (2) has no graph-size threshold. It recovers the factorial
upper coefficients at four and five with explicit errors for $\log t\ge20$.
The [signed comparison draft](book-signed.md) has better asymptotic errors but unspecified constants.

## Finite Ramsey consequences

Let $L=\log t\ge20$ and define

$$
F_3=L-1,\qquad
F_4=2L-\tfrac{11}{2}\log L-10,\qquad
F_5=3L-\tfrac{17}{2}\log L-17.
$$

For $k=4,5$,

$$
\boxed{R(k,t)\le\left\lceil\frac{t^{k-1}}{\prod_{i=3}^k F_i}\right\rceil.} \tag{1}
$$

Each $F_i/L$ increases on this range. The table gives strict upper bounds on
the multipliers inside the ceilings, valid from the indicated threshold onward.

| Minimum $L$ | Multiplier of $t^3/L^2$ at four | Multiplier of $t^4/L^3$ at five |
| ---: | ---: | ---: |
| 25 | 1.200 | 0.960 |
| 30 | 1.000 | 0.680 |
| 40 | 0.826 | 0.462 |
| 100 | 0.614 | 0.252 |

These are large orders even at the first threshold. No small Ramsey number
or leading coefficient improvement is claimed. For the triangle-free base
one can instead use the [Lean estimate](../../../off-diagonal/Discard/HitThree.lean)
with $F_3=L-4$. Formula (1) still holds with that change, with weaker multipliers.

## The potential

Use simple graphs. Write $c_{ij}=|N(i)\cap N(j)|$, including for nonadjacent
pairs. A book here is an unordered spine edge $ij$ and an **ordered** pair of
distinct common neighbors $a,b$. The pages $a,b$ can be adjacent. Give it a
label $h\ge\max(c_{ij},c_{ab})$. Keep labels unchanged when restricting the
graph during induction. Put $A=\sum_{ij\in E}c_{ij}$, $B=\sum_{ij\in E}c_{ij}(c_{ij}-1)$.
Thus $A$ counts triangles with a distinguished edge and $B$ counts books.

For any $s\ge1/2$, put
$$
x=e^{1/2-s}/16,\qquad u=x\sqrt{s},\qquad Q=s/u,\qquad
a_3=8x^2u,\qquad w_h=64u^3\min(1,6uh).
$$
Then, with $n=|V|$ and $e=|E|$,

$$
\boxed{\alpha(G)\ge P(G,s)=2un-2x^2e-a_3 A-\sum_{\text{books}}w_h.} \tag{2}
$$

The minimum lets a book pay a smaller penalty when both relevant pairs
have few common neighbors. A large label permits one of these pairs to
disappear together almost every time either vertex disappears. Its price
then has degree three in $u$ instead of four. This difference supplies one
extra unit in the derivative estimate below.

### Optimization and single-vertex costs

Suppose a counterexample with the fewest vertices exists and maximize $P$
in $s$ for that fixed labeled graph. The maximum is attained since $P\to0$.
At $s=1/2$, for mean degree $d$, the potential per vertex is at most
$2u-dx^2$. Multiplying by $1+d$ gives at most $(\sqrt{s}+x/2)^2<1$,
so the random-order bound $\alpha\ge n/(1+d)$ excludes this endpoint.

At the maximizer let $z_i=P(G,s)-P(G-i,s)$. By minimality $z_i>0$.
Each incident edge contributes a deduction $2x^2$ and the other penalties
are nonnegative. Thus $d_i\le Q-z_i/(2x^2)$, using $Q=u/x^2$.
Let $r$ be the maximum edge codegree, or zero if there are no edges.
If $6ur\ge1$, an endpoint of an edge attaining $r$ pays $64u^3r(r-1)$
just for its own books, less than $2u$. If $6ur<1$ the direct bound suffices.
Consequently
$$
ur\le u+1/\sqrt{32}\le u+9/50.
$$
Both $u$ and $su$ are at most $1/22$, by maximizing at $s=1/2$ and $3/2$
respectively.

Write $Z=\sum_i z_i$ and split the total book weight into $W_3$ for
$6uh\ge1$ and $W_4$ for $6uh<1$. The **left** derivative at the maximum
is nonnegative. At a tie the left branch is cubic since $u$ decreases.
Each penalty on $v$ vertices contributes $v$ times its weight to the
deductions in $Z$. Combining this count with $u'/u=-1+1/(2s)$ gives
$$
Z=n/Q-P'_-(G,s)-\frac{a_3 A}{2s}
 -\left(1+\frac{3}{2s}\right)W_3-\frac2s W_4.
$$
In particular, writing $y=QZ/n$,
$$
0<y\le1,\qquad
Q\left(\frac{a_3 A}{2s}+\left(1+\frac{3}{2s}\right)W_3+\frac2s W_4\right)
\le n(1-y). \tag{3}
$$

### Two-page overlaps

Delete the **open** neighborhood of a center $v$ first. The sum of the
individual costs over $N(v)$ understates the loss by $(b-1)_+$ times the
weight for each penalized configuration hit in $b$ vertices. Bound this
by $\binom b2$ and sum over centers. Every vertex pair contributes its
codegree. Deleting the center afterwards costs at most $2u$.

* The edge error summed over centers is $2x^2 A$.
* The triangle error is at most $3a_3(A+B)$. Indeed each triangle has three
  choices of spine, and the sum of its three codegrees over all triangles
  is $\sum_{ij\in E}c_{ij}^2$.
* Five of a book's six pairs are edges. The last pair contributes at most
  $Q$ by the degree bound, or at most $h$ by its label. Hence the error
  is at most $(5r+Q)W_3+(5r+1/(6u))W_4$.

Let $\delta=1/(3(s+3/2))$. These errors together are at most $1-\delta$
times the left side of (3). Here is the arithmetic, allocating $3a_3B$
one copy at a time to the respective books.

1. For $A$ the cost in units of $x^2$ is $2+24u\le4(1-\delta)$.
2. For a cubic book, in units of $w_h/u$ the cost is at most
   $5ur+s+24u/(64s)\le s+7/6=(1-\delta)(s+3/2)$.
3. For a quartic book in the same units it is at most
   $5ur+1/6+1/(16sh)\le 5/3\le2(1-\delta)$, since $h\ge2$.

All three follow from $u\le1/22$, $ur\le u+9/50$ and $s\ge1/2$.
The individual costs summed over centers are
$\sum_i d_i z_i\le QZ-Z^2/(2nx^2)$. The mean closed-neighborhood loss
is therefore at most
$$
y-y^2/(2s)+(1-\delta)(1-y)+2u\le1.
$$
Indeed $\delta(1-y)+y^2/(2s)\ge\delta-s\delta^2/2\ge5\delta/6$
and $2u(s+3/2)\le5/22<5/18$. Some center costs at most one.
Select it and invoke minimality on the remaining induced graph. This
contradicts the counterexample and proves (2).

## Sampling the input

Suppose the average degree is at most $D>0$. Choose $s\ge1/2$ with
$p=\sqrt{s}/(Dx)\le1$. Sample vertices independently with probability $p$,
then assign the smallest admissible labels **in the sample**. Apply (2) and
average. Every independent set found is independent in $G$. Write
$J=\sum_{\text{books}}(c_{ij}+c_{ab})$ in the input graph.
Conditional on retaining the four vertices, each relevant pair has two
forced common neighbors. The mean of the maximum is at most
$2+p(c_{ij}+c_{ab}-4)$ by adding the two excesses. Using $w_h\le64u^3$
or $w_h\le384u^4 h$ and $pu=s/D$ gives, for $n>0$,
$$
\boxed{\frac{D\alpha}{n}\ge s-\frac{8s^2 A}{nD^2}-
\min\left(\frac{64p s^3 B}{nD^2},
\frac{384s^4(2B+p(J-4B))}{nD^3}\right).} \tag{4}
$$
This step uses the first weight bound or the second for the entire sum.
Taking the minimum separately for each original book also works.
A graph with $B=0$ incurs only the linear triangle term.

### An independence bound with no forbidden clique or order assumption

Suppose $H=\log D\ge40$, and the average degree is at most $D$. Assume
$$
A\le nD^{5/3}/2,\qquad B\le nD^{7/3}/2,\qquad J\le nD^3.
$$
A sufficient condition is that every pair of distinct vertices has at most
$D^{2/3}$ common neighbors. For $J$ this uses the bound on the page pair
as well as the spine. Then
$$
\boxed{\alpha(G)\ge\frac nD\left(H-\tfrac92\log H-12\right).}
$$
Take $s=H-\tfrac92\log H-11\ge1/2$, so $p\le16e^{-11.5}H^{-4}$.
In the second alternative of (4) the loss is at most
$4H^2e^{-H/3}+384H^4e^{-2H/3}+384\cdot16e^{-11.5}<1$.
The cubic alternative by itself only gives a leading term
$(2/3-o(1))H$ under those numerical ceilings, since its book loss
can be as large in the estimate as $32p s^3D^{1/3}$. This is a
comparison of guarantees from (4), not an optimality statement.

### Four

In a $K_4$-free graph with $\alpha<t$, each vertex neighborhood is
triangle-free with maximum degree below $t$. By
[Shearer's bound](https://doi.org/10.1016/0012-365X(83)90273-X) the
independence ratio there is at least $(L-1)/t$. Indeed the function
$(d\log d-d+1)/(d-1)^2$ equals the integral of
$1/((1+v)^2(1+dv))$ over $v\ge0$, hence is decreasing in the mean
degree $d$. At $d=t$ it exceeds $(L-1)/t$. Thus degrees in the parent
are bounded by $D=t^2/(L-1)$ and edge codegrees are at most $t$.
Use $s=F_4+1$ and $p=16\sqrt{s}e^{s-1/2}/D$. Then
$p\le16\sqrt{2}e^{-9.5}L^{-4}<1$. The first alternative in (4)
and $A\le nDt/2$, $B\le nDt^2/2$ give a loss at most
$$
4s^2 t/D+32p s^3t^2/D
\le 16L^3e^{-L}+512\cdot 2^{7/2}e^{-9.5}<1.
$$
This gives $n<tD/F_4$, as required.

### Five

Take a $K_5$-free graph with $\alpha<t$. Put $V=t^2/(L-1)$ and
$D=tV/F_4$. By the preceding order estimates the maximum degree
is at most $D$ and edge codegrees are at most $V$. For an edge with
common neighborhood $S$, write $b=|S|$. The original thinning estimate
gives
$$
\sum_{a,b'\in S} c_{ab'}=\sum_v |N(v)\cap S|^2
 \le t\,|S|(D+tV), \tag{5}
$$
where the diagonal codegree is the degree. Indeed $|Y|^2\le t(|Y|+2e(Y))$
for $Y=N(v)\cap S$. Each edge inside $S$ occurs at most $V$ times.
The graph on $S$ is triangle-free, hence its maximum degree is at most
$t$. Thus $A\le nDV/2$, $B\le nDV^2/2$ and
$J\le(nD/2)(V^3+tV(D+tV))$.

Now set $s=F_5+1$. Then $p\le32\sqrt3 e^{-16.5}L^{-6}<1$.
The second alternative in (4), dropping the subtraction of $4B$,
bounds the loss by
$$
4s^2 F_4/t+192s^4\left[
 2F_4^2/t^2+p\left(F_4^2/(L-1)+F_4+F_4^2\right)\right].
$$
Since $F_4\le2L$ and $s\le3L$, this is at most
$$
72L^3e^{-L}+1536\cdot81L^6e^{-2L}
+192\cdot81\cdot6\cdot32\sqrt3\,e^{-16.5}<1
$$
for $L\ge20$. The parameters $s$ used at both orders exceed $1/2$ there.
This proves (1) after rounding. At five the unmarked cubic charge alone
would have a factor $V^2/D$ of order $t$. The quartic charge removes it.

## Diagnostics and limits

Exact count checks, priority-one
jobs `staticbooks1216a`, `staticbooks1216b` and `staticbooks1216c`, tested the three overlap
charges on 172 graphs with 1,007,340 ordered books. Two graphs violate
the charge omitting the page pair. The second run also checked sampling
on 46 small graphs, (5) on 31 complete four-partite graphs, and the
scalar inequalities with rational bounds. The third run certified the table
and the three loss estimates with rational lower sums for the exponential,
using the stronger triangle-free input. The additional printed decimal
examples are illustrative. The graph tests check individual identities.
The proof above supplies the general inequalities.

At six the edge neighborhood is only $K_4$-free. Its internal degree
bound in (5) becomes $V$ from the five-clique calculation in place of $t$,
and the available spine cap grows to order $t^3/L^2$. Even the generic
$2B$ term in (4) is then manageable, but the spine cube divided by $D^2$
is of order $t$ up to logarithms. Another level of collision accounting
would be needed for this route. The high-moment and many-hit proofs
already cover the leading coefficient at every fixed order.

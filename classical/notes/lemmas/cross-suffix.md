# A ternary gain from prefix ranks and end descriptions

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Fixed ratios](../../README.md) · [Two-minor coding](ratio-exponent.md) · [Suffix integration](integrated-suffix.md) · [Projected multiplicities](ternary-ends.md)

**Mathematical draft outside Lean.** Let $t/k\to3$, $\lambda=\log_3(3/2)$,
$u=1/\lambda$, $\delta=3-u$. Then
$$
 \boxed{\liminf_{k\to\infty} k^{-1}\log_3 R(k,t)
     \ge 1-u/6+.00132.}                                      \tag{1}
$$
This raises the [previous explicit gain](ratio-exponent.md) of
$.00118$. Logs are base three. We use $2.70950<u<2.70952$,
$.369<\lambda<.37$, $c_3=\log_3(6/5)>.165$.

**Proof flow.** Expose two ends and process the middle as in
[the two-end count](post-saturation.md#counting-both-ends-with-the-middle).
Integrate a rank bound depending on the prefix length. Use it first
to exclude too many middle stalls. On the other paths there are
more regular middle steps paying for the two-minor description.
Compare this spare payment with a second rank bound, obtained by
projecting off a small collection of actual stream labels in each
prefix. Use the stronger bound at each deficiency.

## Two stream properties

Take $0<s<1-u/6+.00132<.55$. Sample the [iid nonincident list](fixed-ratio-overlap.md#statement)
of length $\lfloor3^{sk}\rfloor$. Points and forms are marginally
uniform in projective dimension $k-2$. Fix $H=.272$ and $D=\lfloor Hk\rfloor$.
The following hold with high probability on either coordinate.

1. For any $j\le D$ entries at distinct positions, their rank $R_j$
   obeys $R_j/k\ge f(j/k)$ where
   $$
      f(x)=\min(.4x,.34x+.012).
   $$
   Indeed containment in a space of dimension $a=\lfloor kf(j/k)\rfloor$
   costs $(j-a)(k-1-a)-O(j)$ before counting positions, by the
   [subspace count](integrated-suffix.md#the-two-ends). On $0<x\le.2$,
   $(1-f(x)/x)(1-f(x))\ge.552$. On $[.2,.272]$ the expression equals
   $.65616-.2244x-.011856/x$ and is concave with both endpoints
   above $.551$. This beats $s$ with fixed slack after summing over $j$.

2. Let $0\le m'\le .01k$ be integral and let $W$ be spanned by
   $3m'$ labels at distinct stream positions. For disjoint groups
   of **other** positions of sizes $n_i\ge3$, each spanning dimension
   at most one modulo $W$, the total $E=\sum_i(n_i-2)$ satisfies
   $E\le 1.65m'/.289$. Indeed, given those $3m'$ labels, a group has
   probability at most $3^{-(n_i-1)(k-3m')+O(n_i)}$ by specifying
   one projected direction. This includes the case of zero projection.
   Counting positions leaves cost in units of $k$, before lower-order
   terms, at least $.97(n_i-1)-.55 n_i\ge.29(n_i-2)$. The defining
   positions cost at most $1.65m'$ in these units. Group patterns
   cost at most $2^E$, and $\sum_i n_i\le3E$. Thus summing over
   violations and $m'$ gives $o(1)$.

## Rank integrations

For a prospective independent subsequence of length $t$, take
the first $D$ points and last $D$ forms in reverse order on
the latter side. In either end write $h$ for rank divided by
$k$, $b=D/k-h$, and $d=m/k$ where $m$ is the maximum
[two-minor size](post-saturation.md#two-disjoint-minors) on
coefficients in the chronological basis of that end. In particular
$h\ge .10448-o(1)$ and $b\le .16752+o(1)$.

The rank integral gives
$$
 k^{-2}\sum_{j\le D} R_j\ge \tfrac12(h^2+.654b^2)-o(1).       \tag{2}
$$
Indeed integrate $\max(f(x),x-b)$ up to $D/k$.
After subtracting $h^2/2$ the integral is
$$
 \frac12\left[\frac23 b^2-
       \left(\frac23-\frac{17}{33}\right)(b-.12)_+^2\right].
$$
Its derivative equals $x-b$ at the crossing $x-f(x)=b$,
and the value is zero at $b=0$. This proves (2) since
$1-.12/.16752<.284$.

If $d\le .01$ we also have
$$
 k^{-2}\sum_{j\le D} R_j\ge \tfrac12(h^2+b^2)-4.8bd-o(1).     \tag{3}
$$
For each prefix choose its **own** maximal two-minor system,
of size $m'\le m$ since its coordinates embed with zero padding
in the full chronological basis. Its $m'$ rows and the $2m'$
basis entries on the chosen columns are distinct actual labels
by position. Modulo their span, all remaining rows are zero or
along one of the $R_j-2m'$ remaining axes by maximality
of the two minors. Group the $j-3m'$ other entries accordingly.
By property 2,
$$
 j-3m'\le2(R_j-2m'+1)+1.65m'/.289,\qquad
 R_j\ge j/2-2.4m-1.
$$
Integrate $\max(0,x/2-a,x-b)$ for $a=2.4d+1/k$.
If $b\ge2a$, the crossing with $x-b$ is at $2(b-a)\le D/k$
by the final rank bound, so the integral equals
$(h^2+(b-2a)^2)/2$. Otherwise $h^2/2$ suffices. This gives (3).

## Middle charges

Use the [regular and stall patterns](fixed-ratio-overlap.md#1-the-cost-of-a-prescribed-pattern)
on the entire subsequence. Costs are negative log probabilities for
prescribed positions divided by $k^2$, up to $o(1)$. A cost of
$3-u/2+.01074\lambda$ suffices since $.00132\cdot3u<.01074$.
For the preliminary exclusions below use the larger target
$3-u/2+.011\lambda$. Choices of positions cost $3^{(3s+o(1))k^2}$
in the union bound. Masks and marked steps cost $3^{o(k^2)}$.

Let $G$ be the total regular count, $g_i$ the preceding regular
count, $y=z_i/k$ the fractional log loss of available forms,
$v=(1-y)/\lambda$. We may discard $G/k<u-.15$ by the pattern
cost since $.15^2/2>.011$. Then $g_i/k\ge uy-.15-o(1)$.
For $y\le.5$ the [excess decay charge](ternary-improvement.md#two-refinements-to-the-pattern-bound)
improves $.15$ to $.011/(u(1-y)-.15)$, at most $.0049$ for
$y\le .1$ and $.0092$ for $y\le .5$.

At each middle stall use surplus $a$ in units of $\lambda k$
beyond $k$ before scaling, from the first applicable row.

| $y$ at most | $a$ | $l$ |
|---|---|---|
| $.10$ | $.70y/\lambda-.041$ | $.415$ |
| $.50$ | $.080$ | $.23$ |
| $.90$ | $.080$ | $.034$ |
| $.94$ | $.080$ | $.0145$ |
| $1$ | $\min(.080,v-.049)$ | $.024\lambda$ |

For nonpositive surplus use the basic stall bound. Otherwise apply
the [quadruple estimate](ternary-improvement.md#an-energy-witness-for-any-fixed-field)
with $\eta=\lambda a$, $\nu=1$. Each row has $2l<1-y-\eta$
with fixed slack. A large stall set would save
$l(g_i/k-2y-\eta)$, larger than $.011\lambda$ in each row.
Indeed lower bounds for the bracket are respectively
$.041\lambda-.0049$, $.070-.0092-.0296$,
$.35-.15-.0296$, $.63-.15-.0296$ and $.658-.15-.0296$,
up to $o(1)$. Use the small-set bound checked from the past
at each marked stall, as in the cited proof.

## Paying for the coding

Let $b_i,h_i,d_i$ denote the normalized data of the two ends.
Write $T_i$ for the **unscaled** excess avoidance cost of end $i$
over $\lambda h_i k$, so $T_i\ge c_3 d_i k$. The number of
middle regular steps divided by $k$ is $L=3-2H-S+o(1)$ for $S$
the middle stall count divided by $k$. Always
$L\ge u-.15-2H-o(1)$.

Before internal tests the end cost is at least
$$
 b_1+b_2+\lambda h_1 h_2
 +\frac{h_2T_1+h_1T_2}{2k}
 -\sum_i d_i\max(H,2b_i)-o(1).
$$
Indeed fixing the coefficients of dependent positions costs
$k-O(1)$ per position in the probability bound, offset by the
[number of descriptions](ratio-exponent.md#a-cheaper-description-of-two-minor-systems).
For cross avoidance, every basis entry on the second end must
avoid the whole first list, gaining $h_2T_1/k$ beyond the
basis calculation. Interchanging sides gives the other bound,
so use the average. Fix $T_1,T_2$ before choosing the estimate,
at a cost of only $3^{O(k)}$ possible domain sizes. Drop
basis-independence constraints after requiring the first basis
to realize its prescribed parameters.

Given the end lists, their internal tests cost at least
$\lambda k^{-2}\sum_{i,j} R_{i,j}-o(1)$ by the prefix rank
estimate for avoiding bases. The two uniform stream properties
were only used to constrain these exposed lists. At regular
middle steps pay the initial and final avoidance costs plus
$\lambda$ for each preceding regular middle step, up to $O(1)$
per step. Thus after paying for the descriptions the spare cost
on side $i$ is at least $d_i P_i$ where
$$
 P_i=.165(L+.052)-\max(H,2b_i)\ge0
$$
up to $o(1)$, since $.165(u-.15-2H+.052)>.341$ and
$2b_i\le .33504+o(1)$.

For $S\le .12$ the spare cost is larger, since $P_i\ge
.394-\max(H,2b_i)-o(1)$. We record the following improvement
to (2) after spending it, dropping the end index. Write
$b_*=\delta/(2+.75)<.106$. Then
$$
 k^{-2}\sum_{j\le D}R_j +dP/\lambda
 \ \ge\ \tfrac12\left[h^2+.75b^2-.25(b-b_*)^2\right]-o(1). \tag{4}
$$
For $d\ge.01$ this follows from (2) and $P\ge.0588-o(1)$,
since $2\cdot.01\cdot.0588>.096\cdot.37\cdot.1676^2$.
For $d\le.01$, $b>0$, use the maximum of (2) and (3). After
adding $dP/\lambda$, the resulting coefficient on $b^2/2$
is at least
$$
 .654+.346\min\left(1,\frac{P}{4.8\lambda b}\right).
$$
Indeed minimize the maximum of the two affine bounds in $d$
at zero or their intersection. For $b\le.155$, use $P\ge.084-o(1)$
to get a coefficient above $.75$. For $.155<b\le.16$ use
$P\ge.074-o(1)$ to get above $.743$ while the required coefficient
is below $.726$. For $.16<b\le.1676$ use $P\ge.0588-o(1)$ to
get above $.722$ while the required one is below $.7216$.
The case $b=0$ follows directly from (2).

## Optimizing the two charges

Put $(K,J)=(.654,.654)$ for $S>.12$, and $(K,J)=(.75,.50)$
for $S\le .12$. Redefine $b_*=\delta/(2+K)$ and set
$p=Kb_*$, $A=b_1-b_*$, $B=b_2-b_*$, $X=b_1+b_2+S$.
Combining the end and middle estimates gives cost at least
$$
 X+\frac{\lambda}2\left[(3-X)^2+
 K(b_1^2+b_2^2)-(K-J)(A^2+B^2)\right]-o(1)
$$
before stall surpluses. Indeed the square combines cross and
internal ranks with $L(h_1+h_2)+L^2/2$ from regular middle steps.

Each middle stall has surplus at least
$p-\max(0,.005+.70A,e+B/2)$, where $e=.016$ for the first
case and $.021$ for the second. In the earliest row use
$y\ge\lambda h_1-o(1)$, so the surplus is at least
$.70(H-b_1)-.041-o(1)$. In the last row the form costs at
least $yk-O(1)$ regardless of the point, which itself must
avoid the last basis. The surplus is at least
$$
 \max\{\min(.080,v-.049),H-b_2-v\}
 \ge \min(.080,(H-b_2-.049)/2)
$$
up to $o(1)$. The assertions follow by substitution, with
$p<.080$ in both cases.

Subtract $3-u/2+\lambda K\delta^2/(2(2+K))$ and divide by
$\lambda/2$. The remainder is at least
$$
 (A+B+S)^2+J(A^2+B^2)-2S\max(0,.005+.70A,e+B/2)-o(1).
$$
As in the [variable charge calculation](ratio-exponent.md#both-ends-and-the-variable-charge),
minimizing each branch over $A,B$ gives $c_J(\theta)S^2-2e'S$
where
$$
 c_J(\theta)=1-\frac{2J(1-\theta)+(1+J)\theta^2}{J(J+2)},
 \qquad (\theta,e')=(0,0),(.70,.005),(.50,e).
$$
For $S>.12$ these three coefficients exceed $.24,.30,.38$
respectively. Hence the remainder is at least
$.38\cdot.12^2-.032\cdot.12=.001632$ up to $o(1)$,
by checking each quadratic at $.12$ and its positive derivative there.
For $S\le.12$ the coefficients are $.20,.172,.30$ respectively,
so the remainder is at least $-.021^2/.30-o(1)$.
Both
$$
 \frac{.654(.29048)^2}{2(2+.654)}+\frac{.001632}2,\qquad
 \frac{.75(.29048)^2}{2(2+.75)}-\frac{.021^2}{.60}
$$
exceed $.01074$. Thus the cost suffices after union over all
position choices. The graph excludes $K_k$ by triangularity,
proving (1).

## A full band beyond the first switch

For $t/k\to r=u+\delta$ with $.15\le\delta\le3-u$ the same
argument yields
$$
 \boxed{\liminf k^{-1}\log_3 R(k,t)
       \ \ge\ 1-u/(2r)+.1275\,\delta^2/(ur).}                 \tag{5}
$$
This improves the coefficient $.62/5.24<.119$ before the deduction
in [the previous two-minor formula](ratio-exponent.md) throughout
this interval. At $r=3$ it implies (1). Here are the scaling checks.

Write $\delta_0=3-u$ and $\xi=\delta/\delta_0\in(0,1]$.
Replace $3$ by $r$ in the ratio terms of the probability count.
The target stream exponent stays below $.55$ by monotonicity.
Take end length $\lfloor H\xi k\rfloor$. Divide the normalized
end parameters $h_i,b_i,d_i$ and middle stall count $S$ by
$\xi$ to return to the original scale of the proof. Use the same
symbols for these rescaled quantities below.

* The rank bound $f(x)$ on the original stream implies the bound
  $\xi f(x/\xi)$ for $x\le H\xi$ by concavity. Property 2 still
  applies whenever $d\le.01$ since $m'\le .01\xi k$.
  Thus the right sides of (2) and (3), with rescaled variables,
  are multiplied by $\xi^2$. The description cost per end is at
  most $\xi^2 d_i\max(H,2b_i)$.
* Use preliminary exclusions at cost $r-u/2+.011\lambda\xi^2$.
  Discard $G/k<u-.15\xi$. The two excess decay errors for
  $y\le.1$ and $y\le.5$ are at most $.0049\xi^2$ and
  $.0092\xi^2$ up to $o(1)$. Keep the same $y$ intervals and
  multiply each surplus $a$ in the table by $\xi$, retaining
  the same $l$ except in the last row where $l=.024\lambda\xi$.
  More precisely, in the first row use $.70y/\lambda-.041\xi$
  and in the last use $\min(.080\xi,v-.049\xi)$.
  The first row has
  $2l=.83<.9-.070+.041\lambda\xi$ and the final row has
  $2l=.048\lambda\xi<.049\lambda\xi$. In the first row the
  saving is at least $.415(.041\lambda\xi-.0049\xi^2)$,
  in the middle three the old lower bounds still apply, and
  in the final row the old lower bound times $\xi$ suffices.
  All exceed $.011\lambda\xi^2$. The basis charges at each
  end scale by $\xi$ up to $o(1)$.
* The actual regular middle fraction satisfies
  $L=r-\xi(2H+S)+o(1)$ and $L\ge u-\xi(.15+2H)-o(1)$.
  Thus $L/\xi$ meets both previous lower bounds in their
  respective cases since $r/\xi\ge3$. The spare cost divided
  by $\xi^2$ is at least
  $d_i[.165(L/\xi+.052)-\max(H,2b_i)]-o(1)$.
  Thus (4) applies after the same rescaling.

On subtracting $r-u/2$, the basic expression
$\xi X+\lambda(r-\xi X)^2/2$ leaves exactly
$\lambda\xi^2(\delta_0-X)^2/2$. Every correction above likewise
has the common factor $\xi^2$. We can therefore keep
$b_*=\delta_0/(2+K)$ in the rescaled variables and all the same
stall errors and quadratic estimates. Both final numeric lower
bounds exceed $.01076$, which exceeds $.1275\delta_0^2$ since
$\delta_0<.2905$. This proves (5) by the same position union bound.

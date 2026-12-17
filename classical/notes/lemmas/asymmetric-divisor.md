# Reusing the asymmetric estimate in clique links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Joint entropy calculation](inverse-divisor.md) · Application with extra colors · Problem page

**Paper extension.** In the [two-color result](inverse-divisor.md#result)
one can lower $2.81$ to **$2.69$**. This uses the asymmetric bound twice.
First use it in links to lower the price of the next clique vertex
to $1.06$. Then use a shorter clique at the root. The price matters
because it limits the weight we can keep on an unexposed common neighbor.

Write $A=\log(t/(k^{3/2}\log t))$ and $Q=\binom{t+k-2}{k-1}$.
For $k,A\to\infty$ the proposed conclusion is
$$
 R(k,t)\le\left\lceil Q(2.69/A)^{k-2}\right\rceil .
$$
For $t\le k^3$ put $z=A/\log(t/k)$ and take $d(z)$ to be the larger root of
$$
 (d-2.5)(.6-z/d)=.114(1-z). \tag{1}
$$
Here $2.5<d(z)\le2.69$. We obtain the sharper
$\lceil Q(d(z)/A)^{k-1}\rceil$. One may take the minimum with
the [earlier asymmetric conclusion](inverse-divisor.md#a-smaller-charge-for-the-clique-vertex)
which is better for some large $z$. At $t\sim k^{1.88}$ we have
$z\to 19/44$. Substituting $d=2.65$ in (1) at this limit gives
left side strictly larger than right side. Thus the divisor exceeds
$.143\log k$ eventually.

## One more link estimate

Use the notation and hypotheses of the [joint count](inverse-divisor.md#the-joint-count)
with link caps through $(1-1/4096)j$. Start the raw density estimate
at $m\ge j/2048$, so the earlier arguments give $3.08$ at $j/128$,
$2.85$ at $j/8$ and the asymmetric estimate (11) at $j/4$.
Every error is still $O(E)$ with an absolute constant since all
remaining dimensions are fixed fractions of $j$.

For $m\ge j/2$ put $x=D_V$ for the clique set and $y=D_U$ for the
centers. Claim that
$$
 W\le S+O(E),\qquad S=1.06x+1.79y. \tag{2}
$$
Test $W>S+K'E$ for sufficiently large $K'$. We use the following
choices, with $b=1-a$. In every row $bS\ge x$ by the indicated
range, paying the atom cost. These cases cover all nonnegative
deficits, even when one is zero.

| Range | $a$ | $b$ | $\lambda$ |
|---|---:|---:|---:|
| $x\le3.5y$ | $.36$ | $.64$ | $.48$ |
| $3.5y\le x\le6.5y$ | $.25$ | $.75$ | $0$ |
| $6.5y\le x\le17y$ | $.14$ | $.86$ | $0$ |
| $x\ge17y$ | $.056$ | $.944$ | $0$ |

By the [mixed entropy inequality](inverse-divisor.md#a-smaller-charge-for-the-clique-vertex)
with $c=2.85$, $u=1.20$, $v=1.65$, for $\lambda\le\min(b,(1-a)/u)$
the right side bounding $W$ up to $O(E)$ is
$$
 \frac{(a-I_c(a)+\lambda(1-a)^v[1-(1-a)^u])x
       +(b-\lambda(1-a)^v)y}{ab},\qquad
 I_c(a)=\frac{1-(1-a)^{c+1}}{c+1}. \tag{3}
$$
For the first row $.477<.64^{1.65}<.48$, $.64^{1.20}>.584$
and $.64^{3.85}<.18$, so $I_c(.36)>.2129$. These rational comparisons
follow by raising to powers $20,5,20$ respectively. The two numerator
coefficients are bounded by
$$
 .36-.2129+.48\cdot.48\cdot.416<1.06\cdot.2304,\qquad
 .64-.48\cdot.477<1.79\cdot.2304.
$$
In the second row $I_c(.25)>.171$ since $.75^{3.85}<.75^{3.75}<.341$.
Thus (3) is at most $.422x+4y\le S$. In the last two rows
$I_c(a)\ge a-ca^2/2$ by the tangent at zero. Hence (3) costs
at most $ca x/(2b)+y/a$, bounded by $.232x+(50/7)y$ and
$.085x+(125/7)y$ respectively. Each is at most $S$ on its
range. This proves (2).

## Root test and transfer

Use the same mixed inequality (3) with $u=1.06,v=1.79$ from (2)
and $c=2.85$ unchanged. Take $a=.4$, $\lambda=.565$, and
$$
 b_0=\frac{.6-z/d(z)}{1-z},\qquad b=(1-10^{-5})b_0.
$$
For $0\le z\le.75$ the left minus right of (1) is negative at
$2.5$, nonnegative at $2.69$ and strictly increasing for $d\ge2.5$.
It increases with $z$ there up to $2.69$ since $.114>(d-2.5)/d$.
Thus $d(z)$ decreases and $.6\le b_0\le2.4$. In particular
$\lambda<\min(b,.6/u)$. Put $\varepsilon=10^{-6}$,
$P=A/d(z)$, $D=(1+\varepsilon)P$ and suppose
$x,y\le D$, $W>(1-\varepsilon)A$. The atom margin, divided by
$\log(t/k)$ at $j=k$, is at least
$$
 10^{-5}(.6-z/d)-\varepsilon(bz+z/d)
 \ge 3\cdot10^{-6}-2.1\cdot10^{-6}>0.
$$
Both coefficients in (3) are nonnegative. For equal deficits
the effective clique cost is
$$
 J=.4-I_{2.85}(.4)-.565\cdot.6^{2.85}
   =.4-1/3.85-(.565-.6/3.85)\cdot.6^{2.85}<.0453,
$$
using $.6^{2.85}>.216(1+.15/2)=.2322$ by $\log(5/3)>1/2$.
Consequently
$$
 W\le D(2.5+.11325/b)+O(E)
 \le P\frac{1+\varepsilon}{1-10^{-5}}
       \left(d(z)-\frac{.00075}{b_0}\right)+O(E)
 <(1-\varepsilon)A .
$$
The fixed gap $.00075/2.4$ absorbs the rounding factors and $E=o(A)$.

Use the [two-color induction](inverse-divisor.md#closing-the-two-color-induction)
with $d$ in place of the old denominator. The monotonicity and
$d>2.5$ give exactly the same seed and comparison between rows.
The binomial tangent supplies all the deeper caps. For $t\ge k^3$
the same half product suffices since $2<2.69$.
For the multicolor induction, freeze the
final $P,z,b$. Replacing $\log(t/k)$ by $\log(t/j)$ in the atom
margin costs $O(\log A)$ as before. No other error changes order.

The rational check
passed in job `asymdiv1216a`. It tests the four ranges
at their endpoints, the fractional powers, the atom and mixed cost
inequalities, and the comparison at power $1.88$. It does not verify
the graph argument.

This is a separate calculation from the review of the original
multicolor proof. It inherits the earlier mathematical drafts.
The threshold $t/(k^{3/2}\log t)\to\infty$ remains essential in
the present argument.

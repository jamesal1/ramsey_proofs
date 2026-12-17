# Carrying the small-row saving into the powered recurrence

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · [Main statements and compact comparisons](uniform-profile.md) · [Powered excess lemma](powered-excess.md#a-two-set-inequality) · [Rational checks](../../experiments/exchanges/ratio_hybrid/uniform_constants.py)

This paper argument is part of the uniform proof draft. It uses the
compact estimates (3) from the main page and the existing half product.
It has not been formalized or independently reviewed.

## Inductive estimate

Set $B=1-1/e$, $C=-\log B$, and $s=1/(e-2)$. Take $a$ to solve
$2a+e^{-a}=e$ in $[1.2100,1.2101]$ and put $b=2a-1$.
In particular
$$
 1+s=s(b+e^{-a}). \tag{4}
$$
The two terms on the right will come from the smaller blue target
and the smaller red target respectively. Let $L=\log k$ and
$$
 W(k,t)=\min\{k,t^a k^{-b}L^{-10}\},\qquad W(1,t)=1.
$$
We claim there is an absolute $M\ge1$ such that for all positive integers
$k,t$, with $w=W(k,t)$, $P=Mk^{10}$ and $T=t+3k$,
$$
 R(k,t)\le\left\lceil N\right\rceil,\qquad
 N=P\left(\frac{(e-1)T}{k}\right)^k e^{-w}. \tag{5}
$$
The earlier [finite powered bound](powered-excess.md) gives this for
any bounded range of $k$ after increasing $M$. Indeed $w\le k$ and
$(t+20k)/(t+3k)\le20/3$. All large-$k$ thresholds used below are
independent of $M\ge1$.

We induct on $k+t$. Two ranges can be handled directly.

* When $t\le250k$, $w=o(1)$ uniformly since $a<b$, and the compact
  bound for $G$ gives (5) with a fixed positive margin in log rate.
* When $t\ge k^2 L^6$, the [Lean half product](../../../off-diagonal/Discard/HalfBound.lean)
  applies with $m=k-2$. Indeed $m^2(\log t)^5\log\log t/t=o(1)$
  uniformly, since its maximum in this range occurs at the left endpoint
  for large $k$. Each factor
  $\log t-(1+5/i)\log(i\log t)$ for $1\le i\le m$ is at least
  $(\log t)/3$ eventually. Check $i<30$ directly and use
  $1+5/i\le7/6$ and $\log i\le(\log t)/2$ otherwise. Thus the ratio
  to $\binom{k+t-2}{k-1}$ is at most
  $2(k-1)(3/\log t)^{k-2}$ eventually, including the ceiling. This
  is $\exp(-\omega(k))$, which implies (5) by
  $\binom{k+t-2}{k-1}\le(e(t+k)/k)^k$ and $w\le k$.

For the remaining range $250k<t<k^2 L^6$, put $h=k/T$ and $u=w/k$.
Important uniform estimates are
$$
 0<h\le1/253,\qquad
 u\le L^{6a-10}=o(1/L),\qquad
 hw\le L^{6(a-1)-10}=o(1). \tag{6}
$$
For the last inequality use $h\le k/t$ and $a>1$.
The cap in $W$ is inactive both at $(k,t)$ and at $(k-1,t)$
for sufficiently large $k$. It is also inactive at $(k,j)$ for $j\le t$.
In particular
$$
 W(k-1,t)-w\ \ge\ (b+10/L)u. \tag{7}
$$
This follows by applying $(1-z)^{-d}\ge1+dz$ to the power of $k$
and to the power of $\log k$, using $\log(k/(k-1))\ge1/k$.

## The blue degree pays for part of the discount

Suppose an avoiding graph has $n=\lceil N\rceil$ vertices.
Take blue target $k$, red target $t$. Define
$$
 q=h/B,\quad D=b+10/L,\quad p=1-q e^{-2.99h-Du},
 \quad z=eh,\quad x=e^{-sz},\quad v=p^s-x.
$$
By induction the maximum blue degree is strictly below the unrounded
envelope at $(k-1,t)$. Its ratio to $N$ is at most
$$
 q(1-1/k)^{10}(1-3/T)^{k-1}e^{-Du}
 \le q(1-1/k)e^{-2.99h-Du}.
$$
We used $(1+1/(k-1))^{k-1}\le e$ and $3(k-1)\ge2.99k$ eventually.
Since $u=o(1)$ and $N/T\to\infty$ uniformly, the ordered red density
on the full vertex set, counting the diagonal in the denominator, is
at least $p+q/(2k)$.

We need a quantitative bound on $v$. First set $u=0$, holding the
other parameters fixed. For $1<s<2$,
$(1-d)^s\ge1-sd+s(s-1)d^2/2$ on $[0,1]$ by the sign of the third
derivative in $d$. Apply this at $d=q e^{-2.99h}$ and use
$e^{-seh}\le1-seh+(seh)^2/2$. Since $s(e-1/B)=1/B$, the resulting
lower bound for $v$ is at least $q$ provided
$$
 \frac{1-e^{-2.99h}}h+\frac{s-1}{2B}e^{-5.98h}
 \ge \frac{s e^2 B}{2}.
$$
The left side exceeds $3.273$ by $1-e^{-v'}\ge v'-(v')^2/2$,
$e^{-v'}\ge1-v'$ and $h\le1/253$. The right side is below $3.255$.

Restoring $u$ raises $p$ by $q e^{-2.99h}(1-e^{-Du})$. Convexity of
$p^s$ gives
$$
 \frac vq\ge1+s(1-qe^{-2.99h})^{s-1}e^{-2.99h}(1-e^{-Du}).
$$
Consequently
$$
 q\le v\le1-x<4h,\qquad
 k\log(v/q)\ge sD w-O(hw+w^2/k). \tag{8}
$$
The error is uniform. The product multiplying $s$ before the final
parenthesis is $1-O(h)$, $D$ is bounded, and $u=o(1)$.

## Retaining the discount on the second set

For every second set in the powered recursion with remaining red target
$j\le t$, induction gives
$$
 |Y|\le 2P\left(\frac{(e-1)(j+3k)}k\right)^k
           \exp\big(-w(j/t)^a\big).
$$
For $j=t$ use $n\le2N$ directly. Put
$$
 A=P(B/z)^k e^{3kz},\qquad l=\frac{e(j+3k)}{T}\in(0,e].
$$
The preceding upper bound is
$2A e^{zj}\exp[-k(l-1-\log l)-w(j/t)^a]$.
The usual tangent estimate discards the whole nonnegative deficit
$l-1-\log l$. Here we keep its quadratic part to pay for movement
away from $l=1$. In fact
$$
 l-1-\log l\ge (l-1)^2/(2e^2),\qquad
 (j/t)^a\ge e^{-a}-a\left(|l-1|/e+3h\right).
$$
The second inequality follows from
$0\le l/e-j/t=3h(1-j/t)\le3h$ and the derivative bound for the
power on $[0,1]$. Completing the square now gives
$$
 |Y|\le2A x^{-j/s}\exp\left(-e^{-a}w+3ahw+
                   \frac{a^2w^2}{2k}\right). \tag{9}
$$

## Combining the two savings

Apply (4) of the [powered excess argument](powered-excess.md) with
power $s$, split $p^s=x+v$ and second-set constant from (9).
At the root the lower bound on red density gives score at least
$N^{1+s}(q/(2k))^s$. The upper bound is
$$
 (t+k)q^s\,2^s A^s x^{-t} v^{-(k-1)}
 \exp\big(-s e^{-a}w+O(hw+w^2/k)\big).
$$
As in the original calculation,
$A^s x^{-t}q^{-k}=N^{1+s} e^{(1+s)w}/P$.
Cancel the common factors, use $(t+k)v\le4k$ and apply (8). This gives
$$
 P\le 4k(4k)^s
 \exp\left((1+s-s e^{-a}-sD)w+O(hw+w^2/k)\right).
$$
By (4) the coefficient of $w$ is exactly $-10s/L$. By (6) the error is
$o(1)+o(w/L)$ uniformly. The exponential is bounded above by a constant.
This contradicts $P\ge k^{10}$ for large $k$, proving (5).

The log power in $W$ gives useful room at the critical exponent $a$.
The main benefit of using the half product at the top of the range is
that the discount in (7) can keep increasing as $k$ decreases.

## Removing the polynomial prefactor

Write $r=t/k$ and $E(r)=(1+r)\log(1+r)-r\log r$.
For $r\ge250$,
$$
 \log((e-1)(r+3))-E(r)\le -C+\frac{5}{2r}.
$$
Indeed with $x'=1/r$ use $\log(1+3x')\le3x'-9(x')^2/2+9(x')^3$
and $(1+1/x')\log(1+x')\ge1+x'/2-(x')^2/6$ by the alternating series.
For $250k<t<k^2L^6$, Stirling's formula and (5) imply
$$
 \log\frac{R(k,t)}{\binom{k+t-2}{k-1}}
 \le -Ck+\frac52\frac{k^2}{t}-w+O(\log k). \tag{10}
$$
The error is uniform since $t$ is polynomially bounded. In this range
$k^2/t+w$ dominates $\log k$ uniformly. For example if $t\le k^{3/2}$
the first term is at least $\sqrt{k}$, and otherwise
$w\ge k^{1-a/2}/L^{10}$. Consequently the right side of (10) is at most
$$
 -Ck+2.55\,k^2/t-w/2. \tag{11}
$$
This also holds for $t\ge k^2 L^6$ by the direct product comparison.

For the [profile](uniform-profile.md) $f$, set $y=(r-1)/(r+1)$.
For $r\ge250$,
$$
 r(C-f(y))=(1+y)\left(.15+.14(1+y+y^2)
         +(C-.44769)\sum_{j=0}^{99}y^j\right)>2.58.
$$
All terms increase with $y$ and the lower endpoint is $249/251$.
Thus (11) proves the stated uniform profile in the entire tail.

Finally in the induction range,
$$
 \frac{w}{k^2/t}=\frac{t^{a+1}}{k^{2a+1}L^{10}} .
$$
For every fixed $\eta>0$ this tends uniformly to infinity for
$t\ge k^{(2a+1)/(a+1)+\eta}$. On that range (10) absorbs both the
positive term and its logarithmic error into $w/2$. The upper range
again follows from the half product. This proves (2) of the main page.
The exponent is a sufficient threshold from this argument, with no
claim of necessity.

## The exact sparse factor also follows without the density calculations

There is a shorter dependency path for (2) alone. It uses the finite
powered split and the half product. It does **not** require the compact
estimates, the two-set score in the dense range, or either numerical
interval checker. This argument is useful for checking the sparse claim
separately.

Take $T=t+20k$ in (5) and keep exactly the same discount $w$. The base
cases are handled as before. Use the half product for $t\ge k^2L^6$
and the powered induction on **every** smaller positive $t$. Now
$h\le1/20$ and set $p=1-q\exp(-8h-Du)$. The blue-degree comparison
holds because $20(k-1)\ge8k$ for $k\ge2$. Also $N/T\to\infty$ uniformly,
since $N/T=(P/k)(e-1)^k h^{1-k}e^{-w}$ and $w=o(k)$ in this range.

With $u=0$, the elementary bound in the
[original split](powered-excess.md#feeding-the-estimate-back-into-itself)
gives $v\ge q$. Explicitly $1-e^{-8h}\ge6h$ and
$s e^2 B/2<6$, so even the first-order lower bound on $p^s$ suffices.
Convexity then gives (8) with $8$ in place of $2.99$ in its proof.
The constants implicit in (8) remain uniform for $h\le1/20$. In (9)
replace $3k$ by $20k$ in $A$ and $l$, and $3ahw$ by $20ahw$ in the
error. The estimates (6) on $u$ and $hw$ still hold. The same cancellation
proves (5) with shift $20k$.

For $k^{\tau+\eta}\le t<k^2L^6$, Stirling and
$\log(1+20/r)\le20/r$ now give a log ratio at most
$-Ck+20k^2/t-w+O(\log k)$. The same power comparison absorbs the larger
cost into $w/2$, proving (2). The smaller shift $3k$ in the main proof
serves the different purpose of matching the uniform polynomial down to
ratio 250.

## Numerical constants

The [fraction check](../../experiments/exchanges/ratio_hybrid/uniform_constants.py)
bounds the exponential function at positive rationals up to 2 using
terms through degree 40 and a geometric remainder. It bounds
$C=\sum_{j\ge1}e^{-j}/j$ similarly. In particular
$.458675145<C<.458675146$, which validates both roundings in the
compact comparison. The root of $2a+e^{-a}=e$ is unique on the stated
interval by monotonicity.

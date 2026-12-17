# Adding two fixed-ratio witnesses

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

17 December 2026 · [Comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. Use base-$q$ logs and the iid nonincident law over
a fixed prime power $q>2$. Write $u=1/(-\log(1-1/q))$.
For every fixed $t/k\to r\ge u$ and every fixed $\epsilon>0$,
an independent $t$-set exists with high probability at
$$
 N=\left\lceil q^{(1-1/(2(r-u+1))+\epsilon)k}\right\rceil. \tag{1}
$$
The exponent agrees with the threshold at $r=u$. It improves the
uniform curve in [(1) of the open-end argument](extended-witnesses.md)
since $(u-1)/2>u^2/(8(u+2))$. The more specialized bounds can
still be stronger. This is an upper estimate for the iid threshold
before deletions.

## Addition law

Call $(p,a)$ feasible if at ratio $p$ the exponent $1-1/a$
suffices with any fixed positive margin. We may increase $a$ or
decrease $p$ down to one. Given two feasible $(p_i,a_i)$ with
$a_i>1$, put $a=a_1+a_2$. Then the following pair is feasible.
$$
 \left(\frac{a_1p_1+a_2p_2+a_1a_2}{a},\ a\right).             \tag{2}
$$
Equivalently the two quantities $a$ and $2ap-a^2$ add.

Use the [single middle subspace](moving-ratio.md#selecting-the-middle)
in $\mathbb F_q e_0\oplus U$ with $s=\dim U=k-2$.
Take $j=\lfloor\theta s\rfloor$ for $\theta=a_1/a$, and split the
stream in thirds. For the middle choose
$m=(a_1a_2/a+o(1))k$ consecutive blocks of equal length up to
leftovers. The other parts will give
$\lceil p_1(j+1)\rceil$ and $\lceil p_2(s-j+1)\rceil$ positions.
Choose $m$ as the remaining length for the requested $t$.

Use the candidate $j$-space $W$ with the point and form conditions
of the linked proof. Count one choice of index per block and a
space. At stream length $q^{(1-1/a+\epsilon)k}$ up to rounding,
the second moment contribution for $\ell>0$ common indices and
intersection dimension $j-d$ is at most a constant times
$\binom m\ell q^{E(\ell)}$ by the same intersection count, where
$$
 E(\ell)=(s/a-\epsilon s/2-2d)\ell-(j-d)(s-j-d).
$$
The margin absorbs the block splitting cost $O(\log k)$ per
coincidence. We have $E(0)\le0$, and
$$
 E(m)=sm/a-j(s-j)-\epsilon sm/2+d(s-2m)-d^2
 \le -\epsilon sm/3
$$
eventually, since $sm/a=j(s-j)+o(s^2)$ and
$m/s\to1/(1/a_1+1/a_2)>1/2$. Linearity gives
$E(\ell)\le-\epsilon s\ell/3$. Hence the nonempty overlaps sum
to $o(1)$ even after summing over $d$. The middle exists with
high probability.

Fix a successful $W$ using only this middle part. Apply the
[coordinate cancellation](extended-witnesses.md#two-end-transfer)
to the two fresh outer parts. Their dimension parameters are
$j+1$ and $s-j+1$, respectively. The logarithms of the expected
retained counts are
$j-s/a+\epsilon s+O(1)$ and $s-j-s/a+\epsilon s+O(1)$, up to
rounding and constant factors. Since $j/a_1=s/a+O(1)$ and
$(s-j)/a_2=s/a+O(1)$, concentration gives sufficient samples for
both inputs with positive margins. All cross pairings are one,
proving (2).

## Covering every ratio

Set $c=u-1$ and $x=r/u$. At $1\le x\le2$ the
[adjacent estimate](adjacent-witnesses.md) and the endpoint at
saturation permit
$$
 1/a=1-x/2+(x-1)^2/(3x)=(2x-x^2+2)/(6x).
$$
This is at least $1/(2(r-c))$ since
$(x-1)[u(2x-x^2+2)-(x+2)]\ge0$.

For any feasible $(p,X)$, an integer $l\ge2$ and
$$
 c+lX/2\le r\le c+l(p-c),
$$
take $l$ copies of the same seed at $a_i=2(r-c)/l\ge X$.
By (2) their sum permits $a=2(r-c)$ at ratio
$p+(l-1)(r-c)/l\ge r$. This proves (1) on that interval.
Use the following two specializations of the adjacent estimate.

* At $l=2$ take $p=8u/5$, $X=40/11$. This interval starts
  at or before $2u$ and reaches at least $c+54/11$ since $u>2.7$.
* For every $l\ge3$ take $p=3u/2$, $X=36/11$.
  These intervals start at $c+54/11$ for $l=3$, and overlap
  because $p-c=1+u/2\ge (4/3)(18/11)$.

This covers the entire half-line.

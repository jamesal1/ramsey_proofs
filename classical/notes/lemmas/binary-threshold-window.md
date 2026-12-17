# The binary iid threshold up to absolute constants

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · [Comparison](../targets/growing-flags.md#beyond-the-full-first-moment).
Mathematical draft. Logs are binary.

For the iid binary nonincident construction in dimension $k-2$, put
$$
 T=t\,2^{k-k^2/(2t)} .
$$
Uniformly for $t\ge k\to\infty$, the probability of an independent
$t$-set tends to zero for $N\le cT$ and to one for $N\ge CT$,
where $c=1/(16e)$ and $C=2^{13}$ suffice. This concerns the random
list before any deletions. In particular it locates the polynomial
factor $t$ even when the ratio varies.

**Lower side.** Write $m=k-1$. By the
[exact rank sum (2)](binary-ratio-prefactor.md#the-probability-for-a-prescribed-subsequence),
the probability for $t$ specified positions is bounded by
$$
 P_t\le (2^m-1)^{-t} 2^{m(m+1)/2}2^{t-1}.
$$
Indeed the quadratic exponent is maximized at $m$ and the binomial
weights sum to at most $2^{t-1}$. Thus
$P_t^{1/t}\le 8\,2^{-k+k^2/(2t)}$. Taking $c=1/(16e)$ gives
$\binom Nt P_t\le 2^{-t}$.

**Upper side.** Use the
[complete flag witnesses and notation of §7](fixed-ratio-overlap.md#7-the-binary-iid-threshold-is-sharp).
Set $n=k-2$, $M=n-1$, $R=t/M$, $b=\lfloor R\rfloor$ and $\tau=R-b$.
When $R\ge n/8$, $k^2/(2t)\le 5$ for large $k$, so a sufficiently
large absolute $C$ forces $t$ equal points by pigeonhole. They are
independent by nonincidence. Hence assume $R<n/8$. Take the common
block size $L=\lfloor N/t\rfloor$ so that
$$
 \log L\ge (1-1/(2R))n+12 .
$$
The stated $C$ suffices since
$k-k^2/(2t)-n+n/(2R)=2-(5k-6)/(2t)\ge-1/2$.
For $R<5/4$ place all levels of multiplicity two inside
$[n/3,2n/3]$, possible since there are fewer than $M/4$.
For other $R$ the order of the multiplicities is immaterial.

Fix a nonempty coincidence pattern with $\ell$ coincident blocks,
support $J$ of size $a$ and $\ell_j$ coincidences at level $j$.
The contribution in (5) of §7 can be sharpened to
$$
 n^{2\min(a,n-a)}2^{-ng-6\ell},
 \qquad
 g=a-\frac{a^2}{2M}-\frac{\ell}{2R}.
 \tag{1}
$$
Indeed, a common pair at $j$ forces $\pi(j)\le j$ and
$\pi(j+1)>j$. Whenever $j-1,j\in J$ this fixes $\pi(j)=j$.
At least $2a-n$ indices are fixed, by intersecting $J$ and $J+1$
inside $[n]$. Thus for the values on $J\cup(J+1)$ at most
$n^{2\min(a,n-a)}$ choices are required in the permutation sum.
Substitution of the new block size in (5) gives (1) since
$\binom{a+1}2-na^2/(2M)\le a/2\le\ell$.
There is a further saving available in (1). Before bounding
$B_j=n-2d_j$ by $n$ in the repeated terms of the permutation sum,
we may retain the factor
$$
 2^{-2\sum_{j\in J}(\ell_j-1)d_j}
 \tag{2}
$$
whenever it admits a uniform upper bound over the permutations
being counted.

**A quantitative gap.** Put $x=a/M$. The bound
$\ell/M\le\min((b+1)x,bx+\tau)$ gives
$$
 g\ge\frac M{2R}\max\{xA,(1-x)B\},\qquad
 A=2R-b-1-Rx,\quad B=Rx-\tau .
$$
Since $A+2B=b-1+Rx\ge Rx$, at least one of $A,B$ is at least
$Rx/3$. Hence $g\ge a\min(x,1-x)/6$. In particular for
$x\ge\delta=1/200$ we have
$g\ge\delta^2(M-a)/6$.

**Summing patterns.** If $\ell\le Ra/2$, then $g\ge a/4$.
For each $a$, there are at most $n^a 2^{(R+1)a}$ choices of
support and pattern. The total from (1) is $o(1)$ by $R<n/8$.

For $\ell>Ra/2$ each support has at most $2^{(R+1)a}$ patterns,
and $(R+1)a<4\ell$ for each such pattern. Thus one may pay for
all patterns on a support by replacing $-6\ell$ by $-2\ell$
in (1) and taking the maximum on that support.
When $x\ge\delta$, put $v=M-a$. The number of supports is at
most $n^v$. The total in this range is at most
$$
 \sum_{v\ge0} n^{3v+2}2^{-n\delta^2 v/6-2\delta M}=o(1).
$$
When $x<\delta$ and $R\ge5/4$, $(b+1)/(2R)\le4/5$.
Then $g\ge a(1-x/2-4/5)\ge a/6$, absorbing $n^{3a}$ from
support and pivot choices.

It remains to handle $x<\delta$ and $R<5/4$. For permutations
having $d_j<n/8$ at any level with $\ell_j=2$, the central
placement gives
$$
 D(\pi)\ge (j-d_j)(n-j-d_j)\ge n^2/25 .
$$
All indices at most $j$ with images at most $j$ form
noninversions with all indices above $j$ having images above $j$.
For these permutations sum directly. There are at most $n!$
permutations, their weight normalizer is at least one, and
the overlap ratio at each coincidence is at most $2^{n+5}$.
Even discarding the index probability, the contribution is at most
$$
 2^t n!\,2^{-n^2/25+2\delta n(n+5)}=o(1),
$$
since $\ell\le2a$ and $t<5M/4$.

For the remaining permutations put $h=\ell-a$, the number
of levels having two coincidences. Equation (2) saves at least
$nh/4$ bits. Together with (1) the effective gap satisfies
$$
 g+h/4\ge a(1-x/2)-(a+h)/2+h/4\ge a/5.
$$
This again absorbs $n^{3a}$ after summing patterns on each support.
All estimates are uniform. Since the no-coincidence term contributes
at most one, the second moment ratio is $1+o(1)$, and a witness
exists with probability tending to one.

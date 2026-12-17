# Triangle excess through trimming

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow. This builds on the [single-selection draft](single-round.md), including its crossing and terminal arguments. The finite identities have a separate diagnostic. The proof has not been independently reviewed or checked in Lean.

## Proposed bound

Let $L=\log t$, $m=\lfloor t^\beta\rfloor$ for fixed $0<\beta<1/2$, $b_0=L$ and $b_{i+1}=b_i+L-\log b_i$. The target is
$$
 R(m+2,t)\le\lceil\exp(b_m+O_\beta(L+L^5 m(m^2 L^2/t)^{13/6}))\rceil .
$$
This would put the upper bound within a polynomial factor of $e^{b_m}$ for every fixed $\beta<13/32$. The [Lean theorem](adaptive-recurrence.md) gives that conclusion below $1/3$, and the earlier single-selection draft below $3/8$. These cutoffs concern the size of the error. All three ranges of applicability already reach every fixed exponent below $1/2$.

## Set-up

Keep the [induction](single-round.md#parameters-and-induction) and small rows through $\lceil L^9\rceil$. At a larger row with preceding order bound $U=e^H$, put
$$
 p_0=H/t,\quad p=(H-\log H-100\log L)/t,\quad
 A=Hp,\quad Z=L^7,\qquad
 E_H=L^5\left(A^{13/6}+pH^{2/9}\right).
$$
Use divisor $D=pt-100\log L-CHE_H$ for a sufficiently large constant $C$. Here $H\le mL$, $A$ tends to zero polynomially in $t$, and $D\sim H$. The same induction gives $H\ge iL/3$ at row $i$ since earlier divisors are at most their log inputs. A counterexample can be restricted to $n=\lceil tU/D\rceil$, with $\alpha<t$, maximum degree at most $U$, and clique caps $np_0^s$ at all ranks used below.

Use the [selection, flags, and trimming](single-round.md#one-choice-per-round) with $n_j=n(1-p)^j$, $z=H+j\log(1-p)$ and $K$ the last index with $z\ge Z$. Write $N$ for current order and $y=N/n_j$. Drop at $y<1/\sqrt H$, including during trimming. On active states $y\le6$. At stage $z$ monitor rank 2 and all dyadic multiples of $r_0=\lceil L\rceil$ up to
$$
 S(z)=\min\{\sqrt{z/(1000L)},\sqrt t/(HL^2)\}.
$$
The cap is $2n_jp_0^s$ on every original $s$-clique neighborhood. Also use the partition marks for order as before. The first crossing probability is $O(Lt^{-2})$ by the [same entropy estimate](single-round.md#crossings-with-simultaneous-discards). This corrects the earlier choice $\sqrt t/(HL^3)$, which would give $L^4\sqrt A$ in place of $L^3\sqrt A$ in the heavy-center error. The enlarged cap still gives $pH S(z)^2L^2\le L^{-2}$, so the same crossing proof applies. At the largest active rank $s$, the [heavy-center test](single-round.md#two-uses-of-the-clique-cap) gives
$$
 \epsilon(z)=L^3(\sqrt A+1/\sqrt z),\qquad
 c_{vw}\le p^2N(1+O(\epsilon(z)))
$$
for all but $N^2t^{-5}$ ordered edges. Indeed fix $v$ and apply the test to the uniform measure on its neighborhood when $d_v\ge Nt^{-2}$. Then $c_{vw}\le p_0\exp(20L/s)d_v$ except at $Nt^{-5}$ centers. For smaller degrees use $c_{vw}\le d_v$. Trimming ensures $d_v\le pN$ at active states. Consequently the ordered triangle count satisfies $T\le p^3 N^3(1+O(\epsilon(z)))$.

## A lower bound that survives trimming

The important use of the remaining independence budget is local. At any noncrossing state of order $n_j/\sqrt H\le N\le 7n_j$, even partway through trimming, every subset $W$ of size $w\ge Nt^{-2}$ satisfies
$$
 \frac{2e(W)}{w^2}\ge p(1-O(\delta(z))),\qquad
 \delta(z)=L^5(A^{3/2}+1/z).
 \tag{1}
$$
Here $\log w=z+O(L)$, $\alpha(W)<t-j$, and $p(t-j)=z-\log H-100\log L+O(A)\le z$. The extra $O(A)$ comes from $-\log(1-p)-p=O(p^2)$.

To prove (1), run a fresh single-selection process in $W$ for $t-j$ steps with $q=p(1-B\delta(z))$ for a sufficiently large fixed $B$. For each dyadic rank $r\le S(z)$ the inherited cap is at most $wt^4p_0^r$ because $2n_j/w\le2\sqrt H t^2$. Monitor these sets and the partition blocks at twice this starting allowance times $(1-q)^l$ in inner round $l$. Rank 2 is unnecessary in this inner run. Write $\zeta=\log(w(1-q)^l)$. Then
$$
 \zeta\ge z-O(L)-q(t-j)-O(A)\ge B L^5-O(L)-O(A).
$$
Keep the ranks up to $\min(S(z),S(\zeta))$, and the same lower order cutoff $1/\sqrt H$ relative to the inner reference order.

Here are the details needed to reuse the crossing argument with the larger allowance. In the heavy-center test use $p_0\exp(40L/r)$ in place of $p_0\exp(20L/r)$. This absorbs the factor $t^4$ in the cap, with the same bound $Nt^{-5}$ on exceptional centers for inner order $N$. The mark size parameter before multiplying by $(1-q)^l$ is $wt^4p_0^r<w$. Its ratio to $w$ is at least $\exp(-rL)$. Hence the truncation with $\tau=e^{-12rL}$, the atom bound for $\lfloor\zeta/(1000rL)\rfloor$ draws and the $O(Hr)$ entropy bound on the label list all apply. In particular $\zeta\ge1000r^2 L$, $q\sim p_0$, and $qH S(z)^2 L^2=O(L^{-2})$. The same clipped inequality proves total crossing probability $O(Lt^{-2})$.

At each inner live state the ordered triangle upper bound relative to $q^3N^3$ has excess at most
$$
 O\big(B\delta(z)+L^3(\sqrt A+1/\sqrt{\zeta})\big).
$$
This follows from the largest active rank and $p_0/q=1+O(B\delta(z)+\log H/H)$. The [quadratic drift](single-round.md#why-the-triangle-cost-cancels) therefore costs in total
$$
 O\big(AB\delta(z)+L^3(A^{3/2}+p\sqrt z)\big)
 =o(B\delta(z))+O(\delta(z)).
$$
Indeed the integral of $1/\sqrt{\zeta}$ is $O(\sqrt z)$, and $p\sqrt z\le A/\sqrt z\le (A^2+1/z)/2$. The multiplicative factor is $1-O(A)$. The costs of dropping small orders, crossings, endpoints and trimming are $O(1/H+Lt^{-2}+t^{O(1)}e^{-L^5})$. If the starting density were below $p(1-2B\delta(z))$, the starting potential $1-2e(W)/(qw^2)$ would exceed $B\delta(z)$. Thus some path would finish all $t-j$ rounds, a contradiction. This inner proof uses only the earlier one-round upper estimate.

At a trimming deletion $d_v\ge pN-1$ and (1) on $N(v)$ gives
$$
 2e(N(v))\ge (1-O(\delta(z)))p^3N^2.
$$
The deletion removes exactly $3\cdot 2e(N(v))$ ordered triangles. At an active state (1) on the whole remainder and on each neighborhood of size at least $Nt^{-2}$ gives
$$
 M\ge(1-O(\delta))pN^2,\qquad T\ge(1-O(\delta))p^3N^3.
 \tag{2}
$$
For the second assertion use $\sum d_v^2\ge M^2/N$ and omit at most $N^3t^{-4}$ from this square sum.

## Pair cancellation inside a triangle

Track the signed excess
$$
 D_j^*=\frac{T/p^3-N^3}{n_j^3}
$$
on live states and use zero on dropped paths. Initially $D_0^*\le(p_0/p)^3-1=O(\log H/H)$ before trimming, by the edge and degree caps. Write $x_v=(1+d_v)/N$, $l_v=(1-p)/(1-x_v)$. For one triangle the probability of joint survival before trimming is at most
$$
 (1-p)^3+p^3+
 \sum_{\{v,w\}\text{ in triangle}}
 l_v l_w\left(\frac{c_{vw}+2}N-x_vx_w\right).
 \tag{3}
$$
Indeed inclusion-exclusion drops the nonnegative probability of deleting all three, and each pair correction is exactly the covariance of the two survival indicators.

On a typical edge the correction is bounded above by
$$
 O(p^2\epsilon(z)+1/N)+p((p-x_v)+(p-x_w)).
$$
Each vertex belongs to $O(p^3N^2)$ ordered triangles by the heavy-center bound applied at that vertex, since exceptional partners add at most $Nt^{-5}\cdot pN$. Equation (2) gives $\sum_v(p-x_v)\le O(\delta p N)$ and $\delta=O(\epsilon)$. Exceptional edges contribute at most $O(N^2t^{-5}(pN)p)=O(p^5N^3\epsilon)$ in total using the crude correction bound $p$. Thus
$$
 \mathbb E[T'\mid G]\le (1-p)^3T+O(p^5N^3\epsilon(z)).
$$
Here $p=O(\epsilon)$ and $1/N=o(p^2\epsilon)$. Jensen gives $\mathbb E[(N')^3\mid G]\ge(1-p)^3N^3$. The conditional increase of $D_j^*$ before cleanup is therefore at most $O(p^2\epsilon(z))$. Summed over steps this is $O(L^3(A^{3/2}+p\sqrt H))$.

A trimming deletion increases the signed excess by at most $O(\delta(z)N^2/n_j^3)$ by (1) and $N^3-(N-1)^3\le3N^2$. The sum of the expected trimming losses of $N/n_j$ is at most one. Indeed this ratio has unchanged conditional mean before cleanup, and cleanup only lowers it. Since $y\le7$ and $\delta$ increases along the clock, cumulative expected trimming cost through step $j$ is $O(\delta(z))$. Resetting the excess to zero at a crossing costs at most $7^3$ times its probability, and at a small-order stop at most $H^{-3/2}$ in total. Consequently, using (2) for the negative part and $p\sqrt H\le(A^2+1/H)/2$,
$$
 \mathbb E[(D_j^*)_+]=O(\delta(z)).
 \tag{4}
$$

## Returning to the edge drift

Put $d=(D_j^*)_+$. The upper bound on triangles gives $d\le O(\epsilon(z)y^3)$. In the quadratic edge drift the excess occurs as $d/y$, from the term $T/N$. Set the quotient to zero on dropped paths. By (4) and concavity,
$$
 \mathbb E[d/y]\le O(\epsilon(z)^{1/3}\delta(z)^{2/3})
 \le O\left(L^5(A^{3/2}+1/z)^{7/9}\right).
$$
The last inequality uses $\sqrt A+z^{-1/2}\le2(A^{3/2}+1/z)^{1/3}$. To see the normalization explicitly, put $J=(N^2-M/p)/n_j^2$. The correction to expected surviving ordered edges over $(1-p)^2M$ is at most
$$
 T/N+2M/N-(1-p)^2(p^2 M-2p^2(pN^2-M)).
$$
Using $T/N\le p^3N^2+p^3 n_j^2d/y$ and dividing by $p n_{j+1}^2$ gives a multiplicative loss $O(p^2)J$ and additive loss $O(p^2 d/y+p^3+1/n_j)$. The cumulative additive cost before cleanup is
$$
 O\left(L^5 p\int_Z^H(A^{7/6}+z^{-7/9})\,dz+p^2H+t^{O(1)}e^{-Z}\right)
 =O(E_H).
$$
The total small-order, crossing and trimming costs are $O(1/H+Lt^{-2}+t^{O(1)}e^{-Z})$ as before. The starting potential is at least $1-D/(pt)$, so some path finishes the $K$ rounds for $C$ sufficiently large.

Apply the [two-hit finish](single-round.md#recovering-the-end-of-the-clock) on this path. Changing $Z$ to $L^7$ leaves $T_0\rho^2=32ZpH$ polynomially small. The loss from $Y\ge Z-\tfrac12\log H-O(1)$, $\log(T_0\rho)=\tfrac12\log H+\log Z+O(1)$ and $6\log Y$ now totals at most $\log H+49\log L+O(1)$. Thus the selections including the finish exceed $t$ since $pt=H-\log H-100\log L$.

## Summing the rows

The log cost per large row is $O(\log H/H+E_H)$. The map $v\mapsto v+L-\log v$ is increasing and 1-Lipschitz above one. Summing the first term gives $O(L)$ by $iL/3\le H\le iL$. The second term contributes
$$
 O\left(L^5m(m^2L^2/t)^{13/6}
       + L^5m(mL)^{11/9}/t\right).
$$
The last term is $o(1)$ for $\beta\le13/32$ and is dominated by the first term for $\beta>13/32$. The small rows cost $O((\log L)^2/L)$ by the earlier calculation. The exponent of $t$ in the first term is $(32\beta-13)/6$, giving the proposed cutoff. The argument leaves the signed excess estimate divided by $y$ as a source of loss. A bound on $\mathbb E[d/y]$ directly at scale $\delta$ would improve the calculation further.

## Diagnostic and limitations

Priority-one job `triexcess1215` ran the exact arithmetic check on 152 graph and rate pairs, with 29,708 outcomes, 726 triangle tests and 1,088 vertex removals. It checks (3), the signed drift before the estimates on pair corrections, and the triangle count removed at a trim. The entropy bound in the restarted process, the asymptotic estimates and the final independent-set calculation rely on the mathematical argument. The restarted process uses only the earlier one-round drift, so its density conclusion is independent of the new triangle-excess bound.

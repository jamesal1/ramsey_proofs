# A balanced discard shift and the page count for fixed clique size

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. See the proof flow. This revises the last phase of [the pair-of-pages proof](page-pair-survival.md) and extends its early count by the [marked-path estimate](marked-paths.md). The result is unconditional in its graph hypotheses. The continuous deletion arguments have not been independently checked or verified in Lean.

## Result

Set $m=k-2$, $L=\log t$, $H_m^{\rm harm}=\sum_{j=1}^m1/j$ and
$$
 \kappa=\frac{(\sqrt2-1)^2}{8},\qquad
 B_m=m-H_m^{\rm harm}+\kappa(H_m^{\rm harm}-1).
$$
For each fixed $m\ge2$ the resulting bound is
$$
 R(m+2,t)\le \frac{t^{m+1}}{m!L^m}
 \left(1+B_m\frac{\log L}{L}+O_m(1/L)\right). \tag{1}
$$
At four $B_2=1/2+\kappa/2$ and at five $B_3=7/6+5\kappa/6$. These are strictly below the earlier draft coefficients $41/80$ and $19/16$, respectively, since $\kappa<1/40$. No uniformity in $m$ is claimed. The leading coefficient at five stays $1/6$.

For four and five the change of shift below suffices on its own, using the original pair-of-pages proof up to its equation (10). The extension to higher rows uses a separate clique count.

## The late phase

Use the [process and notation](page-pair-survival.md#the-process-and-two-times). The average degree is $U$, $H=\log U$, the current target degree is $q=FN/n$, and $P=1/q$. Here $N$ is expected order and brackets average sums over the surviving vertices divided by $N$. At $q\le Q=t/H$ write $r_i=d_i/q$, $u_i=r_i-1$ and choose the unique $\beta\ge0$ satisfying
$$
 \boxed{\qquad J=\langle(u-\beta)_+\rangle=\beta.\qquad} \tag{2}
$$
Keep the other late rates
$$
 h(r)=\max(0,(1+\beta-r)/2,3/4-r),\quad
 D=\langle r+h\rangle,\quad E=\min(1,\langle e_i\rangle),\quad
 e_i=2u_i(r_i+h(r_i)-1-\beta/2).
$$
Each vertex is selected at rate $P$ and discarded singly at rate $h(r_i)+8192 R_i/q^2$, where $R_i$ counts twice its incident triangles. Write $z$ for six times expected triangles divided by $Nq^2$, $b=P+8192z$, $v=s+100$, $\eta=v^{-4}$. As before $F'/F=\eta-E$, $s'=-1+s(\eta-E)$.

The function $\beta-J$ increases at slope at least one, starts nonpositive and eventually becomes positive. This gives local Lipschitz dependence of the solution on the finite law and $q>0$ for $N>0$. No time derivative of $\beta$ occurs in the argument. Each $e_i$ is nonnegative by monotonicity of $r+h$. At $\langle r\rangle=1$ the centering term cancels and the upper derivative of $\langle r\rangle$ is at most $z+2b-\eta<0$ up to the prescribed stops. Thus $\langle r\rangle\le1$, $\beta\le1$, $3/4\le D\le2$, and $1/2<\rho=D+b+E-\eta<4$ where $\rho=(\log P)'$.

### The scalar estimate

We claim
$$
 D\le1+\beta+O(E),\qquad
 \beta\le \lambda\sqrt E+2E,\quad
 \lambda=\frac1{\sqrt{6+4\sqrt2}}. \tag{3}
$$
It suffices to consider $E<1$. Where the floor $3/4-r$ is inactive, use
$$
 2(r+h)=2+\beta+u+(u-\beta)_+,\qquad
 e_i=u_i^2+u_i(u_i-\beta)_+.
$$
On the active floor $u<-1/2-\beta$ and $e_i\ge|u_i|/2$, so that its absolute deviation has average at most $2E$ and its mass is at most $4E$. The first inequality in (3) follows by averaging the first formula with the floor error, using (2).

Let $p$ be the mass of $u>\beta$. If $\beta>0$, then $0<p<1$ and the sum of $u$ in this range under the bracket law is $(1+p)\beta$. By Cauchy its contribution to $E$ is at least
$$
 2(1+p)^2\beta^2/p-(1+p)\beta^2.
$$
The negative deviations outside the floor have total absolute contribution at least $((1+p)\beta-2E)_+$. Their squared contribution is at least its square divided by $1-p$. Therefore with $a=(\beta-2E)_+$,
$$
 E\ge\left[\frac{(1+p)(2+p)}p+\frac{(1+p)^2}{1-p}\right]a^2
 =\frac{2(1+p)}{p(1-p)}a^2
 \ge(6+4\sqrt2)a^2.
$$
The last minimum occurs at $p=\sqrt2-1$. This gives (3), including $\beta=0$.

### Both stopping quantities

Use $Z=6\mathbb E\Phi_q/(Nq^2)$ from the [minimum triangle cover](book-cover.md#a-minimum-cover-after-the-switch). Each chosen edge has hazard at least $\max(r_i,r_j)+h(r_i)+h(r_j)\ge1+\beta$ by the affine part of $h$. Its price also decays at rate $\rho$ unless its codegree is at least $8q$, in which case the hazard alone exceeds $1+\beta+\rho$. The uncovered triangle argument only uses the floor, the nonnegative additional discards and $8192R_i/q^2$, so its lower hazard $33/16$ still holds. Therefore
$$
 Z'\le(D+b+2\rho-\min(1+\beta+\rho,33/16))Z,\qquad
 P'=\rho P .
$$
In the first branch of the minimum the coefficient is at most $1+\beta+O(E+b)$ by (3). The excess $(1+\beta+\rho-33/16)_+$ is $O(E+b)$ by (3) and the fixed $1/16$ margin. Thus both coefficients are at most
$$
 1+\lambda\sqrt E+C_0(E+b).
$$
Apply the [integrated scalar estimate (2)](book-cover.md#common-setup) with $p=\lambda$, $d=C_0$ and $\int b=O(1)$. It gives growth at most
$$
 O(1)e^{s(\tau)-s(x)}\left(\frac{v(\tau)}{v(x)}\right)^{\lambda^2/4}
$$
from the switch $\tau$. The coefficient is exactly $\lambda^2/4=\kappa$. The estimate completes the square against $(s-C_0)E$ when $s$ is large, so no strict slack in the quadratic coefficient is needed.

## Induction and the early phase

Write $s_i=t^{i+1}/(i!L^i)$ for the order scale, with subscripts distinguishing it from the time variable $s$. Set $A_0=t$, $A_1=t^2/(L-4)$, and for fixed $m\ge2$ put
$$
 A_m=\frac{t A_{m-1}}{\log A_{m-1}-\kappa\log\log A_{m-1}-K_m}.
$$
We show that every $K_{m+2}$-free graph with $\alpha<t$ has order $n\le A_m$ and, for a nonempty graph of mean degree $U$,
$$
 \delta=1-U/A_{m-1}\le O_m(1-n/A_m+1/L). \tag{4}
$$
The constants $K_m$ are fixed successively. The initial order bounds are immediate at zero and given by [the triangle-free theorem](../../../off-diagonal/Discard/HitThree.lean) at one. The deficit estimate is only needed at rows $m\ge2$. By induction the maximum degree is at most $A_{m-1}$ and the edge codegree cap is $A_{m-2}$. Set $\theta_m=1-1/(2m)$. For $U<\theta_m A_{m-1}$ the [two-hit estimate](two-hit.md#independence-estimate) at $\theta_m A_{m-1}$ gives $n\le(\theta_m+o(1))s_m$, since $\theta_m m/(m-1)>1$. This implies both claims in that range. Use $U\ge\theta_m A_{m-1}$ below. Thus $B_0=UH/t$ is an edge codegree cap, $H\sim mL$ and $B_0\asymp_m s_{m-2}$.

### Counting pairs with a large common neighborhood

For $m=2$ use the original [initial count and survival estimate](page-pair-survival.md#tracking-all-pairs-and-counting-surviving-books). For $m\ge3$ we give the count at general $m$. For an ordered $(m-1)$-clique $C$ let $l_C$ be the order of its common neighborhood. That link is triangle-free. The marked-path bound with $d=t$ implies
$$
 \sum_{z\ne w\text{ in the link}} f(c^C_{zw})\le
 O(A_1 t^2(1-l_C/A_1+1/L)),\qquad f(a)=a\min(1,La/t),
$$
where $c^C_{zw}$ denotes the codegree inside the link. Empty links contribute zero. Set $P_*=n\prod_{i=1}^{m-1}A_i$. Summed over $C$, the right side is
$$
 O_m(P_* t^2(\delta+1/L)). \tag{5}
$$
Indeed for a prefix with link order $l$ at row $j\ge2$, the sum over its one-vertex extensions of $1-l_{\rm child}/A_{j-1}$ equals $l$ times the mean degree deficit of that link, bounded by (4) at the previous rows. For the empty prefix the sum is $n\delta$ directly. Iterating with $l\le A_j$ on nonempty prefixes proves (5).

For fixed distinct $z,w$ let $J$ be their common neighborhood, $l=|J|$ and $B=e(J)$. The number of books with these ordered pages is $B$. Suppose $l\ge d_0 U$ where $0<d_0<1$, $\log(1/d_0)=o(L)$. Write $C_i$ for the number of ordered $i$-cliques of $J$, $C_0=1$, and $a_i=C_{i+1}/C_i$. Then
$$
 a_i\ge c_m d_0 s_{m-1-i}\qquad(0\le i\le m-1). \tag{6}
$$
Here and below positive constants may decrease a bounded number of times. The start follows from $a_0=l$. Given the assertion at $i\le m-2$, sum over $i$-cliques with link order $r\ge a_i/2$. These carry at least half the total order $C_{i+1}$. Put $j=m-1-i\ge1$. Such a link is $K_{j+2}$-free since $J$ lies in one original vertex link. Its order is $t^{j+1+o(1)}$ and its mean degree is at least $c_m r L/t$. Indeed if the mean were at most $r L/(4t)$, apply [the static-cap bound](discard-deletion.md#statement) at that target with $\lambda=1/j$. Its logarithm is $(j+o(1))L$ and the edge codegree cap is $A_{j-2}=t^{j-1+o(1)}$ for $j\ge2$, or zero for $j=1$. The resulting independence lower bound exceeds $t$. Consequently
$$
 C_{i+2}\ge c_m(L/t)\sum_{r\ge a_i/2}r^2
 \ge (c_m/4)(L/t)a_i C_{i+1},
$$
establishing (6) successively.

The contribution of these pages to (5) is the sum of $f$ on the common-neighborhood orders of ordered $(m-1)$-cliques of $J$. The sum of these orders is $C_m$ and the mean is $a_{m-1}$. At least half the sum is carried by entries at least half the mean. Since $C_2=2B$, (6) gives a lower bound
$$
 \Omega_m\left(\min(1,Ld_0)\, B d_0^{m-2}
                 \prod_{i=0}^{m-3}s_i\right).
$$
Thus the total number of such books is at most
$$
 O_m\left(n U B_0 t(\delta+1/L)\,
     d_0^{-(m-2)}/\min(1,Ld_0)\right). \tag{7}
$$
In particular the last factor is at most $d_0^{-(m-1)}$. One can alternatively use the original squared-codegree estimate throughout, obtaining this weaker power directly. No lower bound on the marked moment is assumed.

### Transferring the early survival estimate

Use the [early evolution](page-pair-survival.md#the-process-and-two-times) with
$$
 X=H-\kappa\log H-\log(1+H\delta)-C,\qquad Q=t/H,\qquad
 \sigma=\log(B_0 H/t).
$$
Here $C$ is a large fixed stopping offset. We check the dependence on the row in the argument through (10) of that note. For $m=2$ no change is needed. For $m\ge3$, $\sigma=(m-2)L+O_m(\log L)$. Until $\sigma$ or a prior stop, $P\le t^{-2+o(1)}$ and the switch cannot occur. The pair barriers have the same moving bound $10^8 B_0 e^{-x}P\le t^{-1+o(1)}$ and frozen bound $10^8 t H^2P\le t^{-1+o(1)}$. The number of monitored pairs is at most $e^{4H}$, by the random-order inequality. Thus the [same crossing estimate](page-pair-survival.md#tracking-all-pairs-and-counting-surviving-books) applies through $\sigma$. The triangle estimate up to that time is unchanged.

At labeling put $A=\int_0^\sigma(a+b+E)=O(\sqrt{H\log H})$, where $a=\langle(r-1)_+\rangle$ in that phase, and $d_0=e^{-A}/(4\cdot10^8)$. Write $T_*=nUB_0/6$. For the second moment of surviving edge codegrees the three ranges of initial page overlap $l$ give the following estimates.

* For $l\le d_0 U/H^2$, the book survival probability before any crossing is $O(e^{-4\sigma})$ since the integrated overlap correction is bounded. The initial count is at most $3B_0 T_*$, with $B_0 e^{-\sigma}=Q$.
* For $d_0 U/H^2<l<d_0 U$, use the bound $O(e^{-15\sigma/4})$ and the same two-draw count $O_m(e^{2A}H^4t T_*)$. For each $z$ with such partners, $d_z\ge d_0 U/H^2$, $d_z\le2U$, and $\sqrt t\,B_0/d_z\le t^{-1/2+o(1)}$. These give the same random-order comparison on the common neighbors of two draws in $N(z)$. Each pair has at most $A_{m-1}B_0/2$ possible spines. The saving $e^{-3\sigma/4}$ absorbs $e^{2A}H^5$.
* For $l\ge d_0 U$, use $O(e^{-3\sigma})$ and (7). This replaces the original $e^{2A}$ in the final estimate by $O_m(e^{(m-1)A})$.

The diagonal part is three times the triangle count, and the bad paths contribute at most $n^4 e^{-40H}$. Thus the moment at $\sigma$ is
$$
 O_m(e^{(m-1)A}(1+H\delta)Q T_* e^{-3\sigma}).
$$
The label cap is still $10^8tH^2$. Consequently the [weighted triangle bound](page-pair-survival.md#from-the-second-moment-to-the-later-switch) through the switch holds with the same replacement of $2A$ by $(m-1)A$. This only changes the fixed coefficients of $\sqrt E,E$ in the prefix estimate since $a\le\sqrt E$. Also $\tau\le H-L+\log H+O(1)\le (1-1/(2m))X$ for large $t$. Thus the prefix estimate still costs $O_m(1)$, and if the switch is reached,
$$
 \max(P(\tau),z(\tau))
 \le O_m(1)(1+H\delta)e^{-H+X-s(\tau)}. \tag{8}
$$
All estimates before the switch hold on truncated intervals to exclude the early triangle stop, since the upper bound for $z$ there is $\exp(-L+o(H))$.

### Closing the induction

Use $z/256\le Z\le z$. Combining (8) with the late growth comparison gives
$$
 \max(P,z)\le O_m(1)(1+H\delta)e^{-H+X-s}(H/v)^\kappa
 =O_m(1)e^{-C-s}v^{-\kappa}.
$$
The constants for sufficiently large $t$ are independent of the fixed offset $C$. Choosing it large enough excludes both late stops by boundedness of $e^{-s}(s+100)^{10-\kappa}$. At $s=0$ the integrated selection rate is $nX/U$ by $(s/F)'=-1/F$. Hence $\alpha\ge nX/U$.

Put $H_*=\log A_{m-1}$ and $h_*=H_*-\kappa\log H_*$. Since $\delta\le1-\theta_m$, the denominator $X$ is at least
$h_*-\log(1+H_*\delta)-O_m(1)$.
Using $\log(1+x)\le x/2+O(1)$ for $x\ge0$ gives, for sufficiently large fixed $K_m$,
$$
 X-(1-\delta)(h_*-K_m)\ge H_*\delta/3.
$$
The bound $n\le t U/X$ proves $n\le A_m$ and (4). Finally $\log A_{j-1}=jL-(j-1)\log L+O_j(1)$, so the denominator in row $j\ge2$ contributes relative correction $(j-1+\kappa)/j$. Summing proves (1), absorbing integer rounding in the remainder.

## How far this test goes

The scalar estimate cannot make $\kappa$ vanish by improving only the coefficient in (3). For $p=\sqrt2-1$ take $u=(1+p)\beta/p$ with probability $p$ and $u=-(1+p)\beta/(1-p)$ otherwise. For small positive $\beta$ the floor is inactive, the mean is zero, (2) holds and
$$
 D=1+\beta,\qquad E=(6+4\sqrt2)\beta^2.
$$
Optimizing $\beta-sE$ gives $\kappa/s$ for large $s$. This is a test of the scalar relaxation. It does not show such a law persists during deletion.

At five, the initial [marked-path leading estimate](marked-paths.md#consequence-for-five) meets a specific obstruction. In a typical triangle-free edge link at the ceiling of order $l\sim t^2/L$, take independent uniform vertices $i,j$ of that link. The [contact estimate](uniform-links.md#statements) gives $c_{ij}/L\to1$ in probability. Since the maximum degree is at most $t$,
$$
 \mathbb E(c_{ij}/L)=\frac{\sum_i d_i^2}{l^2 L}\le\frac{t^2}{lL}=1+o(1).
$$
Hence the convergence also holds in mean absolute error, by controlling the negative part first. On $c_{ij}\le2L$ the mark is at most $2L^2/t$, while $\mathbb E[c_{ij}{\bf1}_{c_{ij}>2L}]=o(L)$. This already forces the initial $M_e=o(1)$ from contact concentration alone. The overlap count (7) also only bounds the exceptional contribution from above. A leading improvement via this test requires a further constraint inconsistent with those contacts. The calculation does not cover the time integral of the moment in late remainders.

## Diagnostic

The exact diagnostic uses the previous minimum cover routine. The first test failed because a list of neighborhoods in graph iteration order was indexed by vertex label. Using a dictionary keyed by the labels fixed this mismatch. job `balance_cover_1215b` passed 414 rational degree laws, 480 cover drift tests and 160 double counts of marked clique extensions. Of these, 354 laws had positive shift, 360 cover tests had positive price and 35 counts were nonzero. Workspace and VM hashes matched for the diagnostic and both imported files. The tests check finite identities and inequalities only.

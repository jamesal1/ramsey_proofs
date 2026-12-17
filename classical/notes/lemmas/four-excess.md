# Four-clique counts and the cost of a neighborhood restart

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

15 December 2026. Proof flow · Lean lemmas · Diagnostic

**Mathematical draft.** The argument uses the crossing and terminal estimates of [one selection per round](single-round.md). Lean checks several finite steps, including the weighted sums that handle small surviving orders. The stochastic process, the restart bounds and the resulting Ramsey assertion have not been verified end to end.

## Proposed result

Put $L=\log t$, $m=\lfloor t^\beta\rfloor$ for fixed $0<\beta<1/2$, $b_0=L$ and $b_{i+1}=b_i+L-\log b_i$. The proposed unrounded upper bound $W_m$ satisfies
$$
 R(m+2,t)\le\lceil W_m\rceil,\qquad
 0\le\log W_m-b_m
 =O_\beta\left(L+L^{26}m\left(\frac{m^2L^2}{t}\right)^{5/2}\right).
 \tag{1}
$$
In particular the gap is $O_\beta(L)$ for $\beta<5/12$. The [previous draft](triangle-excess.md) gives $13/32$ for this comparison. The [verified recurrence](adaptive-recurrence.md) gives $1/3$. These are thresholds for a polynomial factor relative to the ideal upper bound.

Write $y$ for order divided by reference order. The earlier calculation bounds a normalized triangle excess in mean, then needs to divide it by $y$. Here we improve the mean bound first. A four-clique count limits the total cost of invoking a stronger density bound in the neighborhoods lost at trims. A two-sided degree estimate improves the random step. Neither improvement by itself suffices for the calculation below.

## Outer process and allowances

As in [the earlier induction](single-round.md#parameters-and-induction), $W_0=t$, $W_i=tW_{i-1}/D_i$. Keep $D_1=L-4$ and use $D_i=H-5\log H-1010$ through $\lceil L^{32}\rceil$, with $H=\log W_{i-1}$. These rows are in the two-hit range eventually. For larger $i$ choose
$$
 p_0=H/t,\quad p=(H-\log H-300\log L)/t,\quad A=Hp,\quad
 Z=L^{26},\qquad
 D_i=pt-100\log L-C H L^{26}(A^{5/2}+pH^{1/4}).
$$
Take $C$ sufficiently large. Uniformly $iL/3\le H\le iL$, since the divisors are between one and the preceding log order and $\log(iL)<2L/3$ eventually. Thus $D_i\sim H$, $A$ is polynomially small in $t$, and $H\ge L^{32}$ in the large rows. The induction in an avoiding graph of order $n=\lceil t e^H/D_i\rceil$ gives maximum degree at most $e^H$ and at most $np_0^r$ common neighbors per $r$-clique at every rank below. These follow by multiplying successive backward ratios. In particular $n p\sim e^H$.

Run the [single-selection process](single-round.md#one-choice-per-round) with reference $n_j=n(1-p)^j$, clock $z=H+j\log(1-p)$ and last index $K$ with $z\ge Z$. At order $N$ trim until every closed-neighborhood fraction $x_v=(1+d_v)/N$ is below $p$. Select a uniform center and remove its closed neighborhood. Each remaining vertex independently survives the flags with probability $(1-p)/(1-x_v)$. Each vertex thus has survival probability $1-p$ before further trimming. Test upper crossings before trimming. Drop the history as soon as $y=N/n_j<1/\sqrt H$, including during trimming. All remaining vertices extend the chosen independent set, so $\alpha<t-j$. In particular $p(t-j)\le z+O(L)$.

We use the scales
$$
 a(u)=(A^2+1/u)^{1/4},\qquad
 \epsilon(u)=L^3(\sqrt A+u^{-1/2})\le 2L^3 a(u),
 \qquad \delta(u)=L^8 a(u)^3.
$$
The clock decreases, so these three quantities increase. The outer process has $u=z\ge L^{26}$. A first restart runs down to at least $L^{14}$, and an auxiliary density proof runs down to at least $L^8$. We only use $\delta$ at $u\ge L^{14}$. There $\delta=o(1)$, and at $u\ge L^{26}$ we have $\delta=o(\epsilon)$ since $a^3\le O(A^{3/2}+u^{-3/4})$.

## Checking the restart hypotheses

In any of the three runs, retain the dyadic multiples of $r_0=\lceil L\rceil$ through
$$
 S(u)=\min\{\sqrt{u/(1000L)},\sqrt t/(HL^2)\}.
$$
Only the outer run needs rank 2 in addition. For each rank monitor original clique neighborhoods and blocks partitioning the whole starting set. The initial allowance is $w t^d p_0^r$ for starting order $w$, with $d=0,10,20$ at depths zero, one and two. Test twice the allowance scaled by the reference order fraction. Thus surviving order is at most six times reference order, and at most seven just before cleanup. The $L^2$ in the denominator of $S$ gives $L/S=O(\epsilon(u))$ while $pH S^2 L^2\le L^{-2}$.

A restart inside any set of size $w'\ge Nt^{-6}$ takes the parent's current clock $h$ as its initial clock. Its log order is $h+O(L)$, and the inherited caps are at most $2\sqrt H\,t^{6+d}w'p_0^r\le w't^{10+d}p_0^r$. All these allowances are smaller than $w'$ at dyadic ranks for large $t$. If the incoming deletion parameter is $q$ and the remaining independence budget is $T_0$ with $qT_0\le h+O(L)$, using a smaller parameter $q'$ for $l$ selections gives
$$
 u=h+l\log(1-q'),\qquad q'(T_0-l)\le u+O(L).
$$
Indeed $l(q')^2=O(A)$. This also explains why starting the clock at $h$ works when $\log w'$ differs by $O(L)$. The inherited ranks suffice as the clock decreases.

For precision, the following are the uniform changes to the [heavy-center](single-round.md#two-uses-of-the-clique-cap) and [crossing](single-round.md#crossings-with-simultaneous-discards) arguments.

1. For any active dyadic rank $r$ and probability measure of maximum atom $\le e^{-50r^2 L}$, at most $Nt^{-30}$ centers cover more than $p_0 e^{100L/r}$ of the mass in their open neighborhood. Otherwise apply the [weighted clique test](clique-crossing.md#a-weighted-clique-test) with $\lceil4r^2\rceil$ centers. The ratio of the cap to $Nt^{-30}(p_0e^{100L/r})^r$ is at most $2\sqrt H\,t^{d+30-100}\le t^{-48}$. The atom condition and the contradiction follow from $\log\binom{t+r-1}{r-1}\le2rL$. This is a deterministic statement for each measure.
2. For each mark rank $r$, use $s=\max(r,r_0)$, truncation $e^{-12sL}$ and $\lfloor u/(1000sL)\rfloor$ samples. The initial ratio of order to mark allowance is at most $e^{sL}$. The label list has log size $O(Hs)$. The current allowance has log at least $u-O(sL)$ and $u\ge1000s^2L$. As in the cited calculation, discarded tuples have mass at most $e^{-u/4}$ and the remaining conditional laws have maximum atom at most $e^{-0.7u}$. The hit fraction is $O(q')$ except with probability $O(t^{-30})$, by item 1 and the independent flags, since $q'\sim p_0$. All constants here are absolute, including for $s=r_0$.
3. For first-crossing probability $P\ge t^{-2}$ at this rank, the label entropy is $O(PHs)$ and the truncated page cost is $O(sL(P+A_*))$, in the notation of the earlier proof. The sum of $q'$ divided by the sample count is $O(sL^2)$ by integration down to the last active clock. Thus $v=A_*/P$ satisfies
$$
 1-q'\le v\le o(1)+O\left(\sqrt{q'HsL(1+v)}+q'Hs+\sqrt{q'Hs^2L^2}\right).
$$
Dividing by $v$ contradicts $q'Hs^2L^2=O(L^{-2})$. The total crossing probability is $O(Lt^{-2})$. This argument applies to each restarted graph separately. A restart is a proof by contradiction for a fixed induced graph, so no union over induced graphs or histories is needed.

Write $M,T,Q$ for ordered edges, triangles and four-cliques. At any noncrossing state, even within trimming, the largest rank gives
$$
 M(W)\le p_0(1+O(\epsilon(u)))|W|^2
 \quad (|W|\ge Nt^{-6}).
 \tag{2}
$$
Use item 1 on the uniform measure on $W$, then sum over centers in $W$. At a trimmed state with parameter $q'$, the same test on each neighborhood bounds $c_{vw}$ by $p_0(1+O(\epsilon))d_v$ except at $Nt^{-30}$ partners per vertex when $d_v\ge Nt^{-6}$. For smaller neighborhoods use $c_{vw}\le d_v$. This gives the upper triangle error $O(\epsilon+|p_0/q'-1|)$ relative to $(q')^3N^3$.

## The two density tests

Use $y=N/n_{\rm ref}$, setting all statistics to zero on dropped paths. For deletion parameter $q$ the two relevant statistics are
$$
 J=(N^2-M/q)/n_{\rm ref}^2,\qquad
 D_3=(T/q^3-N^3)/n_{\rm ref}^3.
$$
Here and below a superscript $+$ or $-$ denotes the nonnegative positive or negative part. We record two one-step bounds before cleanup. With $G$ the current trimmed graph,
$$
 \begin{split}
 \mathbb E[J'\mid G]&\ge(1-O(q^2))J
   -O(q^2D_3^+/y+q^3+1/n_{\rm ref}),\\
 \mathbb E[D_3'\mid G]&\le D_3+O(q^2\epsilon(u)).
 \end{split}\tag{3}
$$
The first is the [pair survival formula](single-round.md#why-the-triangle-cost-cancels), using $T/N\le q^3 N^2+q^3 n_{\rm ref}^2 D_3^+/y$. It applies in all runs. The second is used only at depths zero and one, once the coarse lower density bound below is available. For clarity, the pair covariance is
$$
 l_v l_w\left((c_{vw}+2)/N-x_vx_w\right),\qquad l_v=(1-q)/(1-x_v).
$$
For three vertices the survival probability is at most $(1-q)^3+q^3$ plus the three covariances. On typical edges the latter are at most $O(q^2\epsilon+1/N)+q(2q-x_v-x_w)$, because $|p_0/q-1|=O(\epsilon(u))$ at these depths. Each vertex is in $O(q^3N^2)$ ordered triangles by the per-vertex bound after (2). The sum of $q-x_v$ is $O(\delta qN)$ by the coarse test. When $\delta$ could exceed $\epsilon$ use the sharper bound $O((L^8(A^{3/2}+1/u))qN)$ from (4) below, which is $O(\epsilon qN)$ for $u\ge L^{14}$. Exceptional pairs contribute at most $O(t^{-30}N^3)$. Jensen on the order cube proves the second bound.

### Coarse test with no triangle input

For a state of depth zero or one with clock $h\ge L^{14}$ and parameter $q$, and every $W$ with $w=|W|\ge Nt^{-6}$,
$$
 1-\frac{M(W)}{qw^2}\le O(L^8(A^{3/2}+1/h))=O(\delta(h)).
 \tag{4}
$$
This also applies during trimming. At depth zero $q=p$. At depth one we require $0\le1-q/p=O(L^8(A^{3/2}+1/h_0))$ with $h_0\ge\max(h,L^{26})$ the starting clock of that run.

Set $\eta=B L^8(A^{3/2}+1/h)$ with fixed large $B$. If the deficit exceeds $2\eta$, restart in $W$ with parameter $q'=q(1-\eta)$ for the entire remaining budget. The final clock is at least $\eta h-O(L)-O(A)\ge L^8$ for $B>2$. Initial $J$ exceeds $\eta$ before trimming. By (2) and the first line of (3) the cumulative additive cost from pairs is
$$
 O\big(A\eta+L^3(A^{3/2}+p\sqrt h)+Ap\big).
$$
Indeed the term $|p_0/q'-1|$ is $O(\eta+L/H)$, the clock spacing is at least $q'$, and $p\sqrt h\le A/\sqrt h\le (A^2+1/h)/2$. This use of (3) requires no lower density at depth two. The multiplicative factor across the run is $1-O(A)$. Trimming a vertex of degree at least $q'N-1$ reduces the numerator of $J$ by at most $2/q'$. All trimmings and endpoint errors together cost $t^{O(1)}e^{-L^8}$. Dropping small orders costs at most $1/H$ in total and crossing costs $O(Lt^{-2})$. Thus some path completes all remaining selections, contradicting the independence budget. This proves (4) for the specified parameters.

For any $W$ of size at least $Nt^{-2}$, summing (4) over the neighborhoods inside $W$ gives
$$
 T(W)\ge(1-O(\delta(h)))q^3w^3 . \tag{5}
$$
Use $\sum_{v\in W}d_W(v)^2\ge M(W)^2/w$, omitting at most $w(Nt^{-6})^2$. The upper bound $T(W)\le (1+O(\epsilon(h)))q^3w^3$ follows from (2) in the neighborhoods and the heavy-center bound on all but $Nt^{-30}$ degrees into $W$. These arguments require no upper constraint on individual degrees during trimming.

### Strong test with the starting triangle count

At depth zero, $h\ge L^{26}$. For $w\ge Nt^{-2}$ set
$$
 R(W)=\left(\frac{T(W)}{p^3 w^3}-1\right)_+,\qquad
 F(W)=\left(1-\frac{M(W)}{pw^2}\right)_+.
$$
We claim
$$
 \boxed{ F(W)\le O\left(L^{14}\left(a(h)^4+a(h)^{5/2}\sqrt{R(W)}\right)\right). }\tag{6}
$$
If $F>0$, restart with $q=p(1-F/2)$, valid by (4) at depth zero. Initial $J\ge F/2$. If $Fh\le 4 L^{14}$ the result already holds. Otherwise the final clock exceeds $L^{14}$. Apply the depth-one case of (4) and (5) to this new run, including during its trims.

Before initial trimming $D_3\le O(R(W)+\delta(h))$. The second line of (3) costs $O(L^3(A^{3/2}+p\sqrt h))$ cumulatively. At a trim, (4) in the removed neighborhood shows that the increase in $D_3$ is $O(\delta(u)y^2/n_{\rm ref})$ since exactly three times the ordered edges in the neighborhood disappear from $T$. Over the whole run the expected sum of $1/n_{\rm ref}$ over trimmed vertices is at most one. This is the total expected decrease due to trimming of $y$, a martingale before cleanup. Resets at small orders and crossings cost $O(H^{-3/2}+Lt^{-2})$. By (5) the negative part is at most $O(\delta(u))$. Hence
$$
 \mathbb E D_3^+\le O(R(W)+\delta(u)).
$$
Also $D_3^+\le O(\epsilon(u)y^3)$ on active paths. Cauchy and $y\le 7$ give
$$
 \mathbb E[D_3^+/y]\le O(\sqrt{\epsilon(u)}(\sqrt{R(W)}+\sqrt{\delta(u)})).
$$
By the first line of (3) the cumulative cost of this term is at most
$$
 O\left(L^{11/2}p h\left(\sqrt{a(h)R(W)}+a(h)^2\right)\right).
$$
Here $\int_0^h a(u)^r\,du\le C_r h a(h)^r$ for $r=1/2,2$ by bounding $a(u)\le(h/u)^{1/4}a(h)$. The same bound applies to the left sums in advancing deletion time. Since $ph\le A\le a(h)^2$, the displayed cost, $O(Ap)$ and all cleanup costs are covered by the right side of (6). A larger $F$ gives positive final expected $J$ and a completed path, a contradiction. This proves (6). No part of this restart uses the four-clique argument below.

## How the four-cliques pay for restarts

We now work exclusively in the outer run. Put
$$
 D_4=(Q/p^6-N^4)/n_j^4,\qquad a=a(z).
$$
Initially $D_4\le(p_0/p)^6-1=O(L/H)$ by the degree, edge and triangle link caps. The rank-three cap is needed only at initialization. On a live state, for $W_v=N_G(v)$ write $x=d_v/(pN)\le1$. For $d_v\ge pN/2$, (5) gives
$$
 \frac{T(W_v)}{p^6N^3}\ge 1-3(1-x)+\tfrac18 R(W_v)-O(\delta(z)).
 \tag{7}
$$
Indeed $x^3\ge1-3(1-x)$ and $x^3\ge1/8$. For smaller degrees put $R_v=0$ and the lower bound without $R$ is automatic. Else put $R_v=R(W_v)$. By (4), the mean of $1-x$ is $O(\delta(z))$. Since $Q=\sum_v T(W_v)$, this gives $D_4^-=O(\delta(z))$ and
$$
 y^4\,\overline{R_v}\le O(D_4^+ + \delta(z)).
 \tag{8}
$$

For the random step use the second Bonferroni bound on four deletion events. Joint survival is at most $(1-p)^4+4p^3$ plus the six pair covariances. For each vertex the ordered four-cliques rooted there are $O(p^6 N^3)$ by the upper counterpart to (5), using the trivial cube when $d_v<Nt^{-2}$. The sum of degree deficits is $O(pN\delta(z))$ and exceptional pairs cost $O(t^{-30}N^4)$. As for (3), Jensen on the order fourth power gives conditional increase $O(p^2\epsilon(z))$ for $D_4$. The total cost is $O(\delta(z))$.

A trim removes $4T(W_v)$ ordered four-cliques, and $d_v\ge pN-1$. Thus (5) gives a signed increment at most
$$
 \frac{y^3}{n_j}\big(O(\delta(z))-c R(W_v)\big)
$$
for an absolute $c>0$. This uses $(d_v/(pN))^3\ge1-O(1/(pN))$ even during trimming. The resets cost $O(H^{-2}+Lt^{-2})$. Sum through any checkpoint, charge negative values by (8) and use monotonicity of $\delta$ as the process advances. With $y_\ell$ the order fraction just before an individual trim and $n_\ell$ its reference order, this yields
$$
 \mathbb E D_4^+ +
 \mathbb E\sum_{\ell\ {\rm trimmed}}\frac{y_\ell^3}{n_\ell} R(W_\ell)
 =O(\delta(z)). \tag{9}
$$

The decisive inequality for $0\le y\le7$ is
$$
 y^2(a^4+a^{5/2}\sqrt R)\le 8a^4 y+a y^3 R .
 \tag{10}
$$
It follows by squaring $a^2-\sqrt a\, y\sqrt R$. Apply (6) and (10) at every trim up to the checkpoint, using the final $a$, the expected trim mass bound and (9). This gives
$$
 \mathbb E\sum_{\ell\ {\rm trimmed}} y_\ell^2 F(W_\ell)/n_\ell
 =O(L^{22}a^4).
 \tag{11}
$$
Thus all upward trim errors in $D_3$ together cost $O(L^{22}a^4)$, up to negligible rounding. The proof uses $a\delta=L^8a^4$. The same inequality applied to live vertices with weights $y/N$ gives $\mathbb E[y^3\overline{F_v}]=O(L^{22}a^4)$ by (8) and (9), setting $F_v=0$ below $pN/2$.

## Improving the mean triangle error

The coarse argument for the second line of (3), including the coarse trim costs and (5), already gives $\mathbb E D_3^+=O(\delta(z))$ in the outer process. Here $D_3$ starts at most $(p_0/p)^3-1$. We now improve both sides of this estimate.

**Negative part.** With $W$ the whole remaining graph, $y^3 R(W)=D_3^+$. Apply (6) and (10) with weight $y$ to obtain
$$
 \mathbb E\left[y^3(1-M/(pN^2))\right]=O(L^{22}a^4).
$$
The quantity in parentheses is nonnegative after trimming. For $x=d_v/(pN)\ge1/2$, $M(W_v)/(p^3N^2)\ge 1-2(1-x)-F_v$ by $x^2\ge2x-1$ and $x\le1$. For $x<1/2$ the right side is nonpositive. Sum over vertices and use the live-vertex form of (11) to get
$$
 \mathbb E D_3^-=O(L^{22}a^4).
 \tag{12}
$$

**Codegree variance.** Take $k=\lceil Nt^{-6}\rceil$. For every $v$ with $d_v\ge pN/2$, apply (2) and (4) to $k$-sets and $2k$-sets inside $W_v$. Every two disjoint $k$-sets have at least $p(1-O(\epsilon))k^2$ edges between them by subtraction. For any fixed $k$-set $S$ fewer than $k$ vertices outside it can have degree into $S$ below $p(1-O(\epsilon))k$. Hence fewer than $k$ vertices in $W_v$ have degree there below $p(1-O(\epsilon))(d_v-2k)$, by taking $S$ to consist of any $k$ such vertices. Together with the per-vertex upper bound following (2),
$$
 c_{vw}=p d_v(1+O(\epsilon))
$$
for all but $k+Nt^{-30}$ neighbors of each such $v$. The factor $2k/d_v=O(t^{-5})$ is absorbed.

Put $b=p^2N$ for this paragraph. The squared deviation summed over oriented edges satisfies
$$
 V=\sum_{v\sim w}(c_{vw}-b)^2
 =O\big(p^5 N^4(\epsilon^2+\delta)\big).
 \tag{13}
$$
Indeed on typical edges the squared relative error is $O(\epsilon^2+(1-x)^2)$, whose sum is $O(pN^2(\epsilon^2+\delta))$ by (4). Low-degree vertices $x<1/2$ are $O(\delta N)$ in number and their nonexceptional codegrees are $O(b)$ by the upper bound after (2), including the trivial bound below $Nt^{-6}$. All exceptional edges together cost $O(N^2t^{-6}(pN)^2)$, which is negligible. Thus (13) holds pointwise.

**Random step.** In the sum of the three covariances over ordered triangles retain the sign of the first moment. Up to a factor three, their sum is bounded above by
$$
 \frac1N\sum_{v\sim w}c_{vw}(c_{vw}-b)+
 O(p^5N^3(\delta+p)+T/N).
$$
To verify this, use $1-p\le l_v\le1$ on the negative product, and
$p^2-x_v x_w\le p((p-x_v)+(p-x_w))$ for the closed-neighborhood fractions $x_v$. Sum deficits using the rooted triangle bound $O(p^3 N^2)$. The endpoints cost $2T/N$. Now
$$
 \sum_{v\sim w}c_{vw}(c_{vw}-b)=V+b(T-bM).
$$
The contribution from $T-bM$ after division by $N p^3 n_j^3$ is at most $p^2(D_3^++O(\delta))$ by (4). The triple term $p^3T$ in the survival estimate is smaller than the allowed error. By the coarse mean bound on $D_3^+$, (13) and Jensen on the order cube, the expected increase before cleanup is at most
$$
 O\big(p^2(\epsilon^2+\delta+p)\big)=O(L^8p^2a^2).
$$
Through a checkpoint $z$ the total is $O(L^8 A a(z)^2)=O(L^8a(z)^4)$. Add the starting excess $O(L/H)$, the trim cost (11), the reset costs and (12). The conclusion is
$$
 \boxed{\mathbb E D_3^+\le O(L^{22}a(z)^4).} \tag{14}
$$
The use of the coarse bound in the random step precedes (14), so there is no bootstrap assumption on the improved error.

## Edge cost and the cutoff

For $y\le a$ the pointwise bound $D_3^+\le O(L^3 a y^3)$ gives $D_3^+/y\le O(L^3 a^3)$. For $y>a$ divide (14) by $a$. Dropped paths contribute zero. Thus $\mathbb E[D_3^+/y]=O(L^{22}a^3)$. Inserting this into the first line of (3) and integrating gives a total additive cost from pairs of
$$
 O\left(L^{22}p\int_Z^H(A^{3/2}+u^{-3/4})\,du + H p^2\right)
 =O\big(L^{22}(A^{5/2}+pH^{1/4})\big).
$$
The initial edge potential is at least $1-D_i/(pt)$. The factor $1-O(A)$, small-order cost $1/H$, crossing cost $O(Lt^{-2})$ and exponentially small trimming cost still leave positive final expectation. Thus one history reaches the last checkpoint.

Use the [two-hit finish](single-round.md#recovering-the-end-of-the-clock) there. The surviving order satisfies $1/\sqrt H\le y\le 6$ and the rank-two cap gives $\rho=4p\sqrt H$. The residual budget is bounded by $T_0=2Z/p$, and $T_0\rho^2=32ZA$ is polynomially small in $t$. With $Y=\log(pN)=Z+\log y+O(1)$ the loss from replacing $Z$ by $Y$, together with $\log(T_0\rho)+6\log Y$, is at most $\log H+182\log L+O(1)$. The finish therefore gives more than $t$ independent vertices because $pt=H-\log H-300\log L$. This contradicts avoidance.

The map $h\mapsto h+L-\log h$ is increasing and 1-Lipschitz above one. Summing the log divisor costs over the rows gives
$$
 O_\beta\left(L+L^{26}m(m^2L^2/t)^{5/2}
                    +L^{26}m(mL)^{5/4}/t\right).
$$
Here the $\log H/H$ terms sum to $O(L)$ and the first $\lceil L^{32}\rceil$ rows cost $O((\log L)^2/L)$. The last displayed term is $o(1)$ for $\beta\le5/12$ and is dominated by the preceding term for larger fixed $\beta$. The main power of $t$ is $6\beta-5/2$, proving the claimed calculation (1). No endpoint claim at $\beta=5/12$ follows from this error.

## Evidence and outstanding checks

- FourExcess.lean proves the ordered-clique deletion identity at every rank, its four-clique specialization, the local degree tail, the signed covariance identity and the two weighted estimates. In the weighted estimates set the Lean parameter $b=\sqrt a$ and use $\sqrt R$ for the input of the restart sum, after factoring out constants. Kernel replay passed for these lemmas. The hypotheses on the sums still have to be supplied by the graph process.
- Priority-one job `fourexcess1215` checked 218 graph and rate pairs, 74,108 deletion outcomes, 3,532 triangles, 1,662 four-cliques and 1,850 trims with rational arithmetic. It tests the finite survival inequalities, the covariance decomposition and the count removed by trimming.
- The most consequential remaining check is an end-to-end proof of (6) with simultaneous flag deletion and a changing set of monitored ranks. The earlier verified adaptive theorem uses a different transition. A full Lean derivation of (1) would also require the terminal argument, the summed drift inequalities and the asymptotic comparison.

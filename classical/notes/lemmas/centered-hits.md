# Centered hits in the deletion process

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026 · Problem · [Lean estimates](../../../off-diagonal/Discard/CenteredHits.lean) · Exact checks

**Mathematical draft.** This is an extension of the [fixed hierarchy](clique-hierarchy.md). It uses that draft's weighted link induction, the [coarse density test](four-excess.md#the-two-density-tests) and the [two-hit finish](single-round.md#recovering-the-end-of-the-clock). Lean now proves the single-rank crossing estimate and the outer induction. The [rank-two argument](centered-closure.md) and [pointwise induction](pointwise-hierarchy.md#lean-proof) now give a complete Lean proof for every fixed $\beta<4/9$.

## Result and obstruction

Use $L=\log t$, $m=\lfloor t^\beta\rfloor$ for fixed $0<\beta<1/2$, $b_0=L$, $b_{i+1}=b_i+L-\log b_i$. For a fixed largest count rank $d\ge2$ put
$$
 B_2=2,\qquad B_{j+1}=(4+2B_j)/3,\qquad B_d=4-2(2/3)^{d-2}.
$$
These exponents count powers of $A=Hp$ directly. The proposed bound is
$$
 R(m+2,t)\le\lceil W_m\rceil,\qquad
 0\le\log W_m-b_m\le O_{d,\beta}(L)+L^{O_d(1)}m(m^2L^2/t)^{B_d}. \tag{1}
$$

| Largest count rank | $B_d$ | Strict cutoff $B_d/(1+2B_d)$ |
|---|---|---|
| 2 | $2$ | $2/5$ |
| 3 | $8/3$ | $8/19$ |
| 4 | $28/9$ | $28/65$ |
| 5 | $92/27$ | $92/211$ |
| 6 | $292/81$ | $292/665$ |
| Limit | $4$ | $4/9$ |

In particular rank six passes the previous limiting cutoff $7/16$. For any fixed $\beta<4/9$, choosing a sufficiently large **fixed** $d$ gives a polynomial factor relative to $\exp(b_m)$. This leaves the endpoint open.

Why keep the two-thirds power? Write $y=N/n$ for current order over reference order and $D_3=y^3(X_3-1)$ for signed triangle excess as in the [hierarchy](clique-hierarchy.md#clique-statistics-and-the-basic-density-test). Trimming one vertex changes $D_3/y$ by
$$
 \frac{\Delta D_3}{y-1/n}+\frac{D_3}{n y(y-1/n)} .
$$
At degree near $qN$ and neighborhood density near $q$, the first term can have vanishing leading coefficient. The second term then amplifies a positive surplus. Iterating this denominator change alone costs the ratio of the initial to the final $y$. The earlier scalar bounds allow $P_3=a$ and $y=(U_3/a)^{1/3}$ when $U_3\le a$. These observations leave open whether an avoiding graph realizes this concentration. Here we reduce $a$ itself.

## The modified process

Use $H$ for the log of the previous bound, $p_0=H/t$, $p=(H-\log H-C_0\log L)/t$ and $A=Hp$. Only large rows are considered, so $H$ exceeds a sufficiently large power of $L$ and $A$ is polynomially small in $t$. Use the [same clocks and allowances](clique-hierarchy.md#scales-and-deletion-process) with the following changes.

1. At clock $u$ monitor dyadic multiples of $r_0=\lceil L\rceil$ up to
$$
 S(u)=\min\{\sqrt{u/(1000L)},1/(A L^5)\},\qquad
 \epsilon(u)=L^6(A+u^{-1/2}).
$$
Include rank two separately in the outer process. The largest active dyadic rank gives $L/S(u)=O(\epsilon(u))$. These growing ranks supply common-neighborhood caps. The fixed ranks in (1) count cliques.
2. Use clocks at least $L^{40}$ in the modified runs, increasing this power at successive levels as needed. Maintain $|q/p_0-1|\le L^{12}(A^{3/2}+1/u)$ for the selection rate $q$, with the one terminal test adjustment specified below. In particular this discrepancy is $O(L/s)$ for each active dyadic rank $s$.
3. After high-degree trimming, $x_v=(1+d_v)/N<q$. Mark the exceptional vertices with $x_v<q(1-C_d'\epsilon(u))$ for a sufficiently large constant. Make the ordinary move on the entire graph, choosing a uniform center and deleting its closed neighborhood, then independently flagging remaining vertices with probabilities $(q-x_v)/(1-x_v)$. Remove every marked exception still present **before** the upper crossing test. For the crossing calculation use $f_v=q$ on exceptions and the ordinary deletion indicator elsewhere. Thus $0\le f_v\le D_v$ for actual deletion $D_v$, and $\mathbf E f_v=q$ even on exceptions. All selected centers still extend the independent set.

Here are the details that allow the third rule. Use $M=100(d+2)^3$ as in the hierarchy. Allow two extra restart levels in the cap bookkeeping, using at most $(d+3)(M+3)$ as the exponent of $t$ in the dyadic allowance, and increase the heavy-center constant to $100(d+4)(M+3)$. At each restart the loss is at most $2\sqrt H\,t^M$ from the ratio of reference order to subset order. The active ranks decrease along each run. For any active dyadic $s$, the [weighted clique test](clique-crossing.md#a-weighted-clique-test) therefore gives, for each vertex law of largest atom at most $e^{-50s^2L}$,
$$
 \nu(N(i))\le p_0\exp(C_d L/s)
 \quad\text{apart from at most }Nt^{-4M}\text{ centers }i. \tag{2}
$$
Indeed use $\lceil4s^2\rceil$ draws as in the [restart check](four-excess.md#checking-the-restart-hypotheses). This deterministic statement only needs the caps at the current history. Applying it with the largest rank to uniform measures gives ordered edge density at most $q(1+O_d(\epsilon(u)))$ on every set of size at least $Nt^{-M}$.

For the lower bound, run the **old** coarse test separately on any such set, with its old smaller dyadic schedule and ordinary flags, down to $L^8$. Its ranks are included initially because $A$ is polynomially small. Given $\alpha<T$ and $qT\le u+O_d(L)$, this proves
$$
 F_2\le O_d(L^8(A^{3/2}+1/u)). \tag{3}
$$
Indeed the extra cumulative discrepancy in the old proof is at most $O_d(A L^{12}(A^{3/2}+1/u))$, absorbed by the right side. The test uses no improved crossing estimate. The initial rate $p$ meets rule 2. Each rate reduction by $F_2/2$ is covered by (3), with a separate check for the terminal basic test below. There are only boundedly many reductions on any chain, and $1/u$ increases along it. This verifies rule 2 without circularity.

Suppose there are at least $b=\lceil Nt^{-M}\rceil$ exceptional vertices. Take a set $B$ of exactly $b$ of them and a uniform $b$-subset $C$ of its complement. Apply (3) to $B\cup C$ and the upper density bound separately to $B,C$. Subtraction gives at least $q b^2(1-O_d(\epsilon(u)))$ edges from $B$ to $C$. Averaging gives mean degree on $B$ at least $q(N-b)(1-O_d(\epsilon(u)))$, a contradiction. Thus fewer than $Nt^{-M}$ exceptions are removed per move.

Their removal changes each normalized moment of rank $j\le d$ by at most $O_d(t^{-M}q^{-\binom j2})$ per step, by counting tuples meeting them relative to the reference order. This is negligible even summed over $t$ steps. The order ratio is now a supermartingale before ordinary trims, which still bounds the expected sum of reciprocal reference orders charged to trims by one. Upper crossings use the smaller order after removal, and the small-order cutoff applies as before. In particular no estimate of the posterior mass on the exceptional set is required.

## Centering a conditional hit

Consider one monitored rank $r$ and put $s=\max(r,r_0)$. For a law $\nu$ of largest atom at most $e^{-0.7u}$ let $F=\sum_v\nu_v f_v$. For each history and each such law,
$$
 \mathbf E F=q,\quad
 \Pr(F>q(1+C_d''L/s))\le 2t^{-4M},\qquad
 \mathbf E(F-q)^2=O_d(q^2 L/s). \tag{4}
$$
To see the upper tail, on ordinary vertices apply (2) to the restriction of $\nu$ normalized to mass one. If the ordinary mass is below $t^{-4M}$ use that mass as the bound. Otherwise its normalized atoms still satisfy (2) because $u\ge1000s^2 L$. The closed center adds at most one original atom. Each ordinary flag has probability $O_d(q\epsilon(u))=O_d(qL/s)$, since $\epsilon(u)=O(L/s)$ for active $s$. Conditional on the center, weighted Hoeffding bounds the chance of exceeding the flag mean by $qL/s$ by $\exp(-2(qL/s)^2 e^{0.7u})$. Exceptional vertices contribute exactly $q$ times their mass. This proves the tail. For the variance use $F^2\le v F+(F-v)_+$ at $v=q(1+C_d''L/s)$ and the exact mean. An uncentered second moment would lose the factor $L/s$.

## Signed crossing calculation

Use the [single-selection stopping rule](single-round.md#crossings-with-simultaneous-discards). Suppose the probability $P$ of a recorded first crossing of this rank is at least $t^{-2}$. Use the old label posteriors $\pi_e$, their updates $\pi'_e$, $R_e=\pi'_e/\pi_e$ on positive weights, and page weights $h_v=\sum_{e:v\in S_e}\pi_e$ with update $h'_v$ computed even at deleted vertices. Write $b$ for the moving allowance at this rank. Before the move each mark has fewer than $2b$ live pages, and the next allowance is $(1-q)b$. The [label entropy bound](clique-crossing.md#information-at-a-page) gives
$$
 I=\sum_*\mathbf E\sum_e\pi_e\Phi(R_e)=O(PHs),\qquad
 \Phi(x)=x\log x-x+1 .
$$
Here $\sum_*$ includes expectation over active histories. Use
$$
 \tau=e^{-12sL},\quad \gamma=1/(200sL),\quad
 \Psi(0)=0,\quad \Psi'(x)=1+\gamma\log((1+\tau)/(x+\tau)).
$$
Then $1\le\Psi'\le1.1$. For $h\ge\tau$ and $h'\ge0$ the tangent gap is at least
$$
 \Psi(h)+\Psi'(h)(h'-h)-\Psi(h')
 \ge \gamma h Y^2/64,\qquad Y=\min(1,|1-h'/h|).
$$
This follows from the shifted entropy gap at $h+\tau,h'+\tau$ (Lean theorem `shifted_gap`). In particular it covers posterior increases.

The potential $\sum_v\Psi(h_v)/b$ starts at most $1.1P$ and ends at least $2P$ in expectation. Multiply the tangent bound by $1-f_v$, use $\mathbf E h'_v=h_v$ and telescope. With $\lambda_v=\Psi'(h_v)$ this gives
$$
 0.9(1-q)P\le
 \sum_*\mathbf E\sum_{h_v\ge\tau}\frac{\lambda_v h_v}b
 \left[f_v(1-h'_v/h_v)-\frac{\gamma}{128}(1-f_v)Y_v^2\right]+o(P). \tag{5}
$$
The small pages cost at most $O(tq\,\tau e^{sL})$ since $N/b\le 7e^{sL}$. Subsequent trims can only lower the potential. The signed factor in (5) is essential.

Give eligible pages mass $\lambda_v h_v/b$. Sample $k=\lfloor u/(1000sL)\rfloor$ marks independently through that page with the old conditional probabilities $\pi_e{\bf1}_{v\in S_e}/h_v$. Denote integration over this joint law, moves and all active histories by $\mathcal E$. The expected mass per step is at most $2.2P$. Conditional on the tuple, the page law is proportional to $\lambda_v h_v^{1-k}$ on its eligible pages. As in the [tuple calculation](clique-crossing.md#the-conditional-page-distribution), normalizers below $b e^{-u/4}$ give total tuple mass at most $e^{-u/4}$. For the others the largest atom is at most $1.1\tau^{-k}e^{u/4}/b\le e^{-0.7u}$ since $\log b\ge u-O_d(sL)$. Thus (4) applies separately to each good tuple.

Put $g_e=1-\min(R_e,2)$, let $G$ be its **signed** sample average, and let $m_v$ and $Z_v$ be the through-page means of $g_e$ and $(R_e-2)_+$ given the move. Then
$$
 m_v=1-h'_v/h_v+Z_v,\quad |m_v|\le\min(1,Y_v+Z_v),\quad
 \mathcal E Z_v=O(I),\quad \mathcal E k(G-m_v)^2=O(I).
$$
The last estimates use the mark size bound, $\lambda_v\le1.1$, conditional variance of independent draws and the scalar bounds $(R-2)_+\le2\Phi(R)$, $g^2\le4\Phi(R)$. Write $F$ for the conditional hit given the tuple and move. Conditioning first on the page, then on the tuple, yields
$$
 \mathcal E f_v(1-h'_v/h_v)
 \le\mathcal E f_v G=\mathcal E F G
 =\mathcal E (F-q)G+q\mathcal E Z_v . \tag{6}
$$
The last equality uses the posterior martingale identity. Taking a positive part before this subtraction would introduce a sampling bias.

Set $c=F-q$ on good tuples outside the upper tail in (4) and zero elsewhere. This changes the centered term by $o(P)$ since $|G|\le1$, there are at most $t$ steps and the two exceptional masses are negligible. Write $U=Cq$ with $C$ large enough that $|c|\le U$. Apply the [finite page estimate](../../../off-diagonal/Discard/CenteredHits.lean) with $\delta=\gamma/128$,
$$
 c m_v\le U(f_v+Z_v)+(1-f_v)(\delta Y_v^2+U^2/(4\delta)).
$$
Indeed on the fraction $f_v$ use $|m_v|\le1$, and on the rest use $|m_v|\le Y_v+Z_v$ and Young's inequality. The quadratic term cancels against (5). The remaining terms here and the clipping cost in (6) total
$$
 O_d(Ptq^2+q I+Ptq^2 sL)=O_d(P A s L).
$$
This is why the tangent gap is needed only on the surviving fraction.

For the sampling error use Cauchy and (4). With clock spacing at least $q$ we have $\sum_j q/k_j=O(sL^2)$ by integration. Consequently
$$
 \mathcal E(c^2/k)\le O_d(P q^2 (L/s)\sum_j 1/k_j)=O_d(P q L^3),
 \qquad
 |\mathcal E c(G-m_v)|\le O_d(P\sqrt{A s L^3}).
$$
Neither step assumes that the tuple noise is independent of the conditional hit. Dividing (5) by $P$ gives
$$
 0.9(1-q)\le o(1)+O_d(A s L+\sqrt{A s L^3}),
$$
impossible since $AsL^5\le1$. The union over monitored sizes costs $O(Lt^{-2})$ per run. There is no union over subsets at restarts.

## Substitution into the fixed hierarchy

Here $\lesssim$ allows constants and fixed powers of $L$ depending on $d$. Use
$$
 a(u)=(A^{B_d}+1/u)^{1/B_d},\qquad G_a(x)=a^{4/3}x^{2/3}.
$$
Then $A\le a$, $\epsilon\lesssim a$, and $G_a$ fixes $a^4$. The upper clique bounds from [the basic density test](clique-hierarchy.md#clique-statistics-and-the-basic-density-test) use (2) and hence hold with the new $\epsilon$. In particular $P_j\lesssim a$. The improved base case is
$$
 F_2(W)\lesssim A^2+1/h\le 2a(h)^2
$$
at starting clock $h$. Use the modified process in the coarse restart, with input $h\ge L^{100}$, $\eta=C L^{42}(A^2+1/h)$ and $q'=q(1-\eta)$. For $F_2>2\eta$ the final clock is at least $\eta h-O_d(L)-O(A)\ge L^{40}$. In this terminal run only, the rate has an extra relative discrepancy $O_d(L^{42}(A^2+1/h))$. This is $O_d(A+u^{-1/2})$ since $u\le h$ and $h\ge L^{100}$. It preserves (2)–(4), because the extra cost in the old coarse proof is multiplied by $A$, and it preserves the upper bound in (4) since $A+u^{-1/2}=O(L/s)$. There is no further modified restart below this one.

Initial $J=y^2(1-X_2)$ at $q'$ exceeds $\eta$. The cumulative pair cost in the [edge calculation](single-round.md#one-choice-per-round) is
$$
 O_d\left(A(\eta+|p_0/q-1|)+L^6(A^2+p\sqrt h)+Ap\right).
$$
Here the integral of $u^{-1/2}$ gives $O(\sqrt h)$ and $p\sqrt h\le A/\sqrt h\le(A^2+1/h)/2$. Together with the $O(1/H+Lt^{-2})$ drop and crossing costs and negligible rounding and exceptional deletions, this leaves positive expected $J$ after the budget is exhausted, a contradiction.

For precision the remaining substitutions in [the rank induction](clique-hierarchy.md#a-density-assertion-that-can-be-iterated) are as follows.

* Use $U_k\ge a^2$ and $U_{j-1}\ge G_a(U_j)$ in the admissible list. Formula (5) of that proof uses the new $B_j$ and $G_a$. Since $G_a^i(x)=a^{4(1-(2/3)^i)}x^{(2/3)^i}$, the prefix growth estimates hold with the new $B_d$. All $U_j\ge1/h$. The weighted transfer in (6)–(9) uses $j(2/3)^{j-2}\le2$ and the composition inequalities, unchanged.
* At each checkpoint of the [process estimate](clique-hierarchy.md#the-rank-k-process-estimate), the pointwise variance $V\lesssim a$ follows from the new upper codegree bound and the new density base case on links. The same four-clique identity gives $\mathbf E y^4V\lesssim S U_4$ where $S$ is the maximum moment ratio in that proof. For triangles the variance charge uses $A a^{1/3}U_4^{2/3}\le G_a(U_4)$ or $Aa\le a^2$ at rank three. Thus the inequality $S\lesssim1+S^{2/3}+AS$ still closes. Higher-rank costs, trim terms and reset estimates are unchanged up to the negligible exceptional deletions.
* In the [edge step](clique-hierarchy.md#closing-the-density-induction) the integral still costs $\lesssim qh\,a(h)^{1/3} U_3(h)^{2/3}$ because $1/(3B_d)+2/3<1$. The initial rate change contributes at most $\lesssim G_a(F_2)+a^4$ to the density estimate. If it dominates, $F_2\lesssim a^4\le a^{B_k}$. This gives the same local conclusion (4) of that proof with the new map. At each rank choose the threshold on $h F_2$ above the preceding input clock cutoff and then the input clock power larger still, as there. The full list of powers is finite for fixed $d$.

Finally use [the outer induction](clique-hierarchy.md#the-outer-row-and-the-second-error-term) with last clock $Z=L^J$ above these cutoffs and $C_0>7J+10$. The new active ranks are still below the row index because of the square-root clock cutoff. The initial $P_j=O_d(\log H/H)$ give $U_3(H)\lesssim a(H)^{B_{d-1}}$ for $d\ge3$. Keep the actual factor $A$ in the integral. Its cost is
$$
 \lesssim A a(H)^{(1+2 B_{d-1})/3}
 = A a(H)^{B_d-1}
 \lesssim A^{B_d}+A H^{-1+1/B_d}.
$$
For $d=2$ the direct estimate $L^6(A^2+p\sqrt H)$ gives the same two terms up to logs. Thus use the large-row divisor
$$
 D_i=pt-100\log L-C H L^P(A^{B_d}+A H^{-1+1/B_d})
$$
for sufficiently large fixed $P,C$. The small-order cost is still at most $1/H$ with no log multiplier. The rank-two monitor, terminal independence budget and two-hit finish are unaffected. Exceptional deletions only restrict the residual graph. The two sums in the excess over $b_m$ are bounded, up to log powers, by
$$
 m(m^2L^2/t)^{B_d},\qquad m(mL)^{1+1/B_d}/t .
$$
Their exponents of $t$ are $(1+2B_d)\beta-B_d$ and $(2+1/B_d)\beta-1$. The first is $B_d$ times the second. This proves the draft comparison (1) subject to the cited process arguments.

## Checks and remaining questions

[Lean](../../../off-diagonal/Discard/CenteredHits.lean) checks the finite hit variance inequality, signed centering, the estimate paying for deleted pages, the shifted entropy gap, the recurrence formula, rank six and the limit. The module built and passed kernel replay. The rational diagnostic tested a path, a cycle, the house graph, a complete bipartite graph and a ladder, using one through three draws. Broker run `centeredhit1215c` passed 346 tuples and 468 move checks. All 15 tests had nonzero clipping bias and hit variance, and three included forced deletion. These small graphs test the conditioning identities only.

The single-rank trial theorem now includes the passage from (4) to (6) using positive labels and a baseline weight on every page. The [pointwise argument](pointwise-hierarchy.md#lean-proof) proves the local independence estimate at every fixed rank. The end-to-end Lean comparison reaches every fixed exponent below $4/9$ for the polynomial-factor criterion. Improving the new limiting exponent further requires controlling the amplification at trims or reducing the pointwise error again. At present both the page cost $AsL$ and the sampling cost $\sqrt{AsL^3}$ constrain the monitor rank near $1/A$ up to logarithms.

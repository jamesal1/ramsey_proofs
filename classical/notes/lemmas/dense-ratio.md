# Changing the weight of the set being thinned

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

15 December 2026 · Problem and diagnostics · Integer calculation and replay

**Computer-assisted mathematical draft.** The proposed bounds are
$$
\limsup_{s\to\infty}\frac{\log R(s,5s)}s\le 2.4375972984,\qquad
\limsup_{k\to\infty}\frac{\log R(k,k)}k\le 1.2346413411.
$$
The ratio-five bound beats the selected comparison value 2.4528402 in [Chen, Fan and Wang, Claim 2.8(iii)](https://arxiv.org/pdf/2612.04894). The comparison value is an intermediate upper estimate, and this calculation does not establish priority over all other work. The calculation starts at the binomial bound. It uses no imported numerical Ramsey certificate.

The score and the two choices below come from Chen, Fan and Wang (CFW). The increasing weight and sampling argument follows the description of [Gu, 14 December, in the table of constants](https://teorth.github.io/optimizationproblems/constants/17a.html). We give the argument here to specify exactly what the calculation needs. The feature of this implementation is to keep a family of linear bounds at **every density in both colors** and recover new global linear bounds by interpolation within each density interval. The deletion here selects a vertex of an independent set in the red graph and removes its closed red neighborhood. The sparse adaptive recurrence is not assumed at constant density.

## Conventions

Write $f\lesssim g$ if for every $\epsilon>0$ we have $f\le g+\epsilon n+C_\epsilon$, where $n$ is the sum of the target clique orders. All constants may depend on the fixed rule parameters. Only finitely many rules are composed. A density plane $(U,V)$ at $d$ means that a graph with red density at least $d$ avoiding red $K_k$ and blue $K_j$ satisfies
$$
\log |G| \lesssim Uk+Vj.
$$
Use the global bound when $d=0$. For nonempty disjoint $X,Y$ assume no red $K_k$ in their union, no blue $K_j$ in $X$ and no blue $K_l$ in $Y$. A pair bound at $p$ means that whenever the red density between the sets is at least $p$,
$$
w\log|X|+\log|Y|\lesssim T=Ak+Cj+Bl.
$$

For pair bounds we require a small density margin. For each error allowance $\epsilon$, the estimate with that allowance must hold already at $p-\delta$ for some $\delta>0$. The initial pair bound is density independent, and the proof below supplies the margin at every subsequent step.

All coefficients are nonnegative. A global plane $(A,B)$ gives the initial bound with $w=C=0$. A pair bound gives a density plane at $p$ with coefficients $(A,B+C)/(1+w)$ by taking a balanced partition with cross density at least the original density and $j=l$. Such a partition exists by averaging. Singletons cost only a constant.

## Weight increment

Suppose the previous pair bound has weight $w_0$, right side $T_0$, and the same $p\in(0,1)$. Set $w>w_0$, $\Delta=w-w_0$, $b>0$, $\mu=e^{-b}$ and $0\le q_0\le\mu$. Assume $C\ge wb$. Use the following conditions.

* If $q_0>0$, take a density plane $(U,V)$ at **any** $d\le1-q_0$ and require $T\ge T_0+\Delta(Uk+Vj)$ coefficient by coefficient. If $q_0=0$ use $U=V=0$ without any density hypothesis.
* Unless $q_0=\mu$, for all $q\in[q_0,\mu]$ require
$$
 A\ge -\log p-w\log(1-q)+\frac{q}{1-q}
 F_p^{-1}\big(w\log(\mu/q)\big),\qquad
 F_p(z)=\log\big(p e^z+(1-p)e^{-pz/(1-p)}\big). \tag{1}
$$
Use the nonnegative inverse and the continuous limit at zero. For $q_0=\mu$ the rule uses only blue selections or the density plane.

Then the new pair bound holds. In the fixed-cost calculation $C=wb$, $C_0=w_0b$, $V=b$ and $B$ stays fixed. Thus the only update is $A\gets\max\{A_{\rm local}, A_0+\Delta U\}$.

### Slack and the score

Take an arbitrary small allowance $\eta n$ in the new bound. In a local step use red cost $A+\eta$ and blue cost $C+\eta$ (decreasing $k$ or $j$ respectively). In the case $q_0>0$ decrease the cutoff slightly to $q_*$ so $1-q_*>d$. In the blue-only case choose $q_*$ strictly between $e^{-(b+\eta/w)}$ and $\mu$. In other cases use $q_*=0$ if $q_0=0$. By continuity, (1) holds with strict room for red cost $A+\eta$ throughout the required interval after a sufficiently small decrease of $p$ to $p_*$ and of $q_0$ to $q_*$. The limit at zero is uniform locally in $p$, since $F_p^{-1}(z)\le z-\log p$. We can also replace the term $-\log p_*$ by $-(\log p_*)/\beta$ and the inverse term by $F_{p_*}^{-1}(\beta w\log(\mu/q))/\beta$ for fixed $\beta<1$ sufficiently close to one.

Choose $p_*<c<p$ close enough to $p$ for the previous bound as explained below. Take a sufficiently large fixed $\tau>\max(w,1/\beta)$, and put $r=\tau/(\tau-w)$, $s=\tau/(\tau-1/\beta)$. For red indicator $h$ on $X\times Y$ let
$$
 K=\max_{a,b'\ge0,\ \|a\|_r=\|b'\|_s=1}\sum_{iy} a_i b'_y(h_{iy}-c),
 \qquad \Phi=|Y|^{1-1/\beta}(K_+)^\tau .
$$
Uniform weights give $\Phi\ge(p-c)^\tau |X|^w|Y|$ at density at least $p$, and always $\Phi\le |X|^w|Y|$. It suffices to bound $\log\Phi$ by $T+\eta n+C_\eta$ on all pairs satisfying the clique assumptions, with no density restriction. At a putative violation minimize $k+j$ and then maximize the score over subpairs, discarding zero-weight rows. The clique assumptions pass to these sets. If any target equals one the clique assumptions already fail.

Write $\alpha_i=a_i^r,\ \nu_y=(b'_y)^s,\ W_{iy}=a_i b'_y(h_{iy}-c)/K$. Here are the score facts used below (CFW Lemmas 5–7).

1. The signed array $W$ has marginals $\alpha,\nu$ by stationarity. Every column has positive weight since removing zero columns would increase the score. Restricting to row and column sets of masses $u,m$ and renormalizing shows the score ratio is at least $u^wm^{1/\beta}(W(U,V)_+/(um))^\tau$ when $um>0$. With all columns, it is at least $u^w$.
2. Keeping the column factor $(|V|/|Y|)^{1-1/\beta}$ in the preceding restriction to columns alone gives $\nu(V)\le(|V|/|Y|)^{1-\beta}$ by maximality. Each row sees red mass $>c$ under $\sigma=b'/\sum b'$ by its positive row sum. Also $\|\nu-\sigma\|_1=o_\tau(1)$ uniformly. Indeed $g_y=|Y|\nu_y\ge1-\beta$ by applying the subset bound to the complement of a singleton. And $\nu\{g\ge z\}\le z^{-(1-\beta)/\beta}$ for $z\ge1$ by the same bound. Thus reweighting by $((1-\beta)/g)^{1/(\beta\tau)}$ and normalizing changes total mass in absolute difference by $o_\tau(1)$. In particular every row sees red $\nu$-mass at least $p_*$.
3. For each row, $\alpha_i\le\sum_y|W_{iy}|\le (|Y|/\Phi)^{1/w}$. Indeed $\sum_y|W_{iy}|\le\alpha_i^{1-w/\tau}|Y|^{1/(\beta\tau)}/K$. First bound $\alpha_i$ with this inequality and then substitute back.

### Finding a vertex with enough blue mass

Apply the preceding pair bound with error $\eta/4$ and density margin $\delta>0$, reduced if necessary to be below $p$. Choose $c>p-\delta/2$ and then $\tau$ so large that every row has red $\nu$-mass at least $p-3\delta/4$. Averaging over **uniform rows** shows that the columns with red degree at least $(p-\delta)|X|$ carry $\nu$-mass at least $\delta/4$. By fact 2 they form a set $Y_0$ of size at least $(\delta/4)^{1/(1-\beta)}|Y|$. Thus
$$
 w_0\log |X|+\log|Y|\le T_0+\eta n/4+O(1).
$$
Put $H=Uk+Vj$. The putative violation and $\Phi\le |X|^w|Y|$ now imply
$$
 \log|X|>H+L,\qquad
 (\log\Phi-\log|Y|)/w>H+L,\qquad
 L=(3\eta n/4+C_\eta-O(1))/w .
$$
For the first inequality the stronger denominator $\Delta$ works. For the second, subtract the previous pair bound and use $\log|X|>H$. Hence every atom and every absolute row sum is at most $e^{-H-L}$, which we may make smaller than $\tau^{-3}$.

If $q_*=0$ choose any row. Otherwise some row has blue neighborhood of $\alpha$-mass at least $q_*$. Indeed, if all rows fail, two independent draws have red edge probability at least $1-q_*-\max_i\alpha_i$. Choose $M\ge2$ just above $\exp(H+\eta n/(4w)+C')$, using the density plane with allowance $\eta/(4w)$ and $C'$ large enough to force a clique even at order $M/2$. In $M$ independent draws the expected fraction of repeated positions is at most $M\max_i\alpha_i/2$, arbitrarily small by increasing $C_\eta$. Count red pairs among distinct positions and subtract $2M$ times the number of repeated positions. The expectation exceeds $d\binom M2$ by a fixed fraction of $\binom M2$ since $1-q_*>d$. Choose an outcome above that threshold. The resulting positive count forces fewer than $M/2$ repeats. Deleting repeats loses at most $M$ pairs per deletion and leaves red density at least $d$. This contradicts the density plane on the remaining subset of $X$.

### Local choices

Write $q$ for the blue mass of that vertex $v$. If $q\ge\mu$ then restricting rows to its blue neighbors keeps at least $\mu^w$ of the score and reduces $j$ by one, contradicting minimality. The blue-only case uses the same argument at $q\ge q_*>e^{-(b+\eta/w)}$. Otherwise let $U,V$ be its red neighbors in $X,Y$, with masses $u=1-q-\alpha_v$ and $m\ge p_*$. We show that one can either retain a fraction $x=e^{-A-\eta}$ on $(U,V)$, reducing $k$ by one, or a fraction $\mu^w$ on the blue rows with $Y$ unchanged.

Here are details of the local inequality to make explicit that only the interval in (1) is needed. If both choices fail, fact 1 gives
$$
 W(U,V)<um\left(\frac{x}{u^w m^{1/\beta}}\right)^{1/\tau}.
$$
For blue rows $D$, the column identity gives
$$
 W(D,V)/m-q\ge u\left[1-\left(\frac{x}{u^w p_*^{1/\beta}}\right)^{1/\tau}\right]-\tau^{-3}/p_* .
$$
The right side is at least $c_1/\tau$ for a fixed $c_1>0$ by strict slack at $q=\mu$. This rules out $q=0$ and $m=1$. Let $1+Z_y=W(D,\{y\})/(q\nu_y)$. Then $\mathbb E_\nu Z=0$. Reoptimizing the column weights by Hölder after restricting the rows to $D$ gives
$$
 \mathbb E_\nu(1+Z)_+^{\beta\tau}<(\mu/q)^{w\beta}.
$$
Indeed the score ratio is at least $q^w$ times the left side to power $1/\beta$. Write $z=\mathbb E_\nu[Z\mid V]\ge c_1/(\tau q)$. Jensen on $V$ and its complement bounds the left side below by
$$
 p_*(1+z)^{\beta\tau}+(1-p_*)\left(1-p_*z/(1-p_*)\right)_+^{\beta\tau}.
$$
Replacing $m$ by $p_*$ decreases the expression by convexity (CFW Lemma 3).

If violations persist as $\tau\to\infty$, take a subsequence with $q\to q'\in[q_*,\mu]$. For $q'=0$ the first term alone is impossible. For any fixed $\tau_0>w$, $(1+c_1/(\tau q))^\tau\ge(1+c_1/(\tau_0q))^{\tau_0}$ once $\tau\ge\tau_0$. For $q'>0$ the lower bound on $\liminf\tau z$ is
$$
 z_0=\frac{1-q'}{q'}\log\frac{(1-q')^w p_*^{1/\beta}}{x}.
$$
The Jensen expression increases with $z$. Taking limits therefore gives $F_{p_*}(\beta z_0)\le w\beta\log(\mu/q')$, contradicting the strict form of (1). This proves the local step for sufficiently large fixed $\tau$. In either choice the reduced targets satisfy the required clique assumptions, which contradicts minimality. Finally uniform weights at cross density at least $(p+c)/2$ lose only a constant in $\log\Phi$, giving the required density margin.

## Checking the continuum with integers

For a fixed $0<\delta<1$ put $r=p+(1-p)\delta$ and let $D(r\Vert p)$ denote binary relative entropy. Jensen applied with probabilities $r,1-r$ gives $F_p(z)\ge\delta z-D(r\Vert p)$. Hence the right side of (1), as a function of $u=q/(1-q)$, is bounded above by
$$
 -\log p+w\log(1+u)+u(K-Lb-L\log q),
 \qquad K=D(r\Vert p)/\delta,\quad L=w/\delta .
$$
This function is concave, since its second derivative is $-w/(1+u)^2-L/[u(1+u)^2]$. At the point with $q=t$ the tangent has intercept and slope
$$
 -\log p-w\log(1-t)+(L-w)t,\qquad
 K-L(b+\log t)+(w-L)(1-t).
$$
Both coefficients are rounded **up**. For positive slope evaluate at $1/b\ge\mu/(1-\mu)$, otherwise at $q_0/(1-q_0)$. A single such tangent suffices for each local rule, including the endpoint $q_0=0$ by continuity. For this tangent calculation, floating point only proposes $t,\delta$. Neither needs to solve an optimization problem correctly.

The checker uses units $1/S=10^{-10}$. The following details describe its proof obligations.

* To bound a log, reduce its argument to $[1,2]$ by powers of two. With $z=(x-1)/(x+1)\le1/3$, sum $2\sum_{j=0}^{12}z^{2j+1}/(2j+1)$ downward. The error in the scaled base $z$ is below one unit, in $z^2$ below two, and in each successive odd power below three by induction ($3/9+2/3+1<3$). Division loses less than one additional unit, so the total error is below $2(3+2\sum_{j=1}^{12}3/(2j+1)+12)$ units, plus a tail of at most $2S/(27\cdot3^{27}(1-1/9))$. In particular 100 units suffice for the upper bound on $\log 2$ when the binary shift is negative.
* Initial global planes come from $x^k(1-x)^l\binom{k+l}k\le1$ for rational $x$. All weights and coefficients used after grid selection are integers in scaled units. In a rule at density $i/N$, entry zero uses only the blue choice and the density estimate at the largest grid index certified below $1-\mu$ (or zero). Subsequent entries $j$ use $q_0=1-j/N$ and the density estimate at $j/N$. If $q_0\ge\mu$, use the blue-only rule with the weaker density requirement $j/N\le1-\mu$. The last entry always bounds the full interval and needs no density estimate. Taking a running maximum of red costs is safe.
* For a fixed $p,b$ and initial plane $(Y,G)$, each weight increment uses the cheaper of two independently valid entries. The outputs $(A/(1+w),(G+wb)/(1+w))$ are rounded up. The search for those entries may miss better candidates. The arrays used as density inputs are frozen before the round, so there is no circular use of new bounds.
* A lower convex hull of valid coefficient pairs is valid pointwise by convex combination. The function `price` interpolates to the requested first coefficient and rounds the second up. A bound for red density at least $i/N$ remains valid at greater red density. For actual density in $[i/N,(i+1)/N]$ both the $i$ red bound and the color-reversed $N-i-1$ blue bound hold. Take their joint hull **within** this interval. Taking the maximum price over all intervals then gives a global plane for the next round. This covers every ratio without sampling it.
* The reported value at $(1,5)$ takes the best line separately on each interval, then the worst interval. For $N=180$ and grid sizes $(80,90,80)$ the last three numerators at rounds 20–22 were $24381863409,24378814381,24375972984$, each over $10^{10}$. The final worst interval was $[38/180,39/180]$. The same calculation with undefined-behavior sanitization reproduced these values.

## Variable blue costs and the diagonal

In the second phase we retain multiple bounds for $X$ with different costs of a blue choice. Keep $p$, initial red coefficient $Y$ and the coefficient $B$ on $l$ fixed. For each weight $w_0$ store the convex hull of pairs $(C_0,A_0)$ previously proved. At the next weight $w$ propose $b$ and round $C=wb$ upward. With a donor density plane $(U,V)$ at $1-q_0$ or lower, choose
$$
 C_0=C-\lceil\Delta V\rceil_S,\qquad
 A=\max\{A_{\rm local},\ \operatorname{price}_{w_0}(C_0)+\lceil\Delta U\rceil_S\}.
$$
Here $\lceil\cdot\rceil_S$ rounds up to a multiple of $1/S$. The price is the interpolated red coefficient $A_0$. Discard choices below the minimum available $C_0$. For the unrestricted local step set $U=V=0$. These are exactly the coefficientwise hypotheses of the weight increment. The helper `increment` selects a plane from the donor hull in reversed coordinates $(V,U)$. It returns a sentinel when no candidate was found. The caller discards any result as large as the sentinel. Optimality of the search is unnecessary.

The initial hull at weight zero has just $(0,Y)$. Interpolation preserves the pair bound because the weight, the coefficient $B$ and the density threshold agree. The density margin is the smaller of the two margins. At each new weight export $(A/(1+w),(B+C)/(1+w))$ as before.

The refined grid has 360 intervals, initialized at index $i$ from $\lfloor i/2\rfloor$ in the old grid. Three passes add bounds at selected densities only. Each application reads previously proved bounds and exports the new ones after all choices of weight at that density. Reusing a bound at a higher density is valid by inclusion. The global update again takes the maximum over **all** intervals, including unchanged ones. Finally take $p=1/2$, naming the more frequent color red. With equal targets it suffices to add the two coefficients of any one density plane. The final plane is
$$
 (0.7597125527,\ 0.4749287884).
$$
Thus the proposed diagonal result is
$$
 \limsup_{k\to\infty}\frac{\log R(k,k)}{k}
 \le 1.2346413411,\qquad R(k,k)\le 3.4372^k
 \quad\text{for sufficiently large }k.
$$
The latter comparison follows for instance by summing $2\sum_{j=0}^{10}z^{2j+1}/(2j+1)$ with $z=(34372-10000)/(34372+10000)$, a lower bound on $\log(3.4372)$. This improves on the exponent 1.236948 in the CFW preprint but leaves a gap to the 1.231710090315862 reported for Gu. The proof is not formalized. Replaying the arithmetic does not check the mathematical reduction.

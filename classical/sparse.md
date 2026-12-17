# 4. Sparse upper bounds

[Contents](README.md) · [Two-sided comparison](comparison.md) · [Dense continuation](diagonal.md)

Let $Q=\binom{t+k-2}{k-1}$, $B=1-1/e$ and $L=\log t$. Three different savings occur here. There is a fixed exponential gain over $Q$ whenever $t/k\to\infty$, a further discount that can be transferred down from larger $t$, and a divisor tending to infinity in each row above the three-halves transition.

## A fixed exponential saving for all growing ratios

The [powered excess estimate](notes/lemmas/powered-excess.md) is finite,
$$
 R(k,t)\le\left\lceil k^{10}\left((e-1)(t+20k)/k\right)^k\right\rceil .
$$
Together with the deletion product in [Chapter 3](deletion.md), this gives $R\le Q(B+o(1))^k$ for $k\to\infty$, $t/k\to\infty$. Indeed, for $t\le k^3$ Stirling's formula absorbs the polynomial factors, including the missing power of $t$ in $Q$. For $t>k^3$ the product applies with $m\le t^{1/3}$ and gives a diverging divisor.

Here is the recursion, following the two-set method of [Gupta, Ndiaye, Norin and Wei](https://arxiv.org/abs/2407.19026). Let red target $t$, blue target $k$. For two possibly overlapping sets $X,Y$, put $f=e_R(X,Y)-p|X||Y|$ using ordered red incidences, and score $F=|X|(f_+/|X|)^a$, $a\ge1$. Partitioning $X$ can only increase the sum of scores by convexity. The sum over $v\in X$ of $f(X,Y\cap N_R(v))-p f(X,Y)$ equals a sum of squared red-degree discrepancies on $Y$. Choose a nonnegative summand, restrict $Y$ to that red neighborhood and partition $X$ at the pivot. The red and blue children each reduce one target. The singleton costs at most $(1-p)^a|Y|^a$.

Split $p^a$ between the children and use the preceding order bound on $Y$ to sum these costs. If the initial sets have little red excess, a large blue neighborhood permits ordinary induction. Otherwise the score bounds their order. The [finite calculation](notes/lemmas/powered-excess.md) selects the power and split to make the two estimates meet. Linear dependence on the size of $X$ is what permits repeated splitting.

## The growing divisor

Let $Y_j=t/(j^{3/2}\sqrt L)$, $P_j=(\log Y_j-C_0)/2$ with a sufficiently large absolute $C_0$. The [cycle argument](notes/lemmas/cycle-drift.md) gives
$$
 k,Y_k\to\infty\quad\Longrightarrow\quad
 R(k,t)\le\lceil QP_k^{-(k-2)}\rceil .
$$
The exponent can be $k-1$ for $t\le k^3$, also for fixed higher polynomial powers with the starting comparison in the note. For any fixed $d>0$ there is $A_d$ such that
$$
 t\ge A_d k^{3/2}\sqrt{\log k}
 \quad\Longrightarrow\quad R(k,t)\le QB^k e^{-dk}
$$
eventually. This [constant-divisor argument](notes/lemmas/terminal-edge-ramsey.md) must also handle bounded $Y_k$.

**Why four-cycles enter.** At row $j$ a candidate divisor $jP$ gives a degree fraction about $q=jP/t$. Trim large weighted degrees and use the current vertex law $\mu$. For looped adjacency normalized by $q$, let $T$ be the integral operator on $L^2(\mu)$. Track
$$
 S=1+\operatorname{tr}(T^3)+\operatorname{tr}(T^4).
$$
Choosing a common neighbor first makes a pair of endpoints cheaper to describe. The normalization now counts four-cycles. The five-step walk in the next estimate has absolute trace at most $\|T\|\operatorname{tr}(T^4)$, and the degree cap controls $\|T\|$. One bound on $S$ therefore controls both reference measures. The [first-column estimate](notes/lemmas/first-common-column.md) supplies the conditional prediction bound.

**Why the process can finish.** Combine the centered edge potential with a moment of the surviving mass ratio $D$. The drift calculation gives
$$
 \mathbb E[D^4 S]\le O(P)\exp(O(Pe^{2P}/Y_j))\le e^{P/2}
$$
at the stop for $C_0$ sufficiently large. The charge from crossing the cycle cap with $D\ge P^{-2}$ is exponentially small. Smaller mass retains only $O(P^{-2})$ reward. The remaining expected reward is of order at least $1/P$, forcing a successful path. Use the [initial product and frozen induction](notes/lemmas/common-column-divisor.md#two-uses-of-deletion) to pass from local steps to all rows. This joint moment removes the earlier $\log\log Y_j$ loss inside the divisor.

| Scale | Final divisor $P_k$ up to $O(1)$ |
|---|---|
| $t\sim k^2$ | $.25\log k-.25\log\log k$ |
| $t\sim k^{1.88}$ | $.19\log k-.25\log\log k$ |
| $t\sim k^\beta$, fixed $\beta>1.5$ | $(\beta-1.5)\log k/2-.25\log\log k$ |
| $t\sim k^{3/2}(\log k)^\gamma$, fixed $\gamma>1/2$ | $(\gamma-.5)\log\log k/2$ |

## Carrying the product through the square

Start at $M=\lfloor a\sqrt{t/L^3}\rfloor$ for a small fixed $a$. Write $H_M$ for the [fourth-moment row height](notes/lemmas/fourth-power-transfer.md) and $D^\#=b_{M-1}-C\sqrt M/L^{3/2}$, using the ideal recurrence of Chapter 3. The [frozen continuation](notes/lemmas/continued-fourth-power.md) samples a smaller induced graph preserving the needed common-neighbor bounds at earlier ranks. It gives $e^{H_M}(t/D^\#)^{m-M}$ up to rounding for every $m=k-2\ge M$. For $t=k^{\beta+o(1)}$, fixed $1.5<\beta\le2$, take the larger of the frozen and admissible cycle divisors in each successive step as specified there.

At $t\sim k^2$ the [higher mass moments](notes/lemmas/round-square.md) give the more precise product, with $j_0=\lceil ML^{1/4}\rceil$,
$$
 \left\lceil e^{H_M}(t/D^\#)^{j_0-M-3}
       \prod_{j=j_0}^k\frac{t}{jP'_j}\right\rceil,\qquad
 P'_j=\tfrac12\log\frac{t}{j^{3/2}\sqrt{\log j}}
 +\tfrac12\log\frac{8}{K_gK_d\sqrt{22e}}-(\log j)^{-1/8}.
$$
Here $K_g,K_d$ are the growth and short-clique constants in that note. Tilt the proposed law and the exceptional set separately and choose the information dimension independently of clique size. Integrating the remaining-target cost changes $44$ in the squared-mass estimate to $22$ at identical local constants. This adds $(\log 2)/4$ per divisor and saves a factor $\exp((\log 2+o(1))k/\log k)$ between the two unrounded products.

## Transferring the extra saving below three halves

Let $a>1$ solve $3a/2+e^{-a}=e$ and $\theta=a/(2(a+1))=.314061354\ldots$. The [transfer estimate](notes/lemmas/terminal-edge-ramsey.md) gives absolute $K,c>0$ such that for $t\ge K k(k\log k)^\theta$,
$$
 R\le QB^k\exp\left[-c\min\left(k,
 \frac{t^a}{k^{3a/2-1}(\log k)^{a/2}}\right)\right].
$$
For instance $t\sim k^{1.4}$ gives a diverging extra log saving of order at least $k^{1-a/10}/(\log k)^{a/2}$. The growing divisor above is unavailable there.

The [stopped Poisson refinement](notes/lemmas/cross-sparse.md) locates a sufficient crossing much more precisely. Fix $A_0$ giving discount $.003k$ at and above $S(k)=A_0 k^{3/2}\sqrt{\log k}$. Use $l=\log k$, $x=\log t$, $w=k/t$, $C=e/2+1/B$, $c_0=C-1/2$, $h=k/(t+Ck)$ and $e^\rho=e+\rho$, $1.4<\rho<1.5$. Run a Poisson process $N_z$ of rate $e^{-a}$. Stop when $x-N_z\ge\log S(e^{l-z})$ or $z=l-1$, whichever comes first. Put
$$
 V=l-z,\qquad u=.0029886(t/(A_0 k^{3/2}))^a\mathbb E[V^{-a/2}],
 \qquad F(u)=u+1.275u^2 .
$$
For $100k<t<S(k)$ the draft gives
$$
 \log(R/Q)\le k\log B+c_0kw-kF(u)-kh^\rho-7kw^2
 +O(kwu)+(1/(e-2)+1/2)\log k+O(1).
$$
The degree step differentiates in $l$ while the smaller red target translates $x$ by $-1$. The stopped process integrates both operations. Replacing $u$ by $u(1-10w/(1+10^5w))$ pays the finite shift and removes the mixed error. If $T$ solves $F(u(k,T))+(k/(T+Ck))^\rho=c_0 k/T$ in the interval, the derivative estimate at the crossing gives $R\le QB^k$ for $t\ge T+2.7k$. This locates a threshold for the proof. It says nothing about necessity for the Ramsey number.

# A fixed hierarchy of clique counts

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026. Proof flow · [Finite Lean results](../../../off-diagonal/Discard/CliqueHierarchy.lean) · Checks

**Status.** Mathematical draft, using the simultaneous-deletion crossing and two-hit finish from [one selection per round](single-round.md). The finite counting identities, an interpolation inequality and the scalar exponent calculation are checked in Lean. The hierarchy of restarted graph processes and the resulting Ramsey claim still need verification.

## Proposed comparison

Fix a largest tracked rank $d\ge2$. Put $L=\log t$, $m=\lfloor t^\beta\rfloor$ for fixed $0<\beta<1/2$, $b_0=L$ and $b_{i+1}=b_i+L-\log b_i$. Define
$$
 B_2=3,\qquad B_{j+1}=(7+2B_j)/3,\qquad
 B_d=7-4(2/3)^{d-2}.
$$
The draft gives an unrounded order bound $W_m$ with
$$
 R(m+2,t)\le\lceil W_m\rceil,\qquad
 0\le\log W_m-b_m
 \le O_{d,\beta}(L)+L^{O_d(1)}m(m^2L^2/t)^{B_d/2}.
 \tag{1}
$$
The powers of $L$ may depend on the fixed rank. The polynomial-factor condition is $\beta<B_d/(2+2B_d)$.

| Largest rank | $B_d$ | Strict cutoff |
|---|---|---|
| 2 | $3$ | $3/8$ |
| 3 | $13/3$ | $13/32$ |
| 4 | $47/9$ | $47/112$ |
| 5 | $157/27$ | $157/368$ |
| 6 | $503/81$ | $503/1168$ |
| Fixed ranks in the limit | $7$ | $7/16$ |

The rank-four comparison improves the previous [four-clique draft](four-excess.md) through two changes. Throughout the argument use the exponent $2/3$ instead of the square root in the restart. Also use the four-clique count a second time to control codegree variance. This avoids estimating the variance from a pointwise error squared. For each $\beta<7/16$ one chooses a sufficiently large **fixed** rank before taking $t$ large. Neither the endpoint nor a rank growing with $t$ follows.

## Scales and deletion process

Use the [outer induction and deletion process](four-excess.md#outer-process-and-allowances). Here $H$ is the log of the preceding order bound, $p_0=H/t$, $p=(H-\log H-C_0\log L)/t$, $A=Hp$ and
$$
 a(u)=(A^{B_d/2}+1/u)^{1/B_d}.
$$
Thus $A\le a^2$, $1/u\le a^{B_d}$, and $a(u)\le(h/u)^{1/B_d}a(h)$ when $u\le h$. We use $\lesssim$ to allow a constant and a fixed power of $L$ depending on $d$. In particular a factor $\lesssim A$ tends to zero, since $H\le mL$. No inverse power of $A$ is hidden by this convention.

A run starts at clock $h\le H$ and order $w$ with $\log w=h+O_d(L)$. With parameter $q$ the reference order is $n_j=w(1-q)^j$ and the clock is $u=h+j\log(1-q)$. Write $N$ for current order and $y=N/n_j$. Use the following rules.

- Trim vertices of degree at least $qN-1$, checking for small order throughout. Select one uniform center, remove its closed neighborhood, then independently keep each remaining vertex with probability $(1-q)/(1-x_v)$, $x_v=(1+d_v)/N$. Check upper crossings before trimming, and drop paths at $y<1/\sqrt H$. Thus $y\le7$ before cleanup and $y$ has unchanged conditional mean before cleanup. In particular the expected sum of $1/n_j$ over individual trims is at most one.
- Use the [crossing proof with enlarged starting allowances](four-excess.md#checking-the-restart-hypotheses). Keep dyadic multiples of $\lceil L\rceil$ up to $\min(\sqrt{u/(1000L)},\sqrt t/(HL^2))$, also rank 2 in the outer run. The dyadic ranks control diffuse hit probabilities. They are separate from the fixed ranks in (1).
- For clarity about uniformity, at fixed $d$ one can take a link-size threshold $Nt^{-M}$ with $M=100(d+2)^3$. In the weighted argument follow vertex links of relative size between $t^{-3(d+2)}$ and $2q$. After at most $d+2$ such restrictions the subset is still larger than the threshold. Each restart increases the exponent of $t$ in the initial dyadic mark allowance by at most $M+3$, since $2n_j/N\le2\sqrt H$. With at most $d+1$ such restarts use the heavy-center threshold $p_0\exp(C_dL/r)$ at dyadic rank $r$, taking $C_d=100(d+2)(M+3)$. In the weighted clique test the ratio of the mark cap to $Nt^{-4M}$ times the threshold to power $r$ is at most $2\sqrt H\,t^{(d+1)(M+3)+4M-C_d}$. This permits at most $Nt^{-4M}$ exceptional centers. The atom condition, entropy truncation and sample count in the cited proof are unchanged. In particular $qH r^2L^2\le L^{-2}$ and the sum of crossing probabilities remains $O_d(Lt^{-2})$. Only the current history enters this test. Restarts establish deterministic inequalities on individual subsets.
- The remaining budget $T_0$ satisfies $\alpha<T_0$ and $qT_0\le h+O_d(L)$ at the start. After $j$ further selections replace it by $T_0-j$. The same inequality at clock $u$ holds since $j q^2=O(A)$. A restart keeps the current clock, even if the logarithm of its order differs by $O_d(L)$.

We take all lower clock cutoffs to be sufficiently large fixed powers of $L$. Choose them successively from the innermost run outwards, as specified below. The basic crossing estimate runs to $L^8$. Use $q\sim p_0$ throughout. At the stages with sharper estimates the incoming rate also satisfies $|q/p_0-1|\lesssim a(u)^3$. This holds initially since $L/H\lesssim a(u)^3$, and is preserved by the coarse test below whenever we change the rate.

## Clique statistics and the basic density test

For a nonempty set $W$ write $X_j(W)$ for its ordered $j$-clique count divided by $q^{\binom j2}|W|^j$. Use $X_0=X_1=1$, and on empty sets set all $X_j=1$ when multiplied by a vanishing weight. Write $P_j=(X_j-1)_+$, $F_j=(1-X_j)_+$. These are relative errors, evaluated with the current rate. We will use
$$
 X_{j+1}(W)=\mathop{\rm avg}_{v\in W} x^j X_j(W_v),
 \qquad W_v=N_W(v),\qquad x=|W_v|/(q|W|).
 \tag{2}
$$
In particular $X_2=\operatorname{avg} x$. Throughout, expressions for dropped paths are assigned zero.

The heavy-center estimate gives $X_j(W)\le1+O_d(\epsilon+|p_0/q-1|)$ with $\epsilon=L^3(\sqrt A+u^{-1/2})$, at all fixed ranks used here, on subsets large enough for the indicated links. To see this, apply the test to the uniform law on $W$ and use (2). Apart from at most $Nt^{-4M}$ centers, $x\le1+O_d(\epsilon+|p_0/q-1|)$. Terms with $x<1/2$ can also be bounded by recursion while the link size is at least $Nt^{-M}$. More formally start at rank $j$ with $|W|\ge Nt^{-M+3j(d+2)}$, and allow an additional size loss $t^{-3(d+2)}$ on each recursion. Below this threshold use the trivial bound $X_{j-1}\le q^{-\binom{j-1}2}$ and the factor $x^{j-1}$. Together with exceptional centers this costs $O_d(t^{-3})$. This justifies the estimate even before trimming. Thus $P_j\lesssim a$ in the sharper runs.

We recall the basic density test, also the base rank $2$ of the induction. For an input with the above caps, clock $h$ and incoming rate $q$,
$$
 F_2(W)\lesssim a(h)^3 . \tag{3}
$$
Use [the coarse restart proof](four-excess.md#coarse-test-with-no-triangle-input) with rate $q'=q(1-\eta)$ and $\eta$ a sufficiently large power of $L$ times $a(h)^3$. If $F_2>2\eta$, the starting edge potential $1-X_2$ evaluated at $q'$ exceeds $\eta$. The clock after all remaining selections is at least $\eta h-O_d(L)-O(A)$, which can be made at least $L^8$. The cumulative pair error is bounded by a constant times
$$
 A(\eta+|p_0/q-1|)+L^3(A^{3/2}+p\sqrt h)+Ap.
$$
Here $p\sqrt h\le A/\sqrt h\le(A^2+1/h)/2$. Drops and cleanup cost $O(1/H+Lt^{-2}+t^{O(1)}e^{-L^8})$. The multiplicative edge loss is $1-O(A)$. These bounds force a completed path, a contradiction. A fixed prefactor in the clock power suffices to cover the $O_d(L)$ overhead. This proof works also if the incoming rate was already decreased by polynomial-in-$L$ multiples of $a(h)^3$, since its discrepancy costs an additional factor $A$.

## A density assertion that can be iterated

At clock $h$ abbreviate $a=a(h)$, $\theta=2/3$ and
$$
 G_a(x)=a^{7/3}x^\theta .
$$
For each $2\le k\le d$ we prove a local estimate using the initial moments through rank $k$,
$$
 \boxed{\quad F_2(W)\lesssim a^{B_k}+
       \sum_{j=3}^k G_a^{\,j-2}(P_j(W)).\quad} \tag{4}
$$
The superscript denotes composition. Estimate (3) starts the induction. The shape of (4) matters for small surviving orders.

Call a sequence of allowances $U_2,\ldots,U_k$ admissible if it is nondecreasing, $U_k\ge a^3$ and $U_{j-1}\ge G_a(U_j)$ for $3\le j\le k$. In particular $U_j\ge a^{B_{k-j+2}}\ge1/h$. To recover (4) it suffices to prove $F_2\lesssim U_2$ for every such sequence with $P_j\le U_j$ for $j\ge3$. Use
$$
 U_i=\max\left(a^{B_{k-i+2}},
   \max_{3\le j\le k} G_a^{\max(j-i,0)}(P_j)\right).
 \tag{5}
$$
Monotonicity follows since $G_a(x)\le x$ above $a^7$, and $G_a$ maps $[0,a^7]$ into itself. The other conditions follow from the definition. When processing a prefix ending at clock $u\le h$, recompute (5) with $a(u)$ and the **same** initial errors. Every allowance increases by at most $h/u$ because $G_a^s(x)=a^{7(1-\theta^s)}x^{\theta^s}$ and $7(1-\theta^{k-2})\le B_d$. In particular
$$
 U_2(u)\le(h/u)^{B_k/B_d} U_2(h).
$$
Below we use the sharper fact that $a(u)^{1/3}U_3(u)^{2/3}$ grows by at most $(h/u)^{1/(3B_d)+2/3}$. This exponent is strictly less than one.

### Weighted families and transfer to links

Suppose (4) is available through rank $k-1$. Take an arbitrary finite measure of bounded total mass on sets $W$ satisfying the local hypotheses, each equipped with a weight $0\le y\le C_d$ for surviving order. Use $\int$ for summation under this measure. Use a common $a$ at least as large as each set's own scale. For an admissible list of length indexed by $2,\ldots,l$ with $l\le k-1$, suppose
$$
 \int y^j P_j\le S U_j\quad(2\le j\le l),\qquad S\ge1.
$$
Then
$$
 \int y^j F_j\lesssim S^\theta U_j\quad(2\le j\le l).
 \tag{6}
$$
For $j=2$ apply (4) at rank $l$ pointwise. Since $j\theta^{j-2}\le2$ for $j\ge3$, concavity gives
$$
 \int y^2 G_a^{j-2}(P_j)\lesssim G_a^{j-2}(S U_j)
 \le S^\theta U_2 .
$$
This also works without a hypothesis on $P_2$.

To prove the remaining ranks induct on $l$. Pass to vertex links with measure multiplied by $y$ times uniform vertex probability and order factor $yx$, using $x$ from (2). Retain $|W_v|/|W|\ge t^{-3(d+2)}$ and $x\le2$. The new measure has bounded mass and the factors are bounded by a fixed constant. In the negative error the discarded low-degree links cost at most $x^j$ each, and in the positive error use the same size loss as after (2). Exceptional $x>2$ costs $O(t^{-3})$ by the heavy-center bound. On all links the identity
$$
 \operatorname{avg} x^j P_j(W_v)
 = X_{j+1}(W)-\operatorname{avg}x^j+
       \operatorname{avg} x^j F_j(W_v)
 \tag{7}
$$
holds, and $\operatorname{avg}x^j\ge 1-j F_2(W)$.

At most $d+2$ successive link restrictions per restart are used. Their combined size ratio is at least $t^{-3(d+2)^2}$, covered by the margin in $M$. This convention applies to every link passage below.

Let $S'$ be the maximum of 1 and the new positive moment ratios relative to $U_{j+1}$, $2\le j\le l-1$. The shifted list is admissible. The induction on $l$ bounds its negative moments by $\lesssim (S')^\theta U_{j+1}$. Integrate (7) with weight $y^{j+1}$ and use the rank-two bound just proved. This gives $S'\lesssim S+(S')^\theta$, hence $S'\lesssim S$. Finally
$$
 F_{j+1}(W)\le jF_2(W)+\operatorname{avg} x^j F_j(W_v).
$$
This proves (6). It also proves the positive moment bound for the retained links. All negligible tails are absorbed by $1/h$.

We need one more use of this argument. If the original list runs through **rank $k$**, we have (4) only through $k-1$. Assume $\int y^jP_j\le S U_j$ for $3\le j\le k$. Apply the rank-two argument with allowances $U_{j+1}$ through $k-1$, obtaining $\int y^2 F_2\lesssim S^\theta U_3$. Applying (7) exactly as above gives
$$
 \int y^j F_j\lesssim S^\theta U_j \quad(3\le j\le k).
 \tag{8}
$$
For vertex links the full list $U_3,\ldots,U_k$ now applies, and for links of oriented edges the list is $U_4,\ldots,U_k$. In particular, after two passages, using $w_e=c_e/(q^2 N)$ and oriented edge measure $\mu(e)=1/(qN^2)$, we have for $4\le r\le k$
$$
 \int y^r\sum_e\mu(e)w_e^{r-2}
       |X_{r-2}(W_e)-1|\lesssim S U_r . \tag{9}
$$
Indeed the second measure multiplies the first by $yx$ times uniform probability in $W_v$, yielding $y^2/(qN^2)$ per edge. The product of the two degree factors is $w_e$. For omitted low links, the associated factor $x^j$ with $j\ge2$ absorbs even the trivial clique bound. Equivalently at a small first link one bounds the entire inner positive sum by its ordered clique count and the inner negative sum by the trivial power bound. For instance if the first degree fraction is $f<t^{-3(d+2)}$, the second factor is at most $1/q$. The powers of $f/q$ in $x^{r-1}$ and the trivial $q^{-\binom{r-2}2}$ bound on the residual count make this contribution $O_d(t^{-3})$. The same holds for the comparison term with $X_{r-2}$ replaced by one. For high links use the $t^{-4M}$ exceptional fraction and the trivial bounds. These observations allow the full edge sum in (9).

## The rank-$k$ process estimate

Assume (4) through $k-1$, $k\ge3$. Use the levels of the hierarchy only at clocks where those earlier estimates apply. Run the selection process at rate $q$ with starting positive moments $P_j\le U_j$ for $3\le j\le k$ and admissible allowances. For this section choose any prefix and freeze the allowances and $a$ at its final clock. The same proof applies to every shorter prefix.

On live states set $D_j=y^j(X_j-1)$ for $j\ge3$. Let $S$ be the maximum of one and the following ratios over all checkpoints and $3\le j\le k$,
$$
 \frac{1}{U_j}\left(\mathbb E D_j^+
  +\mathbb E\sum_{\ell\ {\rm trimmed\ so\ far}}
       \frac{y_\ell^{j-1}}{n_\ell} P_{j-1}(W_\ell)\right).
 \tag{10}
$$
Here $n_\ell$ is reference order at the trim and $W_\ell$ the removed vertex's neighborhood. This maximum is finite for fixed inputs. We show $S\lesssim1$.

### Negative moments, trimming and resets

At a checkpoint use (8) and (9) on its law. Thus $\mathbb E D_j^-\lesssim S^\theta U_j$, and $\mathbb E y^2F_2\lesssim S^\theta U_3$. For the family of all trimmed neighborhoods in (10), use probability times $1/n_\ell$ as measure, $y_\ell$ as factor and $U_3,\ldots,U_k$ as allowances. The measure has mass at most one. By (6) the sum in (10) with $F$ in place of $P$ is $\lesssim S^\theta U_j$.

Removing a vertex of degree $d_v$ destroys exactly $j$ times the ordered $(j-1)$-clique count in its neighborhood. Since $d_v\ge qN-1$ and $N^j-(N-1)^j\le jN^{j-1}$, the change in $D_j$ is bounded above by
$$
 \frac{j y_\ell^{j-1}}{n_\ell}
 \left(F_{j-1}(W_\ell)-P_{j-1}(W_\ell)+O_d(1/(qN))\right).
$$
This uses the uniform boundedness of $X_{j-1}$ in that neighborhood and works even for $d_v>qN$. The endpoint errors are exponentially small in the last clock. Resets at small order and at crossings cost $O_d(H^{-j/2}+Lt^{-2})$ in total. Thus the trim terms in (10) are paid for with a positive coefficient.

### Random step and the role of four-cliques

For a live graph let $\langle f\rangle=\sum_e\mu(e)f(e)$ on oriented edges. Its mass is $X_2\le1$. Write $w=w_e$ and $Z_r=w^{r-2}X_{r-2}(W_e)$ for $r\ge3$, so $\langle Z_r\rangle=X_r$ by exposing an edge. Let $V=\langle(w-1)^2\rangle$. Two identities are
$$
 V=X_4-2X_3+X_2+\langle w^2(1-X_2(W_e))\rangle ,
 \tag{11}
$$
$$
 Z_r(w-1)=(w-1)+(w-1)^2\sum_{i=0}^{r-3} w^i
                    +(w-1)(Z_r-w^{r-2}). \tag{12}
$$
Equation (11) controls variance from the four-clique count and the density of the links of edges. It follows immediately from $\langle w\rangle=X_3$. On all but $N^2t^{-4M}$ pairs, $w\le 1+O_d(\epsilon+|p_0/q-1|)\le1+O_d(1)$, by applying the heavy-center test at one neighborhood and using the degree cutoff. Tiny neighborhoods give the same upper bound trivially. Exceptional pairs contribute $O_d(t^{-3})$ even after trivial bounds on every displayed fixed-rank quantity. In particular,
$$
 V\lesssim a,
$$
since $\langle w^2\rangle\le(1+O_d(\epsilon+|p_0/q-1|))X_3+O_d(t^{-3})$, $X_2\le1$ and $X_3\ge1-O_d(L^{O_d(1)}a^3)$ by (3) on the graph and each neighborhood, followed by Jensen in (2).

For $k\ge4$, (8), (9), (10) and (11) give $\mathbb E[y^4 V]\lesssim S U_4$. Hence
$$
 \mathbb E[y^3V]\lesssim a^{1/3}(S U_4)^{2/3}.
 \tag{13}
$$
Indeed $y^3V=(y^4 V)^{2/3}y^{1/3}V^{1/3}$. For $r\ge4$ use $y\le7$ to get $\mathbb E[y^r V]\lesssim S U_r$. For $k=3$ use $V\lesssim a$ throughout and $U_3\ge a^3$.

For completeness, the random-step bound resulting from these identities is
$$
 \mathbb E[D_r'\mid G]-D_r
 \le O_d(q^2)y^r
 \left(P_3+F_2+V+
       \langle w^{r-2}|X_{r-2}(W_e)-1|\rangle+q+t^{-2}\right).
 \tag{14}
$$
Here $D_r'$ is evaluated before cleanup. To verify it, bound survival of an ordered clique by $(1-q)^r+\binom r3 q^3$ plus the sum of its pair covariances. This follows by second-order Bonferroni for the actual deletion events and third-order Bonferroni for independent events. An adjacent pair $v,v'$ has covariance
$$
 \frac{(1-q)^2}{(1-x_v)(1-x_{v'})}
 \left(q^2 w+2/N-x_v x_{v'}\right),
 \qquad x_v=(d_v+1)/N.
$$
Bound the positive term using prefactor at most one, and the negative term using prefactor at least $(1-q)^2$. After extracting $q^2(w-1)$ this leaves at most $O(q^3+1/N)+q(2q-x_v-x_{v'})$. Summed over cliques and normalized, the two endpoint deficits cost $O_d(q^2 F_2)$ because each vertex roots at most $O_d(q^{\binom r2}N^{r-1})$ cliques by the link upper bounds. For a tiny neighborhood use its trivial $(r-1)$st power. The pair term is exactly $\binom r2 q^2\langle Z_r(w-1)\rangle$. Apply (12) and $\langle w-1\rangle=X_3-X_2\le P_3+F_2$. Finally use Jensen on the order power and divide by the new reference order power. This proves (14).

Across a run the sum of $q^2$ is $O(A)$. For $r\ge4$ the cumulative increase from (14) is $\lesssim A S U_r$ by (8)–(11). For $r=3$ the last link error vanishes. The variance term costs $\lesssim S^\theta U_3$, by (13) and $A a^{1/3}U_4^{2/3}\le G_a(U_4)\le U_3$, or by $Aa\le a^3$ in the base case. The other terms cost $\lesssim A S U_3$. In these inequalities $q\le O(1/H)$ and $U_j\ge1/h$.

Summing, including the initial value, the trim inequalities, the negative part at the checkpoint and the resets, gives
$$
 S\lesssim 1+S^{2/3}+A S .
$$
The last coefficient, including its log powers, tends to zero. The remaining scalar inequality gives $S\lesssim1$. In particular every checkpoint has
$$
 \mathbb E D_3^+\lesssim U_3(u).
 \tag{15}
$$
This proof for a frozen prefix uses (4) only for lower ranks. The positive moments in (10) need no assumed estimate on subsequent histories.

## Closing the density induction

Put $J=y^2(1-X_2)$. The [pair calculation](triangle-excess.md#returning-to-the-edge-drift) gives expected next $J$ before cleanup at least
$$
 (1-O(q^2))J-O(q^2 D_3^+/y+q^3+1/n_j).
$$
Take the quotient as zero on dropped paths. By the pointwise bound $D_3^+\lesssim a(u)y^3$ and (15),
$$
 \mathbb E[D_3^+/y]\lesssim a(u)^{1/3}U_3(u)^{2/3}.
$$
This is where the power $2/3$ enters every rank. The clock spacing is at least $q$ and the exponent $1/(3B_d)+2/3$ from (5) is strictly below one. Thus throughout the run the total cost of this term is at most
$$
 \lesssim qh\,a(h)^{1/3}U_3(h)^{2/3}
 \lesssim G_{a(h)}(U_3(h))\le U_2(h).
 \tag{16}
$$
The first bound follows by integrating the increasing envelope as time advances. We keep it for the outer induction.

To prove (4) at rank $k$, take the input with rate $q_0$ and edge deficit $F=F_2(W)>0$. By (3), $F\lesssim a(h)^3$. Run with $q=q_0(1-F/2)$. Its discrepancy from $p_0$ is still $\lesssim a(u)^3$ at every later clock. If $Fh$ is bounded by a sufficiently large fixed power of $L$, the conclusion follows already from $1/h\le a(h)^{B_k}$. Otherwise the entire remaining budget can be tested while the clock is still at least the cutoff for all lower ranks, since the final clock is at least $Fh/2-O_d(L)-O(A)$.

At the new rate, the initial positive moments are at most $O_d(P_j(W)+F)$ using the initial uniform upper bounds. In (5) one can use $O_d(P_j(W)+F)$ in place of $P_j$. Each iterated contribution from $F$ to $U_2$ is $O_d(G_a(F)+a^7)$, by subadditivity and the fixed point $a^7$. Initial $J$ is at least $F/2$. The small-order, crossing and endpoint costs are $O_d(1/H+Lt^{-2}+t^{O(1)}e^{-u_{\min}})$, the $q^3$ cost is $O(Aq)$, and the multiplicative factor is $1-O(A)$. A completed path contradicts the budget. Hence by (16)
$$
 F\lesssim a^{B_k}+\sum_{j=3}^k G_a^{j-2}(P_j(W))+a^{7/3} F^{2/3}.
$$
If the last term with its log factor pays at least half the left side, then $F\lesssim a^7\le a^{B_k}$. This proves (4).

For the clock cutoffs, begin with the $L^8$ endpoint of the basic crossing proof. Require the input clock at rank two to be sufficiently large that the basic test has $\eta=o(1)$. At each later rank choose the small-$Fh$ threshold to dominate the preceding input cutoff and the clock overhead. Then choose its input cutoff larger still so that all required polylogarithmic multiples of $a(h)^3$ tend to zero. These choices are finite for fixed $d$. Equivalently one may allow one more fixed power of $L$ in the rate discrepancy at each descent and choose all the clock powers after bounding the finitely many log losses. The basic estimate (3) can use a fixed multiplier $L^{10}$ regardless of an inherited polylogarithmic discrepancy, since that discrepancy enters multiplied by $A$. Thus the cutoff choices create no implicit dependence on the input graph.

## The outer row and the second error term

Fix $d\ge3$ and take the last clock $Z=L^J$ above the cutoffs just obtained. Set $C_0>7J+10$. Initialize the Ramsey rows by $W_0=t$, $W_i=tW_{i-1}/D_i$, using $D_1=L-4$ and the two-hit divisor $H-5\log H-1010$ until a sufficiently large fixed power of $L$. Later set
$$
 D_i=pt-100\log L-C H L^P\left(A^{B_d/2}+A H^{-1+2/B_d}\right)
 \tag{17}
$$
for fixed $P,C$ covering the constants and log powers of the run. As in [the earlier proof](four-excess.md#outer-process-and-allowances), $iL/3\le H\le iL$, $D_i\sim H$, and a counterexample can be restricted to $n=\lceil t e^H/D_i\rceil$. The previous rows give maximum degree at most $e^H$, and all necessary common-neighborhood caps $np_0^r$ by multiplying backward ratios. Only earlier ranks are required since $\sqrt{H/(1000L)}<i$ for the large rows.

Exposing successive vertices gives $X_j\le(p_0/p)^{\binom j2}$ initially, for $j\le d$. Take (5) with $P_j\le O_d(\log H/H)$, so $U_3(H)\lesssim a(H)^{B_{d-1}}$. Use the rank-$d$ process estimate at rate $p$. The **first** bound in (16) gives a cumulative excess cost
$$
 \lesssim A a(H)^{(1+2 B_{d-1})/3}
 = A a(H)^{B_d-2}
 \lesssim A^{B_d/2}+A H^{-1+2/B_d}.
$$
Replacing $A$ by $a(H)^2$ at this stage would multiply $1/H$ by unspecified powers of $L$ and spoil the intended logarithmic precision. The actual small-order cost remains $1/H$ with an absolute constant. It is covered separately by the $100\log L$ reserve in (17). All other cleanup and pure $p^3$ costs fit in the same allowances. Thus initial $J\ge1-D_i/(pt)$ ensures a completed path to $Z$.

The rank-two monitor gives the [two-hit finish](single-round.md#recovering-the-end-of-the-clock) with $T_0=2Z/p$, $\rho=4p\sqrt H$, $T_0\rho^2=32ZA$ polynomially small, and $Y=\log(pN)=Z+\log y+O(1)$. The total loss in replacing the last $Z$ by further selections is at most $\log H+7J\log L+O(1)$ in units of $p$. Thus there are more than $t$ selections, a contradiction. The rank-two case of (1) uses the direct first-line estimate with $P_3\lesssim\epsilon$ as in the single-selection proof.

The map $v\mapsto v+L-\log v$ is increasing and 1-Lipschitz on $[1,\infty)$. Summing $\log(H/D_i)$ bounds the excess over the ideal log order. Early polylogarithmic rows cost $O_d((\log L)^2/L)$, and the $\log H/H$ terms sum to $O(L)$. The remaining cost is at most
$$
 L^{O_d(1)}
 \left[m(m^2L^2/t)^{B_d/2}+m(mL)^{1+2/B_d}/t\right].
$$
The powers of $t$ are $(1+B_d)\beta-B_d/2$ and $(2+2/B_d)\beta-1$. The first is $B_d/2$ times the second. Both are negative below the stated cutoff. At and above it, the first dominates up to log powers, giving (1).

## What limits the gain

Keeping the same interpolation, the strongest exponent this recurrence approaches is seven. The loss comes from dividing a third-order statistic by the surviving order in the edge drift. In the scalar estimate alone, $P_3$ of size $a$ and $y=(U_3/a)^{1/3}$ saturate the bound when $U_3\le a$. The two numerical bounds allow that loss. Whether an avoiding graph can realize it is open. A natural stronger target would bound the triangle excess after weighting by $y^2$ directly, using restrictions on when trimming and high triangle excess occur together.

## Checks and review priorities

The [Lean file](../../../off-diagonal/Discard/CliqueHierarchy.lean) verifies the oriented-edge count at every rank, the variance identity before normalization, the algebra of (12), weighted two-thirds interpolation, and the formula and limit for the proposed cutoffs. The earlier [ordered-clique deletion lemma](../../../off-diagonal/Discard/FourExcess.lean) handles all ranks. The exact diagnostic checked 96 graph and rate pairs, with 6,268 triangles, 7,838 four-cliques, 6,698 five-cliques, 3,452 six-cliques and 804 seven-cliques. These tests cover the finite count, survival and covariance identities.

The main remaining mathematical review points are the transfer of the weighted bounds through nested links in (6)–(9), uniformity of the earlier crossing estimate under all restarts, and the use of the terminal estimate. The kernel checks do not cover those steps. The [end-to-end Lean bound](adaptive-recurrence.md) still gives polynomial-factor accuracy through every fixed exponent below $1/3$.

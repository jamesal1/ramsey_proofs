# A pointwise proof for the higher ranks

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026 · Problem · [Rank two](centered-closure.md) · [Earlier draft](centered-hits.md)

CenteredHierarchy proves the local implication in [CenteredRows](../../../off-diagonal/Discard/CenteredRows.lean) and the Ramsey bound for every fixed $\beta<4/9$. The [Lean proof](#lean-proof) below uses different slack parameters from the mathematical argument. The argument uses one signed sum evaluated on the current graph. Its clock decrease pays for the expected increase under one selection. There is no supremum over histories or need to interchange expectations at different stopping times.

## Statement and parameters

Fix $d\ge3$, put $B_j=4-2(2/3)^{j-2}$, $b=1/B_d$, and write $L=\log t$. Suppose
$$
 t^{1/5}\le H,\qquad H^{1+2B_d} L^{400}\le t^{B_d},\qquad p=H/t .
$$
Then $pH^{1+b}\le L^{-100}$, $H\le t^{4/9}$ and $1/4<b\le3/8$. For all sufficiently large $t$ depending only on $d$, we claim that a set of $\lceil e^Ht/(H-102401L)\rceil$ vertices with all $(r+1)$-clique links at most $e^Hp^r$ whenever $2(r+1)L\le H$ contains an independent $t$-set.

Index the levels by $i=0,\ldots,d-2$. At level $i$ use $k=d-i$ ranks, with exponents
$$
 a_i=bB_{d-i},\quad a_0=1,\quad a_{d-2}=2b,\qquad
 a_i=b+(b+2a_{i+1})/3 .
$$
All later levels have $a_i<1$. All implicit constants can depend on $d$. The notation $o(1)$ below is uniform in the graph, the remaining clock and the factors multiplying the order.

Choose $M=100(d+2)^3$, $C_i=10+(M+20)i$, $R_i=100^i$. Choose fixed integers $J_{d-1}=100$ and then, for $i=d-2,\ldots,1$, take $J_i$ so large that $J_i(1-a_i)>J_{i+1}+30$. All estimates below hold for large enough $L$. A level $i>0$ input consists of

* a graph on a set $S$ of order $e^h$, $L^{J_i}\le h\le H+C_iL$, with independence number $\alpha\le t$,
* an incoming rate $v\le p$ with $0\le p/v-1\le R_i h^{-2b}$ and $v\alpha\le h+C_iL$,
* all clique link bounds $e^{h+C_i L}p^r$ at integer ranks $\lceil L\rceil\le r\le h^b/(2^i L)$.

When consuming an input after several consecutive links, a single descent may use a factor $t^M$ in order. Below we specify the smaller losses used at each individual link. At level zero take $h=H$, $v=(H-20L)/t$ and the graph in the claim, assumed to have $\alpha<t$. Here $e^H\le |S|\le e^{H+L}$ and $p/v-1=o(H^{-2b})$. The stated link bounds follow since $2(H^b/L+1)L=o(H)$.

For a graph $W$ of order $N$, write $C_j$ for its ordered $j$-clique count and
$$
 X_j=C_j/(q^{\binom j2}N^j),\qquad D_j=y^j(X_j-1).
$$
Here $q$ is the indicated rate, $y\ge0$ an order factor. On empty sets put $D_j=0$. Superscripts $+$ and $-$ mean the positive and negative parts, both nonnegative. Our induction conclusion at $i>0$, at rate $v$ and for every $0\le y_0\le R_i$, is
$$
 h^{a_i}D_2^-\ \le\ L^{-1}\left(1+\sum_{j=3}^k h^{a_{i+j-2}}D_j^+\right). \tag{1}
$$
The order factor on the left and throughout the right side is $y_0$. The freedom to prescribe this factor is what permits linear transfer to a link.

## Common run

Use rate $q=v(1-L^{-10}h^{-a_i})$ at $i>0$ and $q=v$ at $i=0$. Thus $p/q-1\le (2R_i+2)h^{-2b}$. Write $u=h-\ell q$ after $\ell$ selections, $n=|S|e^{-\ell q}$, $y=y_0 N/n$, $\tau=e^{-L/4}$. At the top use $y_0=1$. A run stops below $N=\tau n$ or on a failed crossing test. It also has a last step $K$.

* At $i>0$ take $K=\lfloor\alpha\rfloor+1$. Since $Kq\le(h+C_iL+1)(1-L^{-10}h^{-a_i})$, the last clock exceeds $2L^{J_{i+1}}$. No history can perform $K$ independent selections.
* At $i=0$ take $K=\lfloor(H-3L^{J_1})/q\rfloor$. The last clock lies in $[3L^{J_1},3L^{J_1}+1]$. Here $\alpha(W)q\le u-20L$. The rank-two marks below give codegrees at most $4 e^H p e^{-\ell q}\le qNt^{-1/5}$ because $q|S|\ge e^H$, $N\ge\tau n$ and $p\le t^{-5/9}$. Once all degrees are at most $qN-1$, finish_path rules this out. Indeed $e^{u-L}\le qN\le e^{u+2L}$ and $200\log(u+2L)\le L$.

Use Session with independence budget $\alpha$ and all indicated integer ranks. Use the cap $e^{h+C_iL}p^r$ as the initial allowance, include the whole set among the marks and at level zero include the rank-two links with their own original cap. In the matrix test a mark smaller than the allowance is normalized with that allowance. The rank-two cap is larger than every growing-rank allowance, so its surviving bound follows from the same matrix test. Use $s=r,c=L$ in [Scale](../../../off-diagonal/Discard/CenteredScale.lean).

Here are the numerical checks used throughout. $10^{10}L^5hqr=o(1)$, $32Kq^2=o(1)$, and $e^{-L}\le q$. The allowance lies between $e^{h-10rL}$ and $e^{h-100L}$ since $p\in[t^{-1},t^{-5/9}]$ and $r\ge L$. The number of marks is at most $e^{9hr}$ by mark_count. Uniformly for $c\ge L/10$ and for the rates used below,
$$
 \left(\frac{q+cqL/(2r)}p\right)^r \ge t^{D}
 \tag{2}
$$
for every fixed $D$ when $L$ is sufficiently large. In fact $r\log(p/q)=O(1)$ and $r\log(1+L^2/(20r))\ge L\log(1+L/20)$. The latter follows by concavity of $\log$ or monotonicity in $r$. This pays all fixed powers of $t$ in the initial and live size tests, including the $e^{-20L}$ reserve in Supply.

Take the largest active rank $r$, so $1000r^2L\le u$. It is at least $\lfloor u^b/(2^i L)\rfloor$ since $2b<1$. Put $e=L^2/(10r)\ll L^3 u^{-b}$. On a live set $e^{u-L}\le N\le e^{u+2L}$. [Scale.light](../../../off-diagonal/Discard/CenteredExceptions.lean) at $c=L/10$ gives the following deterministic estimate. On every subset of size at least $Nt^{-M}$ all but at most $Nt^{-4M}$ centers in the containing graph have at most $(1+e)q$ times the subset size as neighbors there. Indeed the surviving cap is at most $4e^{u+C_iL}p^r$, so (2) pays $t^{4M+13}$ and the remaining fixed factors. The atom test follows from $20r^2 L\le u/50$. This argument uses the uniform measure on each fixed subset, with no union over subsets.

The low degree cutoff can use exactly Test.exceptions with $d_{\rm test}=qe$ and $k_0=\lceil q^4N\rceil$. We give the separate check for the restart in that theorem. Use clock $h'=\log(2k_0)=u+O(L)$, inherited rank $r_0=\lceil L\rceil$ with cap $4e^{u+C_iL}p^{r_0}$, rate $q'=q(1-L^6/u)$, $c=L$, and $\lfloor\alpha(W)\rfloor+1$ steps. Since $q\alpha(W)\le u+C_i L$, the remaining clock exceeds $L^6/2$ and hence $1000r_0^2L$. The size bounds and (2) hold here as well since $r_0 L^6/u=o(1)$. The relative loss in restart, including the change of rate, is
$$
 O(L^6/u + t^{-1/2}+u q L+e^{-u/2})=o(e).
$$
For the first term use $r\le\sqrt u$, and for the third use $r\le h^b$ and $h^{1+b}q\ll L^{-100}$. The other tests $q\le e\le1/4$, $1/(q^4N)\le e^{-20r^2L}$ follow directly. Thus we can remove an exceptional set $X$ of size at most $2q^4N$ with the flags and center. Outside it the closed degrees are at least $(1-5e)qN$, sufficient for every active rank. This is a deterministic application of the restart to each test set.

All large subsets used below inherit the next input conditions. In detail, if $W'$ is a subset of a live $W$ with order between $Nt^{-M}$ and $N$, then $h'=\log |W'|=u+O((M+3)L)$ and $q\alpha(W')\le u+C_iL$. Its required ranks up to $(h')^b/(2^{i+1}L)$ are already active. Their surviving caps are at most $4e^{u+C_iL}p^r\le e^{h'+C_{i+1}L}p^r$. The clock, rate and order bounds hold at $i+1$ by the choices of $J,C,R$. These checks apply also to children of one selection or trim before any new crossing test, since these are subsets of the parent. For deeper link passages the same inequalities hold with larger level indices and factors at most $8R_i\,2^{d}\,$ if all links were taken together. At depth $m\ge1$ the actual factor is at most $8R_i\,2^m\le R_{i+m}$.

## Transferring the signed estimates

At a level $i$ live state write $w_j=u^{a_{i+j-2}}$ for $2\le j\le k$ and
$$
 P=\sum_{j=3}^k w_jD_j^+,\quad Q=\sum_{j=3}^k w_jD_j^-,\quad S_*=1+P+Q .
$$
Use these definitions also on the immediate children of a live state, with their new clock and reference order, before any tests. We claim
$$
 Q=o(1)(1+P),\qquad w_3D_2^-=o(1)(1+P)\quad(k\ge3). \tag{3}
$$
Only the first claim is needed on the children. If the child has order below $Nt^{-2}$, all its weighted negative parts sum to $O(Ht^{-4})$. For larger children the same argument as for the parent applies. When $k=2$ the two sums are empty.

We detail the transfer. Choose $D=3(d+2)$. Along a chain of vertex links retain only fractions $f\ge t^{-D}$ with $x=f/q\le2$. Up to $d$ such losses after a first loss $t^{-2}$ are within $t^{-M}$. For an omitted small link and $1\le j\le d$,
$$
 x^j(1+X_j)\le 2t^{-j(D-1)+\binom j2}\le 2t^{-D+1}.
$$
For $x>2$ use the exceptional fraction $\le t^{-4M+2+dD}$ and bound every term by $2t^{d+\binom d2}$. Thus the omitted absolute errors, including all weights at most $2H$, are $o(1)$. The same calculation with no weights proves $X_j\le1+O(e)$ on all sets used for at most $d$ exposures, by the identity
$$
 X_{j+1}(W)=\operatorname{avg}_{v\in W} x_v^j X_j(W_v),\qquad W_v=N_W(v).
$$
Indeed on ordinary links $x_v\le1+e$, and the very small and exceptional errors above are $o(e)$. One can use another $d$ exposures to prove this upper bound inside retained links, still within $M$. A low first link, when a second is exposed, contributes at most $x^{j+1}q^{-j-\binom j2}$ for the absolute rank-$j$ error after both exposures. This is again negligible, as is a high exceptional first link.

Here and below a vertex link has factor $yx$ and measure $y$ times the uniform vertex measure. Under this measure, with $A_j$ and $B_j'$ the integrals of $D_j^+$ and $D_j^-$ of these links, respectively,
$$
 A_j-B_j'=D_{j+1}-y^{j+1}(\operatorname{avg}x^j-1)
 \le D_{j+1}+j y^{j-1}D_2^- . \tag{4}
$$
The inequality is the tangent inequality at one. In particular $D_{j+1}^-\le B_j'+j y^{j-1}D_2^-$.

First prove the following full-list assertion on descendants at a later level $\ell$: with the weights starting at $u^{a_\ell}$ for rank two, the sum of weighted negative parts is $o(1)$ times one plus the sum of weighted positive parts. The clocks $\log|W'|$ and $u$ differ by $O_d(L)$, so all paired weights are within a factor two. At the final level this is (1). Induct backwards, with (1) already proved for the levels under consideration. The rank-two term is controlled by (1). For the other terms integrate the shorter assertion on the retained vertex links at $\ell+1$, with the weights shifted by one. The measure has bounded total mass. This gives
$$
 \sum_j w_{j+1} B_j'\le o(1)\left(1+\sum_j w_{j+1} A_j\right)
$$
where the weights here start at $\ell$. Omitted errors cost $o(1)$ as just checked. By (4) the sum on the right inside parentheses is at most the positive sum on the parent plus the weighted $B_j'$ sum and $O_d(w_2D_2^-)$. Absorb the $o(1)$ multiple of the $B_j'$ sum and use (4) again. This proves the full-list assertion and bounds the integrated absolute errors of the links by a constant times one plus the positive sum on the parent.

At the current level $i$ apply (1) at $i+1$ on the *same* set. This gives $w_3D_2^-\le o(1)(1+P)$ because the shifted weights on ranks at least three are no larger than their original weights. The preceding proof with (4) now works with $w_3$ replacing $w_2$ in the bound for the tangent error. This proves (3) without using (1) at the current level. It also proves the integrated absolute bound on vertex links. Repeating the full-list transfer on those links, the measure after two passages is $y^2/(qN^2)$ per oriented edge and the factor becomes $yw$, where $w$ is the codegree divided by $q^2N$. Consequently with $\langle\cdot\rangle$ denoting the sum over oriented edges divided by $qN^2$,
$$
 y^j\left\langle w^{j-2}|X_{j-2}(W_{uv})-1|\right\rangle
 \ll S_*/w_j,\qquad 4\le j\le k. \tag{5}
$$
Here $W_{uv}$ is the common neighborhood. This uses no measure depending on future moves.

## Trims, fluctuations and selections

Write $Z_j=w^{j-2}X_{j-2}(W_{uv})$ and $V=\langle(w-1)^2\rangle$. Assume $k\ge3$ unless specified otherwise.

Trimming a vertex with degree $xqN\ge qN-1$ lowers $y$ by $\delta=y_0/n$. The [exact deletion identity](../../../off-diagonal/Discard/FourExcess.lean) gives
$$
 D_j'-D_j\le j\delta y^{j-1}(1-x^{j-1} X_{j-1}(W_v)).
$$
For a high degree use $x'=\min(1,x)$ in the upper bound, retaining the whole neighborhood. This only increases the right side since counts are nonnegative. We have $1-1/(qN)\le x'\le1$. The full-list assertion at $i+1$ gives $\sum_{j=3}^k j w_jD_{j-1}(W_v)\ge-o(1)$ at factor $yx'$, since the negative sum is $o(1)$ times one plus the positive sum. The loss from $1-x'$ costs $O_d(H/(qN))=o(1)$. Hence $\sum_{j=3}^k w_j(D_j'-D_j)\le\delta$.

At a clean state $X_2\le1$. For a nonexceptional pair the degree bound and the upper test on a neighborhood imply $w\le1+e$. A neighborhood of size below $Nt^{-M}$ gives this directly. At most $N^2t^{-4M}$ pairs were omitted, and $w\le1/q$; their contribution even multiplied by any of the fixed powers here is $o(t^{-3})$. The lower bound $X_3\ge1-O(e)$ follows from (1) at the last level on the current set and on each retained vertex link with factor one, followed by the tangent inequality for $x^2$. This applies for $k\ge3$ since the last level is then available. Thus
$$
 V=\langle w^2\rangle-2X_3+X_2\ll e .
$$
For $k\ge4$ the [four-clique identity](../../../off-diagonal/Discard/CliqueHierarchy.lean) gives
$$
 V=X_4-2X_3+X_2+\langle w^2(1-X_2(W_{uv}))\rangle,\qquad y^4 V\ll S_*/w_4
$$
by (3), (5) and $X_2\le1$.

The fractional Bonferroni bound and clique_step apply to the actual graph move. For completeness the deletion charge of a retained vertex is zero, of a deleted ordinary vertex one, and of a forced deletion $q$. All charges have mean $q$. The upper bound for the probability of retaining a clique is obtained by keeping the constant, linear and pair terms in the product of one minus the charges. For an adjacent pair the expected product of charges is at most
$$
 \frac{\operatorname{co}(v,z)+2}N+\pi_v+\pi_z,\quad
 \pi_v=2q\left(q-\frac{1+\deg v}N\right)+q^2{\bf1}_{v\in X}.
$$
All $\pi_v\ge0$ and their mean is at most $2q^2(1-X_2)+2q^6$. The normalized count of completions at any vertex is $x^{j-1} X_{j-1}(W_v)=O_d(1)$, by the upper bound and the trivial estimate for tiny neighborhoods. Exposing an ordered pair of clique vertices therefore gives
$$
 \frac{\mathbf E C_j'}{q^{\binom j2}N^j}
 \le (1-jq+\tbinom j2 q^2)X_j+
 \tbinom j2 q^2\langle Z_j(w-1)\rangle+
 O_d\big(q^2(1-X_2)+q^4+1/N\big).
$$
Here the $2/N$ term multiplies $X_j=O_d(1)$. The average surviving order is $(1-q)(N-|X|)$, so Jensen bounds $\mathbf E(N'/N)^j$ below by $(1-q)^j-O_d(q^4)$. Multiply the difference by $e^{jq}y^j$ for the new reference order. Use $e^{jq}(1-q)^j=1+O_d(q^2)$ and the exact decomposition
$$
 Z_j(w-1)=(w-1)+(w-1)^2\sum_{m=0}^{j-3}w^m+(w-1)(Z_j-w^{j-2}).
$$
The first mean is $X_3-X_2$. The second is $O_d(V)+o(t^{-3})$ and in the last term $|w-1|\le 2$ off the negligible tail. It vanishes at $j=3$. This proves
$$
 \mathbf E D_j'-D_j\ll q^2\left(
 |D_j|+S_*/w_j+y^j V+q\right)\qquad(3\le j\le k).
$$
The powers of $y$ accompanying $X_3-X_2$ and $1-X_2$ were bounded using (3) and $y\le 8R_i$.

For $j\ge4$, $w_j y^jV\ll S_*$. For $j=3$ and $k\ge4$ use $y^3V=(y^4V)^{2/3}(yV)^{1/3}$ and the exponent recursion to give $w_3 y^3V\ll L u^b S_*$. For $k=3$ use $w_3=u^{2b}$ and $V\ll e$. Thus with $w_j'=(u-q)^{a_{i+j-2}}$ we have
$$
 \sum_{j=3}^k w_j'(\mathbf E D_j'-D_j)\ll q^2 L^3 u^b S_* . \tag{6}
$$
For $k=2$ this sum is zero. The edge cost from Clock.cost, multiplied by $y_0^2$, is at most a constant times
$$
 q^2\big(y^2(X_3-1)_++q\big).
$$
Indeed the denominator is at least $qn^2/8$, $|X|\le2q^4N$, and $N$ exceeds every fixed power of $t$. For $k\ge3$ use $y^2(X_3-1)_+=(D_3^+)^{2/3}((X_3-1)_+)^{1/3}$ and the upper $O(e)$ bound. At $k=2$ use that upper bound directly. In both cases the scaled edge cost is
$$
 \ll q^2 L^3 u^{b-a_i} S_* . \tag{7}
$$

## One backward inequality

Set $f(u)=L^{-10}h^{-a_i}(u/h)^b$ and take
$$
 B(u,W)= f(u)\left(1+y+\sum_{j=3}^k w_jD_j\right).
$$
On all the states in (3) this is nonnegative. Trims cannot increase it. Holding $y,D_j$ fixed, the clock change alone gives
$$
 B(u,W)-B(u-q,W)\ \ge\ (q/8u) f(u) S_* .
$$
Indeed every exponent $b$ or $b+a_{i+j-2}$ is in $[1/4,2]$, so its relative decrease lies between $q/(4u)$ and $2q/u$. The negative terms are paid by (3), which gives $31(P+Q)\le1+32(P-Q)$ uniformly for large $t$. This is the signed weight inequality. In this display the second evaluation uses the old order and deviations until the graph move is included.

Now $\mathbf E y'\le y$ since $e^q(1-q)\le1$. By (6) the increase from the graph move costs $O_d(f(u)q^2L^3u^b S_*)$. It fits in half the decrease since $q h^{1+b}\ll L^{-100}$. The edge cost (7) fits in the other half since
$$
 q u^{1+b-a_i}\le qh^{1+b}h^{-a_i}(u/h)^b\ll L^{-100}h^{-a_i}(u/h)^b .
$$
This verifies the expectation inequality **before** checking the next crossing, including the children on which it fails.

For $y_0>0$ take the account with debt $2\tau^2+\max(B,0)/y_0^2$. The maximum is inactive on live states, the initial graph, and all their actual children by (3) and the small-child estimate. It gives the required floor even on arbitrary unreachable sets. The empty case $y_0=0$ of (1) is immediate. The account bound yields, at the selection rate $q$,
$$
 -D_2 \le f(h)(1+y_0+P)
  + y_0^2\big(2/(q|S|)+2\tau^2+128h^b t^{-2}\big).
$$
The last term is $o(L^{-10}h^{-a_i})$ since $h\le H+O_d(L)\le 2t^{4/9}$. This finishes the induction step as follows. At level $i>0$ the rate change has size $\epsilon=L^{-10}h^{-a_i}$. If $X_2(v)\le1$, changing back to $v$ increases the deficit by $O_d(\epsilon)$. For every higher rank use
$$
 D_j^+(q)\le(1+O_d(\epsilon))D_j^+(v)+O_d(\epsilon)
$$
by the ratio of the rates and bounded $y_0$. The total additive weighted cost is $O_d(h^{a_i}\epsilon)=O_d(L^{-10})$. Hence the bound implies (1) for all sufficiently large $t$. When $X_2(v)>1$, (1) is automatic. This proof includes the last level, where only (7) for $k=2$ is needed and there is no shorter induction hypothesis.

At level zero no rate change is needed. The original caps, exposed one vertex at a time, give $X_j\le (p/q)^{\binom j2}$ for $j\le d$, because $e^H/|S|\le p$. Thus $P=O_d(LH^{a_1-1})=o(1)$. The conclusion is $1-X_2=O_d(L^{-10}/H)$. But $X_2\le e^H/(q|S|)\le(H-102401L)/(H-20L)$, a contradiction.

This gives the mathematical implication requested by `RankEstimate (d-2)` with logarithmic power $400$. Together with the verified rank-two case and the row induction it gives $R(m+2,t)\le\lceil e^{b_m}t^{102401}\rceil$ for each fixed $\beta<4/9$, eventually uniformly in $m\le t^\beta$. Here $b_0=L$, $b_{j+1}=b_j+L-\log b_j$. There is no assertion at equality.

## Lean proof

For the notation in the code put $n=d-2$ and $B(n)=4-2(2/3)^n$. CenteredHierarchy exports three conclusions.

* `rank_estimate n` proves the local statement with a fixed logarithmic power depending on $n$.
* `rank_without_log n` gives the same local conclusion throughout $t^{1/5}\le H\le t^{B(n)/(1+2B(n))}$. In particular it implies the displayed hypothesis with power $400$ for all sufficiently large $t$. The direct proof at rank $n+1$ has a strictly larger cutoff. The difference times $\log t$ absorbs every fixed multiple of $\log\log t$.
* `polynomial_four_ninths` applies the [row induction](../../../off-diagonal/Discard/CenteredRows.lean) to the entire hierarchy. Choose one fixed rank after fixing $\beta<4/9$. Neither the power $102401$ nor the ideal recurrence depends on that rank. The threshold in $t$ can depend on $\beta$.

### Finite estimates

CenteredLinks uses $x=y/N$ as the free normalization. The initial $y$ lies in $(0,100^{-(n+1)}]$. CenteredChain controls both the weighted negative parts and a sum of absolute deviations after one link. This second conclusion permits the next exposure on oriented edges. CenteredScope obtains those bounds on all subsets by combining the inductive estimate on large subsets with a direct bound on small ones.

CenteredTrim pays for high-degree deletions. CenteredMomentStep retains the codegree variance term in the selection estimate. CenteredProcess converts the local inequalities into an initial density estimate. The required tests concern the current clock and the next clock, including children that trigger an alarm.

### Induction and rate change

CenteredTrack uses a local logarithmic scale $L$, initially $\log t$. At a starting clock $h$ it monitors all ranks $\lceil L\rceil\le r\le\lfloor h^b\rfloor$. CenteredResidual picks the largest active rank. The restart uses the smallest one. The selected rank is at most both $h^b$ and the square root of the remaining clock, so both the running cost and the rate change fit its error allowance.

CenteredInheritance keeps the clock $u$ and passes $L^2$ to the next level. The new order interval $[e^{u-L^2},e^{u+L^2}]$ contains the relevant subsets. All needed link ranks are still active in the parent. CenteredUniform doubles the powers in the clock and cost hypotheses to accommodate that substitution. The scale change makes the shorter chain's error $1/L^2$, small enough for the parent's $1/L$ estimate.

At an interior level with $n$ extra ranks the weight is $W=h^{bB(n)}$ and $bB(n)<1$. CenteredDescent reduces the incoming rate $v$ to $v(1-L^{-4}/W)$. The resulting time saving dominates the required fixed power of $L$ once the starting clock is large enough. CenteredOutcome returns the edge estimate at rate $v$. CenteredInterior uses the shorter-chain hypothesis again at the initial clock to recover the full chain.

At the outer level $W=H$. CenteredOuter uses the two-link cap and the ten-hit finish. CenteredInitial bounds the initial positive terms directly from the original caps. Together these give $H(1-M/(qN^2))\le1$ in CenteredLocal, where $M$ counts ordered edges. The [sharper terminal estimate](centered-factor.md) now uses $\tau=H^{-1/2}L^{-4}$ and $qt=H-f$ with $f=\tfrac12\log H+(30J+30)\log L\le20L$. The vertex cap then forces $N(H-f-1)\le e^Ht$, contradicting the chosen order and supporting a smaller polynomial factor.

Run verify_half.sh to build the package, print the axiom dependencies and replay the proof modules.

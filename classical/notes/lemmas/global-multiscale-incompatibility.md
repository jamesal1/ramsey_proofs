# A positive cubic on the whole graph and its clique links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


17 December 2026 · Mathematical draft · The factorial gap · [Uniformity down the links](uniform-links.md) · [Simultaneous link moments](simultaneous-factorial-links.md)

**Result.** At a fixed factorial ceiling, edge deficits in the Gram matrix of centered neighborhoods force positive cubic mass on nonedges. If the mean square on nonedges is $o(q)$ for $q=\log(t)/t$, the *same pairs* must contribute at least order $q$ to the mean square in a positive fraction of first links, above arbitrarily large codegree thresholds. Two or more steps down, through row two, the **average** of those second moments in units of $q$ must diverge. This uses the independence bound on the induced graph of simultaneous neighbors. A separate positivity inequality tests different overlapping links at once. The estimates do not exclude all equality sequences. There is no new strict Ramsey coefficient or formal verification here.

## Proof flow

1. Fix one row $m\ge3$ before sending $t$ to infinity. Use degree saturation and the next two Ramsey ceilings. They force a negative centered inner product on each edge with typical endpoints.
2. Take a tensor cube over **all** vertices of the parent. Its diagonal is negligible at this scale. Distinguish whether the positive mass paying for the edges lies on moderate or large codegrees.
3. For a large codegree, impose $\alpha<t$ inside that pair's common graph. Count actual cliques there, preserving the pair on the way down. This transfers the positive cubic to second moments on nonedges in every lower row down to row two.
4. Repeat after deleting an arbitrarily small fraction of first-link coordinates. An order inequality for Gram matrices limits the cost. Thus concentrating all the excess in a vanishing fraction of first links cannot repair a parent with negligible nonedge mean square.
5. On a nested family, use several Gram matrices in the *same* tensor. Check what is still missing at the scale of ordinary contact concentration.

All hypotheses in this note refer to a single graph and its actual induced subgraphs. Universal saturation would supply the hypothesis at any one fixed $m$. No rates uniform in $m$ are assumed.

## Normalization

Write $s_j=tq^{-j}/j!$, $p_j=jq$, $S_j=p_j^2s_j$ and suppose
$$
 |G|\sim s_m,\qquad K_{m+2}\not\subset G,\qquad \alpha(G)<t.
$$
An ordered $h$-clique $A$ has link $H_A=G[N(A)]$ in row $j=m-h$. Include the empty clique and $H_\varnothing=G$. For $j\ge2$ and $x,y\in H=H_A$, write $c_H(x,y)=|N_H(x)\cap N_H(y)|$. Define the centered Gram
$$
 B_H(x,y)=\frac1{s_j}\sum_{v\in H}
 \left(\frac{\mathbf1_{xv\in E}}{p_j}-1\right)
 \left(\frac{\mathbf1_{yv\in E}}{p_j}-1\right)
 =\frac{c_H(x,y)}{S_j}-\frac{d_H(x)+d_H(y)}{s_{j-1}}+\frac{|H|}{s_j}.
$$
Using $s_j$ even on exceptional links avoids a random denominator. Throughout, a nonedge means an ordered pair of **distinct** nonadjacent vertices. Set
$$
 V(H)=s_j^{-2}\sum_{xy\text{ nonedge}} B_H(x,y)^2,\qquad
 V^+(H;R)=s_j^{-2}\sum_{xy\text{ nonedge}} (B_H(x,y)_+)^2
                 \mathbf1_{\{c_H(x,y)\ge R S_j\}},\qquad
 U(H)=V^+(H;0).
$$
Write $\overline V_h^+(R)$ for the uniform average of $V^+(H_A;R)$ over ordered $h$-cliques. All counts refer to the same $t$. The ceilings give $|H|\le(1+o(1))s_j$, $d_H\le(1+o(1))s_{j-1}$ and $c_H(x,y)\le(1+o(1))s_{j-2}$ on edges. In particular $B_H\ge c_H/S_j-3$. At typical links the [degree and completion estimates](uniform-links.md#tightness-in-every-preceding-row) give $|H|\sim s_j$ and degrees $\sim s_{j-1}$ at all but a vanishing fraction of vertices. One can take a deterministic vanishing tolerance here by diagonal selection.

## The positive cubic

Let $B=B_G$ and keep only the vertices $X$ of typical degree, $|X|\sim s_m$. Then uniformly on edges inside $X$,
$$
 B(x,y)\le-1/m+o(1)
$$
because $s_{m-2}/S_m=(m-1)/m$. The omitted vertices see $o(p_m s_m^2)$ edges by the degree ceiling. For any set $D\subseteq X$, the sum of $B(x,y)^3$ over $D^2$ is nonnegative. It is the squared norm of the sum of the tensor cubes of the centered rows. The diagonal is $O_m(|D|q^{-3})$. For $D=X$ this is $o(qs_m^2)$ since $s_m q^4=tq^{4-m}/m!\to\infty$ already at $m=3$. Consequently
$$
 \boxed{\quad s_m^{-2}\sum_{xy\text{ nonedge in }X} B(x,y)_+^3
              \ \ge\ (1/m^2-o(1))q.\quad}                     \tag{1}
$$
The positive part matters. Negative deviations on nonedges can only increase the demand. The argument applies to all $D$ simultaneously, with right side $(1/m-o(1))^3 2e(D)/s_m^2-O_m(|D|q^{-3}/s_m^2)$. For example every $D\subseteq X$ of size $\omega(q^{-4})$ needs $\Omega_m(q |D|^2)$ positive cubic mass by the hereditary edge bound below. A strongly regular pattern with $o(q)$ absolute third moment on nonedges cannot realize this row. The diagonal argument alone does not apply in row two.

## Moving the same pair through many links

For every fixed $1\le h\le m-2$ and $R\ge0$ there are $K=K(m,h,R)$ and $a=a(m,h)>0$ such that, writing $Z_{xy}=c_G(x,y)/S_m$,
$$
 \boxed{\quad
 \overline V_h^+(R)\ \ge\ \frac{a}{s_m^2}
     \sum_{xy\text{ nonedge},\ Z_{xy}>K} Z_{xy}^{h+2}.
 \quad}                                                      \tag{2}
$$
The coefficient $a$ can be taken independent of the threshold. This is a reverse use of the [hereditary moment transfer](accumulated-incompatibility.md#a-gain-of-one-moment-per-link), retaining only nonedges and the tail in the lower row.

For detail, in any induced $F$ of order $f\ge t^{3/2}$ the mean degree is at least $b_m q f$ for some fixed $b_m>0$. Indeed $\alpha<t$ gives mean degree $d\ge f/t-1$. Keeping at least half the vertices of degree at most $2d$ and applying the fixed-clique independence estimate $\alpha\gg_m f\log d/d$ gives the claim, as in [group capture](group-capture.md#contact-estimates-on-smaller-subsets). If $F$ is the current common graph of $x,y$, then exposing its next vertex $v$ changes its order to $d_F(v)$ exactly. For any integer $r\ge1$, convexity or summing over degrees at least $b_m q f/2$ gives
$$
 \sum_{v:\ d_F(v)\ge b_m qf/2}d_F(v)^r
     \ge f(b_m q f/2)^r.
$$
In row $i$ the ratio $S_{i-1}/(q S_i)=(i-1)^2/i$ is constant. Thus every retained step preserves at least a fixed fraction of the normalized order. Before the last step $i\ge3$ and $S_i\gg t^{3/2}$. Choose $K$ sufficiently large that the last normalized order exceeds $\max(R,6)$ on every retained path. At its endpoint $B_{H_A}(x,y)\ge c_{H_A}(x,y)/(2 S_{m-h})$. Starting with the square and applying the displayed inequality backwards through the $h$ steps proves
$$
 \sum_{A\subseteq N(x,y)}
 (B_{H_A}(x,y)_+)^2\mathbf1_{\{c_{H_A}(x,y)>R S_{m-h}\}}
 \ \ge\ a' Z_{xy}^{h+2}\prod_{i=m-h+1}^m S_i ,
$$
where $A$ ranges over ordered $h$-cliques. Each term is a nonedge in that link. Finally
$$
 s_m^2\prod_{i=m-h+1}^m S_i
 =s_{m-h}^2\prod_{i=m-h+1}^m s_i
$$
by $s_i S_i=s_{i-1}^2$. The last product of $s_i$ is asymptotic to the number of ordered $h$-cliques. This proves (2). The independence input is used **inside every one of the overlapping common graphs**, including exceptional ones. Ignoring the fact that every clique of the pair graph is a face would invalidate this step.

Split (1) at $Z=K$. Below $K$ its positive cubic costs at most $(K+2)U(G)$. Above $K$ use Hölder between powers two and $h+2$, and $B_+\le Z+2$. With constants depending only on the indicated fixed parameters,
$$
 \boxed{\quad q\ \le\ C_{m,h,R}U(G)
           +C_{m,h}\,U(G)^{1-1/h}\,\overline V_h^+(R)^{1/h}.
 \quad}                                                      \tag{3}
$$
For $h=1$ interpret the second term without $U$. In particular if $U(G)=o(q)$, then for every fixed $R$,
$$
 \overline V_h^+(R)\ \ge\ c_{m,h}q\left(\frac{q}{U(G)}\right)^{h-1}.
                                                               \tag{4}
$$
Thus $\overline V_h^+(0)=O(q)$ at any fixed $2\le h\le m-2$ forces $U(G)=\Omega(q)$ in the parent. For $h=1$ bounded mean alone still permits escape to arbitrarily large codegrees.

There is an unconditional consequence of saturation for $m\ge4$. Use the [logarithmically weighted endpoint moment](accumulated-incompatibility.md#one-further-moment-with-a-logarithmic-loss), which gives $s_m^{-2}\sum_{Z_{xy}>t^\eta} Z_{xy}^m=o_m(1)$ for every fixed $\eta>0$. Then
$$
 U(G)=\omega_m\!\left(q^{(m-2)/(m-3)}\right).                 \tag{5}
$$
Indeed, if $U(G)=O(q^{(m-2)/(m-3)})$ along a subsequence, choose $0<\eta<1/(m-3)$. The cubic contribution below $t^\eta$ is at most $(t^\eta+2)U(G)=o(q)$. Above this threshold the normalized $m$th moment of $B_+$ is $o(1)$ by $B_+\le Z+2$. Interpolating with the second moment gives $o(q)$ again, with exponents $(m-3)/(m-2)$ and $1/(m-2)$. This contradicts (1). The cutoff removes a logarithmic loss relative to interpolation using the whole $m$th moment. This lower bound still tends to zero.

In fact for a uniform $x$ the row sum $s_m^{-1}\sum_{y:\,xy\text{ nonedge}} B(x,y)_+^2$ divided by $q^{(m-2)/(m-3)}$ tends to infinity in probability. If a fixed multiple sufficed on a set $D\subseteq X$ of positive limiting proportion, use the restricted version of (1) on $D$ and the same interpolation. The global upper moment still bounds the restricted one. Thus the second moment in (5) cannot come entirely from exceptional vertices.

## Exceptional first links cannot carry it all

Under $U(G)=o(q)$ and $V(G)\le Cq$, there are $\delta,c>0$ depending only on $C,m$ such that for **every fixed** $R$,
$$
 \liminf\ \frac1{|G|}\big|\{v:V^+(G[N(v)];R)\ge c q\}\big|\ \ge\delta .
                                                               \tag{6}
$$
In particular this applies if the whole nonedge mean square is $o(q)$. One may take a sufficiently slowly diverging $R(t)$ in (6), losing a fixed factor in the proportion. A version of uniform integrability sufficient to contradict this branch would bound the fraction in (6) by $o_{R\to\infty}(1)$ in the iterated limit for each fixed $c>0$.

To prove it, let $W$ be **any** set of at least $(1-\delta)|G|$ vertices. Restrict the *coordinate* sum defining $B$ to $v\in W$, keeping the same centering and normalization, and denote the result by $D$. Then $0\preceq D\preceq B$. In particular
$$
 \|D\|_F^2\le\|B\|_F^2\le C' q s_m^2
$$
with $C'=C+O_m(1)$. For the first comparison, $\operatorname{tr}((B-D)(B+D))\ge0$ by positivity. The last bound counts nonedges by hypothesis, edges by the codegree ceiling and the diagonal by $O_m(s_m q^{-2})$. Put $Z_W(x,y)=|N(x,y)\cap W|/S_m$.

Keep the typical-degree vertices $x$ losing at most $\sqrt\delta\,s_{m-1}$ neighbors outside $W$. The discarded fraction is $O(\sqrt\delta)+o(1)$ by summing degrees of the removed coordinates. On retained pairs
$$
 D(x,y)\le B(x,y)+2\sqrt\delta,\qquad
 D(x,y)\le Z_W(x,y)+2 .
$$
On retained edges this is at most $-1/(2m)$ by the first bound for small enough $\delta$. At least half the original directed edge mass remains. Applying the tensor cube on the retained set forces total positive cubic on nonedges at least $c_m q s_m^2$, uniformly in $W$.

For $Z_W\le K$ split positive $D$ at $4\sqrt\delta$. The lower part contributes at most $4\sqrt\delta\,C'qs_m^2$. On the upper part $D\le2B_+$, so the contribution is at most $4(K+2)U(G)s_m^2$. First choose $\delta$ small enough independently of $K$. Then for each fixed $K$, at least half the required mass must have $Z_W>K$ for large $t$. This is where control of both signs of the nonedge deviations is used.

For each such pair take $F=G[N(x,y)\cap W]$ in the first step of (2). Its degrees are lower bounds for the actual codegrees in $G[N(v)]$ at $v\in F$. Choosing $K=K(m,1,R)$ as there gives
$$
 |G|^{-1}\sum_{v\in W} V^+(G[N(v)];R)\ \ge\ c'_m q
$$
uniformly, with $c'_m$ independent of $R$. Taking $W$ to consist of all vertices below half this threshold proves (6). Thus a positive fraction is necessary even when the location of the large codegrees or the exceptional links is chosen after inspecting the full graph.

## The same signed test across overlapping links

Take a uniform ordered $(m-j)$-clique $A$ with $3\le j\le m$. Set $J=H_A$. Let $H$ run over the links of **all** subcliques of $A$, including the parent and $J$, with row indices $i(H)=m-|A'|$ for $H=H_{A'}$. Restrict their matrices to $J$ and put $D_H=i(H)B_H$. With probability tending to one there is a common set $X\subseteq J$ of $(1-o(1))s_j$ vertices such that on every edge of $X$ all these matrices have entries at most $-1+o(1)$. Indeed each $X$-vertex only needs typical degree in all the indicated ambient links. A uniform vertex of $J$ extends $A$ to an asymptotically uniform clique by the completion ceilings. Projecting to that vertex and any specified subclique of $A$ gives typical degree in the corresponding link. Averaging over $A$ and taking the finite union proves the claim.

For **any** odd $k\le j$ and any $H_1,\ldots,H_k$ in this collection with repetitions,
$$
 \boxed{\qquad
 s_j^{-2}\sum_{xy\text{ nonedge in }X}
          \prod_{a=1}^k D_{H_a}(x,y)
 \ \ge\ (1-o(1)) p_j.
 \qquad}                                                     \tag{7}
$$
The product is the inner product of two tensors from the same two vertices. The sum over all pairs is a squared norm. The diagonal costs $O_{m,k}(q^{-k}/s_j)=o(q)$ since $k\le j$, and the directed edge mass contributes at most $-(1-o(1))p_j$. This proves the **signed** inequality, without dropping any negative nonedge terms.

For example weight the nonedges in $X$ proportionally to $D_J(x,y)^2$, writing $M$ for the sum of these weights divided by $s_j^2$ before normalization. The weights have positive sum by (7). The resulting single probability law satisfies
$$
 \mathbb E D_H(x,y)\ \ge\ (1-o(1))p_j/M
 \qquad\text{for every }H .
$$
If $V(J)\le C q$, then $M\le j^2 C q$, so each of these means is at least $(1-o(1))/(jC)$. The same weighting must work for incomparable subcliques as well as nested ones. This need not give a single pair with all entries positive. It gives a joint constraint even if individual moments for the different links are all permitted.

## Remaining branches

The [bounded observation model](infinite-factorial-hierarchy.md#a-positive-model-for-the-bounded-observations) by itself does not enforce (1). For example replacing every normalized nonedge codegree by one and taking regular degrees gives zero nonedge cubic against a positive requirement. Relative errors that vanish without a rate can supply the whole difference. The [random face comparison](shared-witness-rank.md) does not supply the clique propagation in (2), which needs every clique of an actual common graph. No compression or upper bound on the rank of a matrix of witnesses is used here.

The unresolved alternatives are substantial.

* Nonedge deviations may themselves have mean square $\gtrsim q$ in every row. The contact and fourth-moment estimates give only $o(1)$ at fixed $m\ge3$. Formula (7) then constrains where the compensating mass lies, without excluding it.
* Even $U(G)=o(q)$ is still possible under the known bounds. Equation (4) requires increasing moments further down. Equation (6) localizes the first step if $V(G)=O(q)$. A comparable localization for several steps is missing. Removing all first coordinates in a small exceptional set preserves positive semidefinite order. Deleting all paths through exceptional deeper cliques can destroy the hereditary edge bound in a common graph.
* A precise sufficient new input at any fixed $m\ge4$ would be $U(G)=o(q)$ together with $\overline V_2^+(0)=O(q)$, by (3). At $m=3$ it would suffice to have $V(G)=o(q)$ and the iterated tail bound following (6). Neither follows from a first moment for uniform root pairs. For example a scalar deviation with mass $p_m$ at $-1/m$, mass $p_m$ at $1/m$ and zero elsewhere already has every fixed absolute moment $O_m(q)$, equal positive and negative cubic masses and vanishing first absolute moment. This is a check on the scales of the tests, with no claim of a graph realization.

The strict factorial saving remains open.

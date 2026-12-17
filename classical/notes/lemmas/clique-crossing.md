# Common pages and the half exponent for growing cliques

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


**Lean theorem, 15 December 2026.** [Discard.ramsey_half and Discard.ramsey_half_eventually](../../../off-diagonal/Discard/HalfBound.lean) prove (1) with $c=e^{-100}$ and $t\ge\exp(\exp 5000)$ and its eventual consequence. The proof flow starts from the [small rows](shared-centers.md). The mathematical argument below describes the original version. The Lean proof makes several changes.

* [CliqueMoment](../../../off-diagonal/Discard/CliqueMoment.lean) uses a weighted cover by neighborhoods of an independent set to lower bound the total weight of ordered cliques. [HeavyCenters](../../../off-diagonal/Discard/HeavyCenters.lean) obtains the small exceptional set from this count.
* [CrossMarks](../../../off-diagonal/Discard/CrossMarks.lean) monitors each set $S$ using the weights $B/(2n)+{\bf1}_S B/(2\max(B,|S|))$. This keeps a positive minimum page weight and permits a factor four in the moving caps. There is no need to partition a link.
* [CrossAverage](../../../off-diagonal/Discard/CrossAverage.lean) combines the two entropy estimates in a single potential. [CrossClean](../../../off-diagonal/Discard/CrossClean.lean) bounds the potential for every admissible assignment of label weights at the next step, taking their conditional means at the current step. At a crossing the assignment can place almost all its mass on a violating mark. This pays for removing that outcome from the law. [CrossRun](../../../off-diagonal/Discard/CrossRun.lean) iterates the resulting estimate on a finite mesh.
* [CrossSchedule](../../../off-diagonal/Discard/CrossSchedule.lean) uses $\lceil(H-x)/(100L^2)\rceil$ samples. The proof spends part of the logarithmic reserve at each step. [HalfProduct](../../../off-diagonal/Discard/HalfProduct.lean) converts the graph estimate to the rounded Ramsey statement.

## Claim

Write $L=\log t$ and $m=k-2$. There is an absolute $c>0$ such that for all sufficiently large $t$ and all integers $m\ge0$,
$$
 m^2 L^5\log L\le ct
 \quad\Longrightarrow\quad
 \boxed{\displaystyle R(m+2,t)\le
 \left\lceil
 \frac{t^{m+1}\exp(-4(m-100L^2)_+/(5L))}
 {m!\prod_{i=1}^m (L-(1+5/i)\log(iL))}
 \right\rceil.} \tag{1}
$$
For each fixed $\beta<1/2$ this includes all $m\le t^\beta$ once $t$ is sufficiently large depending on $\beta$. It leaves a polylogarithmic loss at $\sqrt t$. The statement concerns the product, with all its individual logarithms retained. The previous Lean result takes $m^3 L^4\le t$.

The [first-crossing argument](first-crossing-information.md) had a difficulty with edges whose conditional probabilities jump together on the same pages. Instead of bounding the number of jumps, we bound the hit fraction that can multiply their cost. The new input is a cap on the common neighborhood of each clique of size $r=\lceil L\rceil$. The Ramsey induction supplies this cap from an earlier row. We track it through deletion along with the edge cap.

## A weighted clique test

Suppose a current graph has independence number at most $t$. Write $D$ for an upper bound on the common-neighborhood order of each $r$-clique. Give the vertices any probability law $\nu$. Suppose a nonempty set $A$ of centers satisfies $\nu(N(i))\ge z$ for each $i\in A$, using open neighborhoods. For any positive integer $l$, put $M_0=\binom{t+r-1}{r-1}$. Then
$$
 2 M_0^2\max_v\nu_v\le z^l
 \quad\Longrightarrow\quad
 \frac{(z^l/2)^r}{2 M_0^r}\le (D/|A|)^l . \tag{2}
$$
To prove this, draw $l$ independent uniform centers from $A$ and write $W$ for their common neighborhood. Jensen gives $\mathbb E\nu(W)\ge z^l$. When $\nu(W)\ge z^l/2$, draw $M_0$ independent vertices from $\nu$ conditioned on $W$. The collision probability is at most $\binom{M_0}{2}\max_v\nu_v/\nu(W)\le1/2$. With no collision they contain an $r$-clique by the elementary binomial Ramsey bound against an independent set of size $t+1$. A union bound over positions shows that the probability for $r$ independent draws from $\nu$ to form a clique inside $W$ is at least $\nu(W)^r/(2 M_0^r)$. The truncated mass $\nu(W){\bf1}_{\nu(W)\ge z^l/2}$ has expectation at least $z^l/2$. Jensen gives the left side of (2) after averaging. In the other order, each specified clique survives all the centers with probability at most $(D/|A|)^l$.

We will use the following consequence. Assume
$$
 t^{1/25}\le H\le\sqrt t,\quad p=4H/t,\quad u=e^{12}p,\quad
 D\le20\sqrt L\,q p^{r-1},\quad
 \max_v\nu_v\le\exp(-H/(500L)).
$$
Then
$$
 \big|\{i:\nu(N[i])>u\}\big|<q t^{-3}. \tag{3}
$$
Indeed use $z=u/2$, since one atom costs less than $u/2$. Take $l=\lceil L^3\rceil$. The atom condition of (2) holds since $\log M_0=O(L^2)$ and $l\log(1/z)=O(L^4)$. If $|A|\ge q t^{-3}$, then
$$
 \frac{D}{|A|z^r}\le 20\sqrt L\,t^3 p^{-1}(2e^{-12})^r\le e^{-6L}.
$$
Raising to $l$ contradicts (2), which requires the result to be at least $1/(2^{r+1}M_0^r)=\exp(-O(L^3))$. The estimate is uniform over all such laws $\nu$. In particular the law may depend on the past and the posterior probabilities.

## The graph estimate and the stopping rule

Let $H=\log U$ and $t^{1/25}\le H$ with
$$
 H^2 L^3\log L\le ct . \tag{4}
$$
Take a graph of order $n\ge U$, mean degree at most $U$, and independence number at most $t$. Assume that all edges have codegree at most $Up$, and all $r$-cliques have common neighborhood of order at most $B=Up^{r-1}$, with $p,r$ as above. We prove
$$
 \alpha\ge \frac{nX}{F},\qquad
 F=U(1+1/(10L)),\qquad X=H-H/(100L). \tag{5}
$$
All constants in the argument are absolute. We may first assume $c\le1$ and decrease it at the end. In particular $H\le\sqrt t$. The random-order inequality gives $n\le t(U+1)$.

Make the following list of fixed vertex sets called marks.

* Include the common neighborhood of every original $r$-clique.
* Partition each original edge common neighborhood into sets of size at most $\lfloor B\rfloor$ using at most $3Up/B$ blocks. Include all the blocks.
* Likewise partition the whole vertex set into at most $3n/B$ blocks and include them.

The bound on the list size is $\exp(O(HL))$ since it is at most $n^r+3n^2 Up/B+3n/B$. All marks have initial size at most $B$. Track their remaining vertices even if some defining roots have been removed.

Use a finite mesh $d=X/J_*$ with $J_*$ an integer large enough that $d\le e^{-10H}$. Before step $\ell$ write $x=\ell d$, $a=(1-d)^\ell$, $b=Ba$. Uniformly,
$$
 \log b\ge H-x-O(L^2)-O(Hd)\ge0.99(H-x).
$$
Here $H-x\ge H/(100L)$ dominates every fixed power of $L$. At the first mesh time any mark has at least $2b$ surviving vertices, record one such mark by a fixed tie rule and empty the path. For the information calculation retain the state just before emptying as its terminal state. Until a crossing each path has order at most $6na$, edge codegrees at most $6Upa$ and $r$-clique common neighborhoods of order at most $2b$. At a crossing its order just before cleanup is at most $6na/(1-d)\le7na$ by the preceding mesh time.

Let $N$ be expected remaining order and $M$ twice expected edge count, both after cleanups. Use
$$
 q=FN/n,\qquad J=\frac{(N/n)^2-M/(nF)}{a^2}.
$$
Stop all paths at the first deterministic time $J<1/(100L)$ or at $X$, whichever comes first. On each active path with current degrees $d_v$ select each vertex $v$ with probability $d/q$ and remove its closed neighborhood. Alternatively discard just $v$ with probability $d(q-d_v)_+/q$. These are mutually exclusive moves. Use the remaining probability for an idle move. Every live vertex is removed with probability at least $d$, so $N\le na$ inductively. Before the deterministic stop,
$$
 Fa/(10\sqrt L)\le q\le Fa .
$$
This also verifies that the probabilities sum to at most one by the mesh choice. Each step earns $dn/F$ expected selections across the law, and the selected vertices are independent. The cap $D=2b$ satisfies the hypothesis of (3).

For clarity, let $T$ count expected ordered triangles, let $h_i^*=(q-d_i)_+$ and use expected sums over live vertices. Before the next cleanup the updates are
$$
 N'=N-(d/q)\mathbb E\sum_i(1+d_i+h_i^*),\qquad
 M'=M-(d/q)\left(2\mathbb E\sum_i d_i(d_i+h_i^*)-T\right).
$$
The edge identity uses $|N[i]\cup N[j]|=d_i+d_j-c_{ij}$ on edges of codegree $c_{ij}$. Squaring $N'$ and using $q=FN/n$ gives
$$
 J'\ge\frac{(1-2d)J-d(2N+T/q)/(nFa^2)}{(1-d)^2}.
$$
The omitted terms come from $\mathbb E\sum_i(d_i-q)_+^2$ and the square of the order loss. Since $J\le1$, $M\le nFa^2$ and $T\le6UpaM$, the total loss before cleanups is $O(Hd+H\sqrt L\,p+H e^{-H/(200L)})=o(1/L)$ by (4). Emptying paths at first crossings costs at most $14P$ in total, where $P$ is the probability of crossing by the deterministic stop. Indeed removing edges helps and the mean order before a cleanup is at most $na$ at that time. As $J_0\ge1/(10L+1)$, it suffices to prove $P<L^{-2}$ to reach $X$.

## Information at a page

Assume $P\ge L^{-2}$. The random label is the recorded mark at the first crossing, or null if there is no crossing. At an active history write $\pi_e$ for the conditional probability of a non-null label $e$, $\pi'_e(i)$ for its value after the next move $i$, and $R_e(i)=\pi'_e(i)/\pi_e$, taken to be one when $\pi_e=0$. All posteriors are computed in the original law, including on moves killing the vertex of interest. Use $\mathbf E_i$ for conditional averaging over moves. Write $\sum_*$ for the sum over steps with expectation over active histories, stopping each path at its own crossing or the deterministic stop. We have $\mathbb E[{\bf1}_{\rm active}\sum_e\pi_e]\le P$ at every step.

By telescoping $\pi\log\pi$ over the label probabilities, with $\Phi(z)=z\log z-z+1$ and $0\log0=0$,
$$
 I=\sum_*\mathbf E_i\sum_e\pi_e\Phi(R_e(i))\le O(PHL). \tag{6}
$$
The omitted null contribution is nonnegative. Initial entropy is at most $P(\log(1/P)+1+O(HL))$ and terminal entropy is zero.

Write $S_e$ for a mark. For each live page (vertex) $v$ let
$$
 h_v=\sum_{e:v\in S_e}\pi_e,\quad h'_v(i)=\sum_{e:v\in S_e}\pi'_e(i),\quad
 f_v(i)=D_v(i)d/\mathbf E_i D_v,
$$
where $D_v$ indicates removal by the move before cleanup. Then $0\le f_v\le D_v$ and $\mathbf E_i f_v=d$. Put
$$
 A_*=\sum_* \frac1b\sum_{v\ {\rm live}}\mathbf E_i f_v(i)(h_v-h'_v(i))_+ .
$$
The potential $\sum_{v\ {\rm live}} h_v/b$ starts at most $P$ and ends at least $2P$ in expectation. Its one-step expected increase is at most the corresponding term of $A_*/(1-d)$, using $1-D_v\le1-f_v$ and $\mathbf E_i h'_v=h_v$. Consequently
$$
 A_*\ge(1-d)P,\qquad
 \frac1b\sum_{v\ {\rm live}}h_v\le2\sum_e\pi_e\quad\text{before crossing}. \tag{7}
$$

Use $\tau=\exp(-10L^2)$ and $\psi(0)=0$, $\psi'(u)=1+\log((1+\tau)/(u+\tau))$ on $[0,1]$. Thus $1\le\psi'\le O(L^2)$. The second information bound is
$$
 I_1=\sum_* \frac1b\sum_{v:h_v\ge\tau}\mathbf E_i
       \frac{(h_v-h'_v(i))_+^2}{h_v}
 \le O(L^2)(P+A_*). \tag{8}
$$
In all sums over pages only live vertices count. To verify (8), let $s=h_v$, $z=h'_v(i)$ and $T_*=\psi(s)+\psi'(s)(z-s)$. Concavity gives $T_*\ge\psi(z)\ge0$ and
$T_*-\psi(z)\ge(s-z)_+^2/(2(s+\tau))$. Multiply the upper bound for $\psi(z)$ by $1-f_v$, which dominates $1-D_v$. Taking the move expectation gives
$$
 \mathbf E_i (1-D_v)\psi(z)\le(1-d)\psi(s)
  +\psi'(s)\mathbf E_i f_v(s-z)_+
  -\mathbf E_i(1-f_v)\frac{(s-z)_+^2}{2(s+\tau)} .
$$
Divide by $b(1-d)$ and telescope over vertices and time. Initial potential is $O(L^2)P$, terminal potential is nonnegative, and when $s\ge\tau$ the missing $f_v$ part of $(s-z)_+^2/s$ is bounded by $f_v(s-z)_+$. This proves (8), including the loss of pages at jumps.

## The conditional page distribution

At each history give $v$ mass $h_v/b$ if $h_v\ge\tau$ and zero otherwise. Independently sample
$$
 k_x=\left\lfloor\frac{H-x}{1000 L^2}\right\rfloor
$$
marks with replacement through this page, each with law $\pi_e{\bf1}_{v\in S_e}/h_v$. Write $\int$ for integration against this joint finite measure on $v,\mathbf e$. Its mass is at most $2\sum_e\pi_e$ by (7). The next move is conditionally independent of these auxiliary draws given the history.

For a tuple $\mathbf e$ the conditional vertex law $\nu$ is proportional to $h_v^{1-k_x}$ on the eligible common pages. Its normalizing sum $Z$ gives tuple mass $(\prod_j\pi_{e_j}) Z/b$. Tuples with $Z<b\exp(-(H-x)/4)$ have combined mass at most $\exp(-(H-x)/4)$. On all other tuples
$$
 \max_v \nu_v\le\frac{\tau^{-k_x}\exp((H-x)/4)}b\le\exp(-H/(500L)).
$$
Let $F_{\mathbf e}(i)=\sum_v\nu_v f_v(i)$. It has move mean $d$. For these good tuples, a single discard contributes at most one atom, and on selecting $i$ we have $F_{\mathbf e}(i)\le\nu(N[i])$. By (3), **for each tuple separately**,
$$
 \Pr_i(F_{\mathbf e}(i)>u)\le d t^{-3}. \tag{9}
$$
The centers may differ from one tuple to the next. We average this estimate against tuple mass, with no union bound over tuples.

## Paying for simultaneous jumps

For brevity define $\mathcal E Y=\sum_* \mathbf E_i\int Y$. Set
$$
 g_e=1-\min(R_e,2),\qquad
 G_{\mathbf e}=\left(\frac1{k_x}\sum_{j=1}^{k_x} g_{e_j}\right)_+ .
$$
For fixed $v,i$, the unclipped conditional mean of $1-R_e$ is $1-h'_v/h_v$. Truncating $R_e$ only increases this, so Jensen gives
$(1-h'_v/h_v)_+\le\mathbb E[G_{\mathbf e}\mid v,i]$. Thus
$$
 A_*\le o(P)+\mathcal E(f_v G_{\mathbf e})
       =o(P)+\mathcal E(F_{\mathbf e}G_{\mathbf e}).
$$
The omitted vertices contribute at most $6H\tau n/B=o(P)$ since $n/B\le\exp(2L^2)$ for large $t$. The equality conditions on the tuple. Bad tuples cost at most $H\exp(-H/(400L))=o(P)$ by their mass and the move mean $d$. On good tuples (9) costs at most $2PHt^{-3}$. Here $G_{\mathbf e}\le1$.

Let $F_*$ equal $F_{\mathbf e}$ on good tuples with $F_{\mathbf e}\le u$ and zero elsewhere. **After** the preceding conditioning step we can use the following pointwise upper bound on the joint space:
$$
 G_{\mathbf e}\le
 \underbrace{(1-h'_v/h_v)_+}_{Y}
 +\underbrace{\sum_{e:v\in S_e}\pi_e(R_e-2)_+/h_v}_{Z_1}
 +\underbrace{\left|\frac1{k_x}\sum_j g_{e_j}
      -\sum_{e:v\in S_e}\pi_e g_e/h_v\right|}_{W}.
$$
This follows by adding and subtracting the conditional mean. The vertex in this inequality is the same latent vertex used to sample the tuple. No independence of $F_*$ from that vertex or the tuple is used.

The three terms have different budgets.

* By (8), $\mathcal E Y^2=I_1$. Since $\mathcal E F_*^2\le2uPH$, Cauchy gives $\mathcal E F_*Y\le O(\sqrt{uPH L^2(P+A_*)})$.
* Since $(z-2)_+\le2\Phi(z)$ and every mark has fewer than $2b$ live pages, $\mathcal E Z_1\le4I$. Therefore $\mathcal E F_*Z_1\le4uI$. This uses only a **first moment**, even if many edges jump through exactly the same pages.
* Conditional variance of the independent draws and $(1-\min(z,2))^2\le4\Phi(z)$ give $\mathcal E k_x W^2\le8 I$. Both scalar bounds follow by convexity, with $\Phi''(z)=1/z$ on $z>0$. On the other hand
$$
 \mathcal E(F_*^2/k_x)\le 2uP\sum_\ell d/k_x
 \le O(uP L^2\log L),
$$
since $1/k_x\le2000L^2/(H-x)$ and the left Riemann sum is bounded using $\log(H/(H-X))=\log(100L)$. Hence $\mathcal E F_*W\le O(P\sqrt{uH L^3\log L})$.

Put $a_*=A_*/P$. Combining these estimates yields
$$
 1-d\le a_*\le o(1)+
 O\left(\sqrt{uH L^2(1+a_*)}+uHL+\sqrt{uH L^3\log L}\right).
$$
Since $u=4e^{12}H/t$, (4) makes the last term at most an absolute constant times $\sqrt c$. Divide by $a_*\ge1/2$ to see that the right side after division is strictly below one for sufficiently small absolute $c$ and all large $t$. This contradiction proves (5). No restriction on posterior jump sizes was assumed.

## Feeding the bound back into Ramsey numbers

Let $V_j$ be the unrounded expression in (1) at $m=j$, $V_0=t$. Write
$$
 w_j=jL-(j+5)\log(jL),\quad s_j=4(j-100L^2)_+/(5L),\quad
 D_j=tV_{j-1}/V_j=w_j e^{s_j-s_{j-1}}.
$$
For all $1\le j\le m$, $1\le w_j\le jL$ for large $t$. Indeed $\log(jL)\le(1/2+o(1))L$ and $1+5/j\le1.5$ for $j\ge10$, with smaller indices immediate. Also $D_j\le w_j+0.82j$ since $s_j-s_{j-1}\le4/(5L)$.

By induction every $K_{i+2}$-free graph with $\alpha<t$ has order strictly less than $V_i$. The case $i=0$ is immediate. Use [theorem `ramsey_cubic_saving`](../../../off-diagonal/Discard/WideProduct.lean) for $1\le i\le t^{1/20}$, where the cubic hypothesis is satisfied. For larger $i$ set $U=V_{i-1}$ and $H=\log U$. We have
$$
 i(L-\log(iL))+0.99(i-1)\le H\le iL .
$$
Indeed $H=iL-\sum_{j<i}\log w_j-s_{i-1}$. Bound $\log w_j\le\log(jL)$, use $\sum_{j<i}\log(i/j)\ge i-1-\log i$ by integrating $\log x$ from 1 to $i$, and $s_{i-1}\le0.01(i-1)$. This proves the lower bound even with $\log L$ to spare. Thus $H\ge iL/3\ge t^{1/25}$, and (1)'s range implies (4).

In an avoiding graph the vertex links have order at most $U$, giving the degree bound. For $j\le i$ we have $D_j\le4H$, using $D_j\le j(L+0.82)$ and the lower bound on $H$. Each clique on $a$ vertices, for $a=2$ or $a=r$, has common neighborhood of order less than
$$
 V_{i-a}=U\prod_{j=i-a+1}^{i-1}\frac{D_j}{t}
 \le U(4H/t)^{a-1}.
$$
Here $r<i$ in all new rows. This supplies exactly the two caps used in (5). If $n<U$, then $n<V_i$ since $D_i<t$. Otherwise (5) yields
$$
 \alpha\ge\frac nU\frac{(1-1/(100L))H}{1+1/(10L)}
 \ge\frac nU(H-0.11i)\ge\frac{nD_i}{U}.
$$
The last inequality uses the lower bound on $H$, $D_i\le w_i+0.82i$, and $0.99-0.11-0.82>0$. Since $\alpha<t$, this gives $n<V_i$. Taking ceilings proves (1).

## Checks and scope

The finite diagnostic computes clique mass in both sampling orders and checks the two-mark version of the change of conditioning and the split estimate. recorded check `clique_crossing_1215` on 15 December 2026 exited 0. It checked 37 clique counts over 2,369 center tuples, including one test with the small-atom hypothesis of (2). The posterior checks used 736 active histories with positive crossing probability, 2,123 mark tuples and 4,116 next moves. The large-ratio tail and the retained contribution were both positive on 85 of those moves. These check local identities at small sizes with rational arithmetic. They do not verify the asymptotic proof or replace a kernel check.

The limiting term here is $uH L^3\log L$. Its logarithms come from the size of the mark list, the number of marks that can be sampled through a page while keeping its conditional law diffuse, and the sum over remaining times. Removing all of these losses would still require reexamining the triangle cost near $m=\sqrt t$.

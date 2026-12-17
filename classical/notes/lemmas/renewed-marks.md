# Repeated doublings of a common neighborhood

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


16 December 2026. Mathematical draft, outside Lean. Proof flow · [Previous proof](clique-crossing.md) · Finite checks.

## Bounds

Write $m=k-2$, $L=\log t$ and
$$
 w_i=iL-(i+5)\log(iL),\quad s_i=\frac{4(i-100L^2)_+}{5L},
 \qquad V_m=\frac{t^{m+1}e^{-s_m}}{\prod_{i=1}^m w_i}.
$$
There is an absolute $a>0$ such that, for sufficiently large $t$ and
$M=\lfloor a\sqrt{t/L^3}\rfloor$, we have
$$
 \boxed{R(m+2,t)\le\lceil V_m\rceil \qquad(0\le m\le M).} \tag{1}
$$
The [Lean product](../../../off-diagonal/Discard/HalfBound.lean) assumes
$m^2L^5\log L\le e^{-100}t$. This changes the scale of the cutoff by
$L\sqrt{\log L}$ up to absolute constants. Both cutoffs have polynomial
exponent $1/2$. We also obtain the [ideal comparison](#comparison-with-the-ideal-recurrence) in this larger range.

There is a weaker continuation. Write $D=2ML/5$ and put
$$
 W_m=V_m\quad(m\le M),\qquad W_m=V_M(t/D)^{m-M}\quad(m>M).
$$
Then $R(m+2,t)\le\lceil W_m\rceil$ for all $m$. This still saves an
exponential factor over the elementary binomial bound through
$m\le c\sqrt{t/L}$ for a sufficiently small absolute $c>0$.

For a book $B_{m,s}$ with $m$ vertices in its spine, $s=\lfloor t/\sqrt{2L}\rfloor$
pages and no restriction on edges between pages, the same proof gives
$$
 R(B_{m,s},K_t)\le\left\lceil (3/4+o(1)) W_m\right\rceil\qquad(m\ge2). \tag{2}
$$
The error in this multiplier is uniform in $m$. This application uses
the [fixed-spine draft](rounded-pages.md) and an individual page cap.
The pooled second moment variant is only established there for fixed $m$.

## The graph estimate

Let $U=e^H$, $t^{1/25}\le H$, $H^2 L\le c_0 t$, $r=\lceil L\rceil$,
$p=4H/t$, $B=Up^{r-1}$. Suppose $G$ has order $n\ge U$, mean degree
at most $U$, independence number at most $t$, and every $r$-clique has
at most $B$ common neighbors. For absolute $K$ sufficiently large and
$c_0$ sufficiently small, we claim
$$
 \alpha(G)\ge\frac{nX}{F},\qquad X=H-H^{1/4},\quad
 F=U(1+\eta),\quad \eta=K H^2/t . \tag{3}
$$
Choose $K$ first and take $Kc_0\le1/100$. This implies
$UX/F\ge H-0.02H/L$ for large $t$. The smaller error in (3) will also
be useful. The random-order independence bound gives $n\le t(U+1)$.

Use the finite deletion process of [the previous proof](clique-crossing.md#the-graph-estimate-and-the-stopping-rule).
The mesh size is $d=X/J_*$ for an integer $J_*$ large enough that $d\le e^{-10H}$.
At step $i$ put $x=id$ and $a_x=(1-d)^i$. Group the steps by
$$
 h/2<H-x\le h,\qquad h=H2^{-j},\quad j=0,1,\ldots
$$
using the time before the step. Each block has duration at most $h$.
Allow $\ell_j=\lceil r2^{-j/4}\rceil$ doublings in block $j$.
There are at most $L$ blocks for large $t$, and
$\sum_j\ell_j\le r/(1-2^{-1/4})+L<10r$.
Let $R_j=\sum_{i<j}\ell_i$. Within this block the reference size is
$$
 b=B a_x 2^{R_j}.
$$
For the end of a step use $b'=(1-d)b$ before changing blocks.

Partition the original vertices once into at most $3n/B$ sets of order at most
$\lfloor B\rfloor$. At the start of a block monitor the remaining portions
of these sets and the common neighborhoods of all currently live $r$-cliques.
Call the sets marks. Keep tracking their remaining vertices for that block,
including after roots disappear. If after any move a mark has size at least
$2^{\ell_j}b'$, record one such mark with fixed tie breaking and empty
that path. At a new block every mark starts with size at most $b$.
Indeed every clique still present was monitored in the preceding block,
and the new reference size includes all its allowed doublings.

Before each move the order is at most $3\cdot 2^{10r}na_x\le t^{10}na_x$,
and all live $r$-cliques have at most $2^{10r}Ba_x$ common neighbors.
Throughout the block $\log b\ge H-x-O(L^2)-O(Hd)\ge0.4h$.
This uses $h\ge H^{1/4}$, which dominates every fixed power of $L$.
At block entry the log of the number of marks is $O(rh)$, since the
current order is at most $\exp(h+O(L))$ and $n/B\le\exp(2rL)$.
All bounds are uniform in the history at entry.

Let $N$ and $M_2$ be expected surviving order and twice expected edge count,
including the paths already emptied. Put
$$
 q=FN/n,\qquad J=((N/n)^2-M_2/(nF))/a_x^2 .
$$
Stop the entire law at the first time $J<\eta/4$ or at $X$. Until then,
select each live vertex $v$ with probability $d/q$ and delete its closed
neighborhood, or discard $v$ alone with probability $d(q-d_v)_+/q$,
where $d_v$ is its current degree. The choices are mutually exclusive,
with remaining probability assigned to idling. Every live vertex disappears
with probability at least $d$ before cleanup. Hence $N\le na_x$ and
$$
 Fa_x/t\le Fa_x\sqrt\eta/2\le q\le Fa_x.
$$
The mesh therefore gives valid probabilities. Expected selections per step
are $dn/F$ across all paths. They form an independent set.

## A common estimate for triangles and deletion

Put $u=e^{30}p$. For every probability law $\nu$ on the live vertices
with largest atom at most $e^{-h/10}$,
$$
 |\{i:\nu(N[i])>u\}|<qt^{-6}. \tag{4}
$$
Apply [the weighted clique test, equation (2)](clique-crossing.md#a-weighted-clique-test)
to these centers with open-neighborhood threshold $z=u/2$,
$l=\lceil L^3\rceil$ and $M_0=\binom{t+r-1}{r-1}$.
The atom condition $2M_0^2\max_v\nu_v\le z^l$ holds since
$h\gg L^4$. If there were at least $qt^{-6}$ centers, the ratio
$$
 \frac{2^{10r}Ba_x}{qt^{-6}z^r}\le
 t^7p^{-1}2^{10r}(2e^{-30})^r\le e^{-5L}
$$
raised to $l$ would have to be at least $1/(2^{r+1}M_0^r)=\exp(-O(L^3))$,
a contradiction.

When $d_v\ge q/t^2$, the uniform law on $N(v)$ satisfies the atom condition
since $\log q\ge h/2-O(L)$. By (4) the ordered edge count in $N(v)$ is
at most $u d_v^2+qt^{-6}d_v\le2u d_v^2$. Smaller degrees contribute at
most $q^2t^{-4}$ each. Thus for expected ordered triangles $T$ and
$S=\mathbb E\sum_v(d_v-q)_+^2$ we have
$$
 T\le4u(S+q^2N)+t^{-4}q^2N .
$$
Keep the positive square from [the order and edge updates](clique-crossing.md#the-graph-estimate-and-the-stopping-rule).
Before cleanup they give
$$
 J'\ge\frac{(1-2d)J+d(2S/q-2N-T/q)/(nFa_x^2)}{(1-d)^2}.
$$
Indeed $2q(N'-N)-(M_2'-M_2)=-2d(qN-M_2)+d(2S/q-2N-T/q)$.
The $S$ term absorbs the high degrees. Since $qN\le nFa_x^2$ and
$J\le1$, the total downward drift is at most
$O(Hd+He^{-H^{1/4}}+Hu+Ht^{-4})\le\eta/4$ for large enough $K$.
Emptying paths costs at most $2t^{11}$ times the total crossing probability,
by the order bound before cleanup and the mean bound $N'\le na_{x+d}$.
As $J_0\ge\eta/(1+\eta)$, a crossing probability below $t^{-30}$
in each block will prove (3).

## Paying for all doublings with one label

Fix a block, abbreviate $\ell=\ell_j$, and assume its unconditional
crossing probability is $P\ge t^{-30}$. Use the recorded mark as the
label and null in the absence of a crossing **in this block**. Condition
on the entry history, using the list of marks there. Write $\pi_e$ and
$\pi'_e$ for non-null label probabilities before and after the move, and
$R_e=\pi'_e/\pi_e$ (one at zero prior). Write $\mathbf E_i$ for conditional
move expectation and $\sum_*$ for summation over steps with expectation
over active histories in this block. At any step the expected active
non-null mass is at most $P$. Telescoping entropy with $\Phi(z)=z\log z-z+1$
gives
$$
 I=\sum_*\mathbf E_i\sum_e\pi_e\Phi(R_e)\le O(Prh).
$$
Indeed the conditional entropy at entry for conditional crossing probability
$y$ is at most $y(1+\log(1/y)+O(rh))$. Average by concavity and omit
the nonnegative null contribution. Thus the random list at entry costs
only the logarithm of its current size.

Start each mark with weight $\lambda_e=1$. After a move let $s'_e$ be
its remaining size before cleanup. If $\lambda_e s'_e\ge2b'$, halve
$\lambda_e$, including on a terminal move. One halving suffices since
sizes never grow and $d<1/2$. At all pre-move times
$\lambda_e s_e<2b$. No mark can undergo more than $\ell$ halvings,
since before the move $s_e<2^\ell b$. A recorded mark must undergo
exactly $\ell$ halvings by its terminal move.

For each live vertex define
$$
 h_v=\sum_{e:v\in S_e}\lambda_e\pi_e,\quad
 h'_v=\sum_{e:v\in S_e}\lambda_e\pi'_e,\qquad
 f_v=D_v d/\mathbf E_i D_v ,
$$
where $S_e$ is the current mark, $D_v$ indicates removal by the move
before cleanup, and both sums use the **old weights**, even on deleted
vertices. Then $0\le f_v\le D_v$, $\mathbf E_i f_v=d$ and
$\mathbf E_i h'_v=h_v$. Set
$$
 A=\sum_*\frac1b\sum_v\mathbf E_i f_v(h_v-h'_v)_+ .
$$
The linear potential $\sum_v h_v/b$ starts at most $P$ in expectation.
Before halvings its expected increase is at most the step contribution
to $A/(1-d)$, by $1-D_v\le1-f_v$. Each halving decreases the potential
by $\lambda_e s'_e\pi'_e/(2b')\ge\pi'_e$. For each move the halving event
is measurable after that move. By conditional expectation the sum of
these posterior credits has expectation equal to the expected number
of halvings of the eventual label, namely $\ell P$. For the terminal
potential retain the state after halvings and before cleanup. A recorded
mark still has weighted size at least $b'$, so terminal expectation is
at least $P$. Consequently
$$
 A\ge(1-d)\ell P,\qquad \frac1b\sum_v h_v\le2\sum_e\pi_e
 \quad\text{before each move}. \tag{5}
$$

Put $\tau=e^{-20rL}$. As in [the page estimate](clique-crossing.md#information-at-a-page),
$$
 I_1=\sum_*\frac1b\sum_{v:h_v\ge\tau}
 \mathbf E_i\frac{(h_v-h'_v)_+^2}{h_v}\le O(rL)(P+A). \tag{6}
$$
For detail, use $\psi(0)=0$, $\psi'(s)=1+\log((1+\tau)/(s+\tau))$.
The tangent at $s$ exceeds $\psi(z)$ by at least
$(s-z)_+^2/(2(s+\tau))$. Multiply by $1-f_v$ and take expectations
at $s=h_v,z=h'_v$. Compared to $(1-d)\psi(s)$ the linear excess is
at most $\psi'(s)\mathbf E_i f_v(s-z)_+$. Divide by $b'$ and telescope.
Halvings only decrease this increasing potential and the initial expectation
is $O(rL)P$. For $s\ge\tau$ the omitted $f_v$ fraction of the square
divided by $s$ is bounded by $f_v(s-z)_+$. This gives (6).

## Resampling in one block

Give each page with $h_v\ge\tau$ mass $h_v/b$ and sample
$k_*=\lfloor h/(1000rL)\rfloor$ marks independently through it with
probabilities $\lambda_e\pi_e/h_v$ for the marks containing it.
The move is independent of these draws given the history. For a tuple
$\mathbf e$ its conditional page law $\nu$ is proportional to $h_v^{1-k_*}$
on eligible common pages. If $Z$ is the normalizing sum, tuple mass is
$Z\prod_j(\lambda_{e_j}\pi_{e_j})/b$. Tuples with $Z<b e^{-h/10}$
have total mass at most $e^{-h/10}$. All others satisfy
$$
 \max_v\nu_v\le\tau^{-k_*}e^{h/10}/b\le e^{-h/10}.
$$
Write $F_{\mathbf e}=\sum_v\nu_v f_v$. Its move mean is $d$. On these
good tuples (4) gives $\Pr_i(F_{\mathbf e}>u)\le dt^{-6}$, since single
discards hit at most one atom. Keep $F_*=F_{\mathbf e}$ on good tuples
with $F_{\mathbf e}\le u$, zero elsewhere.

Write $\mathcal E$ for $\sum_*\mathbf E_i$ with integration against the
page and tuple measure. Put $g_e=1-\min(R_e,2)$ and let $G$ be the
positive part of its sample mean. By Jensen at fixed page and move,
then conditioning on the tuple,
$$
 A\le o(P)+\mathcal E(f_v G)
   =o(P)+\mathcal E(F_{\mathbf e}G)
   \le o(P)+\mathcal E(F_*G).
$$
The omitted pages cost at most $h\tau t^{10} n/B$, bad tuples at most
$h e^{-h/10}$ by the move mean, and exceptional moves at most
$2Pht^{-6}$. All are $o(P)$ uniformly. We also have
$\mathcal E F_*^2\le2uPh$.

On the same joint space $G$ is bounded by the sum of three terms.

* $(1-h'_v/h_v)_+$ has second moment $I_1$.
* The conditional mean through $v$ of $(R_e-2)_+$ has integral at most
  $4I$, by $(z-2)_+\le2\Phi(z)$ and $\lambda_e s_e/b\le2$.
* The absolute difference between the sample mean and its conditional
  mean given $v$ and the move has second moment at most $8I/k_*$,
  by independent draws, $g_e^2\le4\Phi(R_e)$ and the same size bound.

Cauchy on the first and third terms and $F_*\le u$ on the second give,
with $z=A/P$,
$$
 \ell/2\le z\le o(1)+O\left(
 \sqrt{ph\,rL(1+z)}+prh+r\sqrt{phL}\right). \tag{7}
$$
Since $\ell\ge r(h/H)^{1/4}$, dividing by $z$ bounds the right side
by $o(1)+O(\sqrt{pHL}+pH)$. This is below one for sufficiently small
$c_0$. This contradiction completes (3). The block restart removes
the sum of inverse remaining times, and the $\ell$ credits remove
two powers of $L$ from the squared error condition.

## The product and the book multiplier

For ordinary cliques take $\theta=1$ and use
[the cubic product](../../../off-diagonal/Discard/WideProduct.lean) through
$i=4$ (the zero row is trivial). For books choose one
$\theta=\theta(t)\in[3/4,1]$ tending to $3/4$ so that the avoiding
orders at $i=2,3,4$ are strictly below $\theta V_i$. This is possible
by [the fixed-spine bound](rounded-pages.md), since $V_i\sim t^{i+1}/(i!L^i)$
for each of these three indices. In either problem the link of a clique
of size $j$ in row $i$ avoids the target of row $i-j$ whenever that
row is used. In the book case add the roots back to the spine, keeping
the pages unchanged.

We prove the strict order bound $\theta V_i$ through $M$ by induction.
For $5\le i\le M$ put $U=\theta V_{i-1}$, $H=\log U$ and
$D_j=tV_{j-1}/V_j=w_j e^{s_j-s_{j-1}}$. For large $t$,
$1\le w_j\le D_j\le w_j+0.82j$ for $1\le j\le M$, since
$\log(ML)\le(1/2+o(1))L$ and $s_j-s_{j-1}\le0.8/L$.
Moreover
$$
 i(L-\log(iL))+0.99(i-1)+\log L+\log\theta
 \le H\le iL .
$$
Indeed in $H=iL-\sum_{j<i}\log w_j-s_{i-1}+\log\theta$ use
$\sum_{j<i}\log(i/j)\ge i-1-\log i$ and $s_{i-1}\le0.01(i-1)$.
Vertex links give maximum degree at most $U$ and clique links of rank
$j$ have order at most $U\prod_{v=i-j+1}^{i-1}(D_v/t)$.

For $i\le t^{1/20}$ use [the two-hit independence theorem](../../../off-diagonal/Discard/HitBound.lean).
Here $3L\le2H$, $12\log H\le L$ and $\log H\ge5000$ eventually.
The edge cap is at most $UH/t$ since $D_{i-1}\le H$, using
$(i-1)\log(i/(i-1))\le1$ in the displayed lower bound.
It follows that
$$
 \alpha\ge(n/U)(H-5\log H-1010)\ge(n/U)D_i .
$$
For the last inequality use $\log H\le\log(iL)$ and
$0.99(i-1)+\log L+\log\theta-1010\ge0.82i$ eventually.

For $i>t^{1/20}$, $r\le i-2$, $H\ge iL/3\ge t^{1/25}$ and
$H^2L\le a^2 t$. Choose $a^2\le c_0$. All earlier divisors are at
most $4H$, so rank $r$ supplies the cap $B$ in (3). If $n<U$ the
row is immediate. Otherwise (3) gives
$$
 \alpha\ge(n/U)(H-0.02i)\ge(n/U)D_i .
$$
In each case $\alpha<t$ implies $n<\theta V_i$. This proves (1)
and the first part of (2).

## Holding the divisor fixed

For $i>M$, use $U=\theta W_{i-1}$, $H_*=0.45ML$, $U_*=\exp H_*$,
$p_*=4H_*/t$. Then $U\ge U_*$ by the product lower bound on log order.
All earlier divisors are at most $4H_*$. Thus the maximum degree is at
most $U$ and the rank-$r$ cap is at most $Up_*^{r-1}$. If $n<2U$ the
claim $n<tU/D$ is immediate.

Otherwise retain vertices independently with probability
$\rho=0.98U_*/U$. With positive probability the resulting order is at
least $0.97nU_*/U$, the maximum degree at most $U_*$, and every remaining
$r$-clique has at most $U_*p_*^{r-1}$ common neighbors. Indeed the
lower tail for the order is $\exp(-\Omega(n\rho))$ by the binomial
Chernoff bound. Conditional on retaining a particular root or set of
clique roots, its neighbors are sampled independently with their original
probability. The union bounds for the two upper tails are at most
$$
 n\rho\,e^{-\Omega(U_*)}+
 (n\rho)^r e^{-\Omega(U_*p_*^{r-1})}=o(1).
$$
Here $n\rho\le2tU_*$ by random-order independence and
$\log(U_*p_*^{r-1})\ge H_*-O(L^2)$. Counting only retained roots
makes the estimate uniform in the original order.

Apply (3) to this induced subgraph, whose order exceeds $U_*$. It gives
$\alpha(G)\ge0.97(n/U)(1-0.02/L)H_*\ge nD/U$. This completes the induction.

For comparison, $D_j\ge0.4jL$ through $M$ for large $t$. Thus for
$m\ge M$ the product of divisors is at least $D^m M!/M^M\ge D^m e^{-M}$.
Since $\binom{t+m}{m+1}\ge t^{m+1}/(m+1)!$, we have
$$
 \frac{W_m}{\binom{t+m}{m+1}}
 \le(m+1)e^M(m/D)^m .
$$
In particular the ratio is at most $e^{-m}$ eventually for $M\le m\le D/10$.
At $m\asymp\sqrt t/L^{1/2+\epsilon}$ with $0<\epsilon<1$, the log saving
is at least $(\epsilon-o(1))m\log L$. For $1\le m\le M$ the analogous
ratio is at most $(m+1)(0.4L)^{-m}$. Rounding is negligible in these
comparisons. There is no assertion of a useful improvement from this
continuation at $m\asymp\sqrt t$.

## Comparison with the ideal recurrence

Let $b_0=L$, $b_i=b_{i-1}+L-\log b_{i-1}$. For an absolute constant $C$,
the ordinary clique bound through $M$ also satisfies
$$
 R(m+2,t)\le\left\lceil\exp\left(b_m+102400L+C m^3L^2/t\right)\right\rceil .
$$
Take $C\ge1280000$. Up to $i\le t^{2/5}$ use the capped error in
[the adaptive Lean theorem](../../../off-diagonal/Discard/AdaptiveBound.lean).
For larger $i$ use $U=\exp(b_{i-1}+102400L+C(i-1)^3L^2/t)$.
By induction $(j+1)(L-\log((j+1)L))\le b_j\le(j+1)L$ through $M$.
Thus $0.45iL\le H=\log U\le2iL$ eventually and $H^2L\le4a^2t$.
Choose $4a^2\le c_0$. All preceding divisors for this envelope are at
most $iL\le4H$, supplying the rank-$r$ cap.
The required divisor equals $b_{i-1}\exp(-\Delta)$ where
$\Delta=C(i^3-(i-1)^3)L^2/t\ge Ci^2L^2/t$.
Since $H^{1/4}\le H^3/t$ in these rows,
$$
 UX/F\ge H\exp(-(K+2)H^2/t)\ge b_{i-1}\exp(-\Delta)
$$
for $C\ge4(K+2)$. This closes the induction. The argument extends the
range of the cubic error estimate. It does not extend the separate
polynomial-factor comparison at exponents below $4/9$.

## Normalization and checks

The ordinary factorial normalization $t^{m+1}/(m!L^m)$ still has a
$1+o(1)$ product multiplier for $m=o(L/\log L)$. At
$m\sim\gamma L/\log L$ with fixed $\gamma>0$ the multiplier tends to
$e^{2\gamma}$. Indeed the first-order log correction is
$\sum_{i\le m}(1+5/i)\log(iL)/L=2\gamma+o(1)$, and the sum of
squared corrections is $o(1)$. Hence the book multiplier relative to
this normalization is strictly below one for $\gamma<\tfrac12\log(4/3)$.
The book estimate does not give a smaller ordinary clique coefficient.

The diagnostic checks
the signed drift identity, conditional posterior credits at each state,
the lower bound in (5), and the weighted two-draw conditioning formulas.
The first run used floating-point division for two terms in a rational
identity. With a rational target degree, job
**renewmarks1216b** exited 0 on 16 December 2026. Four small graphs
with two and three doublings gave 18,814 drift checks, 2,876 terminal
crossing states, 13,704 active posterior histories, 1,013 with unequal
weights on positive-probability labels, 42,887 tuples and 54,650 moves.
These are local arithmetic checks. The asymptotic estimates and the
induction above remain mathematical arguments awaiting review.

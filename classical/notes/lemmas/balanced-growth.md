# Simultaneous growth on a sparse cut

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Research draft, 14 December 2026. The necessity argument
finds a pair of vertex sets in a triangle-free graph if the rare
pair count attains its upper exponent. Here we prove the converse.

Let $a=\alpha(G)\to\infty$, $L=\log a$, $M=aL$, $p=L/a$ and
$h(s)=s-s^2/2$. The following conditions are equivalent along
a sequence.

* There are disjoint $A,B$ of sizes $a^{2-o(1)}$ with internal
  directed densities $(2+o(1))p$ each and cross density $o(p)$.
* For some fixed $t<s<\min(2t,1)$ and ranks $k/a\to t$,
  $\ell/a\to s$, the log count divided by $M$ of ordered pairs
  of independent $k$-sets whose union contains an independent
  $\ell$-set tends to $h(s)+h(2t-s)$.
* This count conclusion holds for **all** such fixed fractions
  and ranks.

We prove the first implies the last. The other substantive implication
is the conditioned erasure argument. No
assumption on the order beyond the two specified sets is used.

## A growth lemma with several classes

Let a triangle-free graph $J$ have independence at most $qa$,
$q>0$ fixed, and be partitioned into a fixed number $m$ of
classes of orders $n_i=a^{2-o(1)}$.
Write $D_{ij}=e^\to(V_i,V_j)/(p n_i n_j)$ with both orientations
for internal edges. Let $w$ be a fixed strictly positive probability
vector on the classes. Suppose initially $Z=w^TDw=1/q+o(1)$.
For each $0<T<q$ there are at least
$$
\exp\big[(T-T^2/(2q)-o(1))M\big] \tag{1}
$$
independent sets of size $\lfloor Ta\rfloor$ with
$(w_iT+o(1))a$ points in each class (for tolerances tending to
zero sufficiently slowly).

At each step choose a class according to $w$, choose a uniform
survivor in it and delete its closed neighborhood. Recompute all
quantities on survivors. After $j$ steps put $r=q-j/a$,
$y_i=\log(n_i/a)/L$, $\delta_i=y_i-r/q$,
$\bar\delta=\sum w_i\delta_i$, $E=\sum w_i\delta_i^2$.
Stop upon $Z\ge 2/q$ or $\max|\delta_i|\ge (q-T)/(2q)$
or after $\lfloor Ta\rfloor$ steps. Through the stopping step
all classes have order at least $a^{1+\epsilon}$ for some fixed
$\epsilon>0$, since $\Delta(J)\le qa$ and each deleted fraction
before stopping is $O(a^{-\epsilon})$ after reducing $\epsilon$
if necessary. Entries of $D$ stay bounded, including at the stop,
as counts only decrease and class sizes change by a vanishing
fraction.

### Density and drift

At each state the independence cap is $ra$ since every survivor
misses all selected vertices. By the
[class inequality (6)](residual-contacts.md#an-independence-bound-for-several-order-scales),
for all bounded nonnegative vectors $v$,
$$
 v^TDv\ge (v\cdot\sqrt y)^2/r-o(1)
$$
uniformly. Write $K=D-\sqrt y\sqrt y^{\,T}/r$, where the square
root is entrywise. Then $w^TKw\ge-o(1)$ and
$\|Kw\|^2\le C w^TKw+o(1)$ for a constant $C$. Indeed test at
$v=w-cKw$ with fixed $c>0$ sufficiently small for positivity
and $c\|K\|\le1$. Expanding at $y_i=r/q$ now gives
$$
 w^TKw=Z-1/q-\bar\delta/r+O(E),\qquad
 \|Dw-\mathbf1/q\|^2\le C'(w^TKw+E)+o(1).
$$
Consequently for a sufficiently large fixed $K_0$ the quantity
$$
 \Psi=Z-1/q-\bar\delta/r+K_0 E
$$
controls $E+\|Dw-\mathbf1/q\|^2$ from above up to a fixed factor
and a uniform $o(1)$ error. In particular $\Psi\ge-o(1)$.

Let $\Delta$ denote a one-step increment in this paragraph.
Conditionally before stopping,
$$
\mathbb E\Delta Z\le o(1/a),\quad
\mathbb E\Delta\delta_i=(1/q-(Dw)_i)/a+o(1/a),\quad
\mathbb E(\Delta\delta_i)^2=o(1/a). \tag{2}
$$
For details, give vertex $u$ in class $i$ weight $z_u=w_i/n_i$
and write $d_u=\sum_{v\sim u}z_v$. If $B_i$ is the deleted
fraction in class $i$, then
$\mathbb E B_i=\bar d_i+w_i/n_i$ where
$\bar d_i=p(Dw)_i$ is the class average of $d_u$.
Use $\log(1-B_i)=-B_i+O(B_i^2)$ and
$\max B_i=O(a^{-\epsilon})$ for the last two estimates.
The directed edge weight $pZ$ loses in expectation at least
$2\sum_u z_ud_u^2$ before redistribution, since each selected
vertex has an independent open neighborhood. Redistribution
multiplies a surviving edge weight by at most
$1+(1+O(a^{-\epsilon}))(B_i+B_j)$ for its two classes.
Thus its total expected increase is at most
$2(1+O(a^{-\epsilon}))\sum_i w_i\bar d_i(\bar d_i+w_i/n_i)$.
Jensen within classes cancels the main terms. After division by
$p$ the error is $O(a^{-\epsilon}p+a^{-1-\epsilon})=o(1/a)$.

By (2), the drift of $E$ is bounded above by
$C(E+\|Dw-\mathbf1/q\|^2)/a+o(1/a)$. The drift of
$-\bar\delta/r$ is
$(Z-1/q-\bar\delta/r)/(ar)+o(1/a)$ by using
$r'=r-1/a$. Hence
$$
 \mathbb E[\Psi'\mid\text{state}]
 \le(1+C/a)\Psi+o(1/a).
$$
Freeze the whole state including the clock after stopping.
The bound continues to hold since $\Psi\ge-o(1)$.
Initially $\Psi=o(1)$, so iteration gives final expectation
$o(1)$. A premature stop has $\Psi$ bounded away from zero,
by either the deviation or the density test (use
$Z=w^T Dw$). Thus premature stopping has probability $o(1)$.
Repeating with any smaller fixed deviation threshold shows that
uniformly through the path $y_i=1-j/(qa)+o(1)$ in probability.

### Counting the paths

The number of selections of each class concentrates by the
independent class draws. Successful ordered paths satisfying the
order estimates and class proportions have total probability
$1-o(1)$ with slowly vanishing tolerances. Each such path has
probability at most
$$
\prod_{j<\lfloor Ta\rfloor}a^{-2+j/(qa)+o(1)}
=\exp[(-2T+T^2/(2q)+o(1))M].
$$
Dividing the resulting path count by $\lfloor Ta\rfloor!$
proves (1).

## Growing four independent sets together

Build $J$ with two labeled copies $A_1,A_2$ of $A$ and
two labeled copies $B_1,B_2$ of $B$. Keep the original edges
inside each copy and put all original cross edges between
each $A_i,B_j$. There are no edges between different copies
on the same side. The projection to $G$ preserves edges, so
$J$ is triangle-free. Each $A_i\cup B_i$ is a copy of $G[A\cup B]$,
giving $\alpha(J)\le2a$. With uniform class probabilities,
$Z=(4\cdot2+o(1))/16=1/2+o(1)$.

Fix $s<s_0<1$ and apply (1) with $q=2$, $T=2s_0$.
Return to $G$ and denote the chosen subsets by $X_1,X_2,Y_1,Y_2$
in the four respective classes. There are at least rate
$2h(s_0)$ choices with each size $(s_0/2+o(1))a$.
Fix a largest size class, losing only polynomial multiplicity.
The first and second diagonal unions $W_i=X_i\cup Y_i$ are each
independent, and each can be split back into its two parts by
membership in $A,B$. Under the uniform law on these choices,
$$
 H(W_1)/M\to h(s_0),\qquad
 H(W_2\mid W_1)/M\to h(s_0)
$$
by the universal coefficient upper bound on each diagonal.

Put $u=2t-s\in(0,s)$. Erase $W_2$ uniformly down to
$\lfloor u_0a\rfloor$ vertices with $u<u_0<s_0$. Its conditional
entropy given $W_1$ is $(h(u_0)+o(1))M$ by
[conditioned prefix entropy](conditioned-erasure.md#statement).
The two retained parts have sizes $(u_0/2+o(1))a$ with high
probability by hypergeometric concentration. Restricting to this
event costs $o(M)$ entropy since the total log support is $O(M)$.
Thus the number of choices for $W_1$ and the retained diagonal
is at least rate $h(s_0)+h(u_0)$.

Trim $X_1,Y_1$ to $\lfloor\ell/2\rfloor,\lceil\ell/2\rceil$ and
the retained $Y_2,X_2$ to $k-\lfloor\ell/2\rfloor,k-\lceil\ell/2\rceil$,
respectively. All ranks fit for large $a$. The two samples
$X_1\cup Y_2$ and $Y_1\cup X_2$ are independent, and their union
contains $X_1\cup Y_1$ of size $\ell$. Each output recovers all
four trimmed parts by side membership. The extra vertices cost
at most $O(s_0-s+u_0-u)+o(1)$ in rate since $|G|\le a(a+1)$.
Let $s_0\downarrow s$, $u_0\downarrow u$. This proves the lower
rate $h(s)+h(u)$, matching the upper bound.

## Size restriction at Ramsey order

The variable-rate contact integral
strengthens the bounds below to $0.241$ individually and
$0.437$ together, both strict in the limit.

Suppose also $n=|G|\sim a^2/L$. For any sets $A,B$ in the first
condition, write $\alpha_0,\beta_0$ for limiting fractions of the
whole graph along a subsequence, ordered with $\alpha_0\ge\beta_0$.
Then
$$
\boxed{\alpha_0\le 1/4,\qquad \alpha_0+\beta_0<0.48.} \tag{3}
$$
Thus even the equalities of the pair count cannot be explained
by such a cut spanning half of a graph at the Ramsey threshold.

For a uniform root $v\in A$ put $I=N(v)$, $I_A=I\cap A$ and
$I_*=I\setminus A$. These form one independent neighborhood.
Assume $\alpha_0>0$ since otherwise there is nothing to show.
Then $\mathbb E|I_A|/a\to2\alpha_0$ by the internal density and
$\mathbb E |I|/a\to1$ by the degree ceiling and the average
degree bound on $G$.

Use the contact inequality [(7)](residual-contacts.md#the-contact-inequality)
in $B$ with parameter $K$ on $I_A$ and $z$ on $I_*$, both fixed
and nonnegative. Namely put $C_D(y)=|N(y)\cap I_D|/L$ for
$D=A,*$. For uniform $y\in B$ independent of $v$ it gives
$$
\mathbb E_{v,y}\sqrt{(1-KC_A(y)-zC_*(y))_+}
\le \sqrt{2\big(2\alpha_0 e^{-K}+(1-2\alpha_0)e^{-z}\big)}+o(1).
\tag{4}
$$
Indeed sample each contact independently with probability
$1-e^{-K}$ or $1-e^{-z}$ respectively. A vertex outside $I$
survives with probability $a^{-KC_A-zC_*}$ and the endpoint
events of every edge remain independent. The same grouping,
thinning and class inequality as in (7) apply with the combined
exponent, and the cap is $a$ minus the sampled size. The
$O(a)$ points of $I$ cost $o(1)$ in the normalized mean.
Average the resulting square-root inequality over roots using
Jensen. The pointwise error is uniform by subsequences.

The mean of $C_A$ is at most
$a e(A,B)/(|A||B|L)=o(1)$ by summing through the middle vertex.
For fixed $K$ we may drop $KC_A$ on the left of (4) with error
at most $\sqrt{K\mathbb E C_A}$. First let $a\to\infty$, then
$K\to\infty$. With $z=0$ this gives $1\le\sqrt{2(1-2\alpha_0)}$,
proving the first claim even for $\beta_0=0$.

For the second claim assume $\alpha_0+\beta_0\ge0.48$, so both
fractions are positive. Define
$f_A(w)=d_A(w)/(p|A|)$, $f_B(w)=d_B(w)/(p|B|)$.
Both are bounded, their means over the graph tend to one, and
$f_A+f_B=2+o(1)$ in mean square. To verify this last fact, the
mixture with half its mass uniform on each part has normalized
quadratic density $1+o(1)$. For every set $D$ of positive
limiting fraction its normalized cross density into $D$ is at
least $1-o(1)$. Indeed mix in a small fixed weight of the
uniform law on $D$ and use the class inequality with all
order exponents one. Partition into membership classes, discarding
cells of order $o(n)$ at cost $o(1)$ by bounded weights of size
$O(1/n)$ and $\Delta\le a$. The quadratic density is at least
$1-o(1)$ and the density of $D$ is bounded, so the right derivative
at zero in the limit is nonnegative. This excludes a fixed deficit
in $(f_A+f_B)/2$ on a positive fraction. The mean and boundedness
give the claim.

The product $f_A f_B$ has negligible average contribution from
$A\cup B$ by the cross density and boundedness. Outside, use
$f_A f_B\le (f_A+f_B)^2/4$. Counting common neighbors therefore gives
$$
\mathbb E C_*\le\frac{p^2}{L}\sum_w f_A(w)f_B(w)
\le 1-\alpha_0-\beta_0+o(1)\le0.52+o(1).
$$
Integrate (4) over $0\le z\le1$, using bounded convergence for
the upper limit (or upper sums, since the left side decreases).
For $c\ge0$,
$\int_0^1\sqrt{(1-zc)_+}\,dz\ge1-3c/8$.
On $[0,1]$ use the chord between its endpoint values 1 and $2/3$.
For $c\ge1$ the integral is $2/(3c)$ and its tangent at $4/3$
is $1-3c/8$. Sending $K\to\infty$ now forces
$$
0.805=1-3(0.52)/8
\le 2(1-e^{-1/2})\sqrt{2(1-2\alpha_0)}
\le 2(1-e^{-1/2})\sqrt{1.04}<0.803,
$$
a contradiction. The last comparison also follows from the
alternating Taylor sum through degree five for $e^{-1/2}$ and
$\sqrt{1.04}<1.02$.

## What stays open

The equivalence identifies precisely the graphs that attain
the pair exponent along a sequence. It leaves room for
$|A|,|B|=o(|G|)$ even when $|G|\sim a^2/\log a$.
The two-set argument by itself needs a lower probability for
successful pairs that exceeds the ceiling at candidate orders.
Proving that the ceiling is unattained would sharpen the upper
bound on that probability, but would not supply the lower bound.

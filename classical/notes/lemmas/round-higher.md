# Transferring the triangle-free additive constant to higher fixed rows

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Signed book comparison](book-signed.md) · [Two surviving pages](terminal-books.md) · [Contact uniformity](uniform-links.md)

**Mathematical draft outside Lean.** In each fixed step $k\ge5$ the
unspecified loss $C_{k-2}$ in the denominator of the
[earlier recursion](book-signed.md#consequence-for-the-fixed-clique-rows)
can be replaced by the same explicit constant $C_{\rm S}<.85$ up
to $o_k(1)$. There is no strict saving in the leading coefficient here.

Write $L=\log t$ and $s_j=t^{j+1}/(j!L^j)$. Fix $m=k-2\ge3$.
For **any** preceding upper bound $R(k-1,t)\le D$ satisfying
$D\sim s_{m-1}$, the claim is
$$
 \boxed{\displaystyle R(k,t)\le
             \frac{tD}{\log D-C_{\rm S}-o_m(1)}.}             \tag{1}
$$
In particular if the preceding ceiling has relative correction
$(a_{m-1}\log L+b_{m-1}+o(1))/L$ above $s_{m-1}$, the next ceiling
can use
$$
 a_m=a_{m-1}+(m-1)/m,\qquad
 b_m=b_{m-1}+\frac{\log((m-1)!)+C_{\rm S}}m .
$$
An unspecified additive input at the first row remains unspecified
after this calculation. The gain is the explicit cost of each
higher step, including when the preceding Ramsey number itself
approaches its factorial ceiling.

## Proof flow

1. Transfer the triangle-free bound to any graph for which the sum
   of squared edge codegrees is $o(nU^2)$ at mean degree ceiling $U$.
   Lower the early degree floor a little, then give the late triangle
   cover a growing multiplier. Stop with a large fixed remaining
   reward, so that the graph can be made triangle-free cheaply.
2. In a hypothetical counterexample to (1), near equality and contact
   uniformity rule out a linear-in-$t$ group of near copies at **any**
   vertex. Combine this with the population estimate for near copies.
3. Thin the initial graph using the existing common-neighborhood tests.
   The two-page survival calculation now gives little-oh in step 1.
   Apply it and add back the selected independent vertices.

## Triangle-free input

Use [Shearer's degree-sequence bound](https://research.ibm.com/publications/a-note-on-the-independence-number-of-triangle-free-graphs-ii)
with $f(0)=1$ and
$$
 f(j)=\frac{1+(j^2-j)f(j-1)}{j^2+1},\qquad
 C_{\rm S}=\sum_{j\ge1}f(j)/j-\gamma ,
$$
where $\gamma$ is Euler's constant. Write $z_j=j f(j)$.
Then $z_j-z_{j-1}=(1-f(j))/j$ and $0<z_j\le\mathcal H_j$,
the harmonic sum. Thus $z_j=\log j-C_{\rm S}+o(1)$.
For the numerical bound, direct substitution gives $1.84<z_{10}<1.85$.
For $j>10$ use $z_j\le1.85+\log(j/10)$. The tail of the series
is at most $\int_{10}^\infty(1.85+\log(x/10))x^{-2}dx=.285$.
Since $\mathcal H_{10}-\gamma\le\log 11$, we have
$C_{\rm S}\le\log 11-1.84+.285<.85$.

Here are details of the required monotone convexity. With
$g_j=f(j-1)-f(j)$, $g_{j+1}=((j+2)f(j)-1)/((j+1)^2+1)$.
For $j\ge2$, $g_j\ge g_{j+1}$ is equivalent to
$(2j^2+6j+2) f(j)\ge3j+2$. Check $j\le6$ by substitution
and use $z_j\ge z_7>1.5$ thereafter. Also $g_1\ge g_2$.
Thus $g_j\ge0$ since $g_j\to0$. Interpolate linearly, preserving
$x f(x)=\log x-C_{\rm S}+o(1)$.
For completeness, remove the closed neighborhood of a uniform pivot
in a triangle-free graph. Summed over all pivot choices, the decrease
of $\sum_i f(d_i)$ is at most
$$
 \sum_i(d_i+1) f(d_i)-
 \sum_{ij\in E^\to}(d_i-1)g_{d_j}
 \ \le\ \sum_i[(d_i+1)f(d_i)-d_i(d_i-1)g_{d_i}]=n .
$$
Use zero for the isolated-vertex product. The first inequality counts
length-two paths ending at surviving vertices, using convexity, and
the second pairs both orientations using decreasing $g$. Induction
on a pivot losing at most one unit gives the bound. In particular
for a distribution of triangle-free graphs, of expected order $N$
and expected twice-edge count at most $Nq$, the expected
independence number is at least $N f(q)$ by Jensen over all vertices
with graph probability as weight.

## A general transfer for vanishing squared codegrees

Suppose a graph on $n$ vertices has mean degree at most $U\to\infty$ and
$$
 C_2=\frac1{nU}\sum_{ij\in E^\to}c_{ij}^2=o(U),
 \quad c_{ij}=|N(i)\cap N(j)|.
$$
Then
$$
             \alpha\ge \frac nU(\log U-C_{\rm S}-o(1)).       \tag{2}
$$
The little-oh assertion is sequential. No bound on individual
codegrees or on the forbidden clique is needed.

Use the continuous process and notation in
[the signed comparison](book-signed.md#setup-and-exact-drift).
Here $D$ in that proof is denoted $D_0$, unrelated to the ceiling
in (1). Fix $\delta>0$ and start with $H=\log U$,
$X=H-C_{\rm S}-\delta$, $F=U$, $s=X$, $q=FN/n$, $P=1/q$.
The accumulated expected number selected plus $ns/F$ remains
$nX/U$. It suffices to obtain expected additional independence
at least $Ns/q$ in the remaining graphs. Use
$u_i=d_i/q-1$, $r_i=1+u_i$, $y=\langle r\rangle$,
$z=6T/(Nq^2)$, $b=P+Kz$, $\eta=(s+100)^{-4}$ and
$D_0=\langle r+h\rangle$, where $T$ is the expected triangle count.
In particular
$$
 -(\log N)'=D_0+b,\quad
 \rho=(\log P)'=D_0+b+E-\eta,\quad s'=-1+s(\eta-E).
$$

### Early phase with a lower discard floor

Until $q=Q=\sqrt U$, $s=H/8$ or $z=H^{-30}$, whichever
comes first, set
$$
 \lambda=100/H,\qquad h_i=(1-\lambda-r_i)_+,\qquad K=H^{10},
 \qquad E=\min(1,2\langle u(u+h)\rangle).
$$
Every product inside the average is nonnegative. The signed
comparison's barrier keeps $y\le1$ since $z+2b<\eta$ and
$E\le2\langle u(u+h)\rangle$. Writing $d=D_0-1$, we have
$$
 -\lambda\le d\le\min(\sqrt E,E/(2\lambda)).
$$
For $E<1$ use $d\le\langle u_+\rangle$ for the first upper
bound and $d\le\langle h\rangle$ with $u(u+h)\ge\lambda h$
for the second. For $E=1$ use $d\le y$. Thus the duration is
$O(H)$, since $\rho\ge1-\lambda-\eta$, and
$\int E=O(1)$ by integrating $-s'/s$.
In particular $\int d_+=O(\sqrt H)$.

Use the weighted triangles from
[the early signed estimate](book-signed.md#charging-triangles-with-two-heavy-edges)
with the present $Q$, $\epsilon=H^{-2}$ and the original label
given by the maximum initial codegree on the three edges.
Their initial expected sum is
$$
 \widetilde T(0)\ll nU(\sqrt{C_2}+C_2/Q)=o(nUQ)
$$
by Cauchy and the bound $1+12l/Q$ on the weight of label $l$.
The same proof gives
$\widetilde T(x)\le\widetilde T(0)\exp(-3x+O(1))$
throughout this phase. Indeed each vertex's open hit plus floor
has rate at least $1-\lambda$. For at most one heavy edge the
union rate is at least
$3-3\lambda-\min(3l/q,1)-2\epsilon$. The price decay pays
$\rho\min(3l/q,1)$, losing at most another $\lambda+\eta$.
For two heavy edges the same discard inequality with
$K\ge3\epsilon^{-3}$ pays the shortfall. The integrated loss is
$O(1)$ since $\lambda H=100$. Consequently
$$
 z(x)\le o(1)\frac QU
       \exp\left(\int_0^x(3d+2E+3b)\right).                  \tag{3}
$$
Here and below the prefactor tending to zero is uniform up to
the stop. The estimates on $\int d_+$ and $\int E$ exclude the
triangle stop. If $s=H/8$ is reached first, both $P e^s$ and
$z e^s$ tend to zero and the earlier
[late estimate (3)](book-signed.md#a-late-estimate-with-an-additive-constant)
finishes directly.

Otherwise $q=Q$ at the switch $\tau$. We have
$$
 \begin{aligned}
 (\log P+s)' &= d+b-(s-1)E+(s-1)\eta,\\
 P(\tau)e^{s(\tau)} &\le \exp(X-H+o(1)),\\
 z(\tau)e^{s(\tau)} &= o(1).
 \end{aligned}                                               \tag{4}
$$
For the second line use $d\le HE/200$ and $s\ge H/8$.
For the third multiply (3) by $1=Q P(\tau)$ and by $e^{s(\tau)}$.
The resulting bound is $o(1)(Q/U)^2 e^X$ times the exponential
of the integral of
$4d+4b-(s-3)E+(s-1)\eta$. The same bound on $d$ suffices.

### Late phase with a growing cover multiplier

Take a large fixed $S\ge4096$, depending on $\delta$. Apply the
[two discard rules](book-signed.md#two-discard-rules) and their
mixing prescription, replacing $A=2^{20}$ by any $A\ge2^{20}$
tending to infinity sufficiently slowly that
$A z(\tau)e^{s(\tau)}=o(1)$. Use the same normalized minimum
cover cost $Z$ and
$W=\max(P+AZ,2AZ)$. Up to $s=S$ or the first violation of
$\max(P,z)<(s+100)^{-10}$ we have
$$
                 (\log W+s)'\le s\eta+128b.
$$
This is precisely the calculation after (8) of the signed comparison.
The only size condition on $A$ there is $A/3>5\cdot8192$ for
the local rule. On the uniform rule the active term has fraction
one from $Z$ regardless of $A$. The switch uses the same chosen
$A$ throughout each finite process. Since $-s'\ge .99$, integrating
and using (4) gives
$$
 W e^s\le \exp(-C_{\rm S}-\delta+O(S^{-2})+o(1)).
$$
As $P\le W$ and $z\le256Z\le128W/A$, this excludes the
violation for sufficiently large $S$. At $s=S$ we therefore
have $\log q\ge S+C_{\rm S}+\delta/2$ and $z=o(1)$.

Along a subsequence with $q\to\infty$ at this time, the original
late estimate with its fixed multiplier gives the full remaining
reward since $\max(P,z)e^S=o(1)$. On any subsequence of bounded
$q$, remove one vertex per triangle as needed, leaving triangle-free
graphs with expected order $N'\ge N(1-zq^2/6)=(1-o(1))N$.
Their expected twice-edge count is at most $Nq$. The expected
independence number is at least $N'f(Nq/N')$. By taking $S$
large enough initially, $q f(q)\ge\log q-C_{\rm S}-\delta/4$
throughout the allowed range. Continuity on bounded intervals now
gives at least $NS/q$ for all sufficiently large indices.
This subsequence argument proves (2) on letting $\delta$ decrease.

## Applying the transfer to every fixed higher step

Suppose (1) fails by a fixed positive amount in the denominator.
Choose a graph $G$ with $n=R(k,t)-1$ vertices, no $K_k$ and
$\alpha<t$. Along this subsequence $n\sim s_m$ by the factorial
upper bound. Closed degrees are at most $D$ by the preceding row.
Write $p=D/n\sim mL/t$ and use $c_{zw}$ for the initial open
codegrees on all distinct pairs. On edges we have
$c_{zw}\le(1+o(1))s_{m-2}\ll_m pD$. In particular each vertex
belongs to $O_m(pD^2)$ triangles.

### Vanishing weighted population of near copies

For any vertex $z$, let $I_z$ consist of the other vertices $w$
with $c_{zw}\ge.99D$. Any two have at least $.98D$ common
neighbors inside $N(z)$, so $I_z$ is independent by the edge cap.
We claim
$$
                        \max_z |I_z|=o_m(t).                 \tag{5}
$$
Indeed, if $|I_z|\ge\epsilon t$ then by
[uniform contacts, statement 2](uniform-links.md#statements)
$$
 \sum_{v\notin N(z)} |N(v)\cap I_z|
     =(1+o(1))D|I_z|.
$$
The contribution of the missing vertices to the uniform benchmark
is $O(pD|I_z|)=o(D|I_z|)$ and $o(nL)=o(D|I_z|)$ here.
On the other hand the sum is at most $.01D|I_z|$ by the
definition of the partners. This proves (5).

For every fixed $\gamma_0>0$ the resulting improvement in
[the near-copy estimate](near-copy-count.md) is
$$
 \sum_{z\ne w:\ c_{zw}\ge D/L^2}
      \exp[-\gamma_0 L(1-c_{zw}/D)]=o_m(n/p).                \tag{6}
$$
Here is the order-range check and the extra factor. The fixed-center
sampling argument there may use $b=400(m+2)$ draws in place of
400, since $n\le t^{m+2}$ and
$n^2(t^{-.1}L^2)^b=o(1)$. Thus at threshold $D/L^2$ the number
per vertex is $O_m(tL^{2b})$. The contribution above deficit
$.009$ is negligible. For $1/L\le\Delta\le .01$ the estimate (2)
there still gives $O_m(\Delta n)$ centers with at least
$\lfloor p^{-1/3}\rfloor$ partners of codegree $(1-\Delta)D$
or higher. Its group sampling uses only the triangle, edge and
independence caps and $p\asymp_m L/t$ in our range. More explicitly,
for groups of size $s=\lfloor p^{-1/3}\rfloor$ covering mass
fraction $f\ge1/L$ the expected number of groups kept is
$M\asymp f/p$ and $s^3=o(sM)$ as required in that argument.
For deficits in $[j/L,(j+1)/L]$ below $.009$, use (5) at the
large centers and the trivial group threshold elsewhere. This gives
at most
$$
 n p^{-1/3}+O_m((j+1)n/L)\cdot o_m(t)
$$
ordered pairs. Sum against $e^{-\gamma_0 j}$ to get (6).

### The two-page thinning

Use the [pair-ratio procedure](terminal-books.md#keeping-the-pair-ratios)
at initial order $n$ and scale $D$, with $\epsilon=t^{-1/100000}$,
$r=p(1+10\epsilon)$ and
$$
 M=\left\lfloor\frac{\log(Dp/t^{.08})}{-\log(1-r)}\right\rfloor,
 \qquad b_*=(1-r)^M,\qquad B=nb_*,\qquad D'=Db_*.
$$
Then $D'\sim t^{.08}/p$ and $.3L\le Mr=O_m(L)$.
The proof applies beyond $\log D\le11L$ for fixed $m$.
Replace $12L/p$ in the weighted hit calculation by
$2(m+2)L/p$, use $O_m(L t^{-.00015})$ in the variance bound
and take the union over $O(t^{2m+4})$ tests. The exponential
tail still beats every fixed inverse power. Thus there is
probability $1-o(1)$ of retaining order $(1+O(\epsilon))B$
and maximum degree at most $(1+\epsilon)D'$ after selecting
an independent set of size $M$ anticomplete to the remainder.

As in [the book count](terminal-books.md#two-pages), count an edge
and two distinct ordered pages $z,w$. On paths passing all tests
the survival probability is at most $O_m(b_*^4)$ for
$c_{zw}<D/L^2$ and at most
$O_m(b_*^3)\exp[-.3L(1-c_{zw}/D)]$ otherwise. The former
contribution divided by $B(D')^2$ is $O_m(pD't^{-.1})=o(1)$.
The latter is at most
$$
 O_m(pD^2 b_*^3)\cdot o_m(n/p)=o_m(B(D')^2)
$$
by (6), since the edge must be in $N(z)$. A repeated page
contributes only $O_m(npD^2b_*^3)=o_m(B(D')^2)$.
Hence some successful remainder of order $n'$ satisfies the
hypothesis of (2) with $U=(1+\epsilon)D'$.

Finally $pM=\log(D/D')+o(1)$ and $pn'/U=1+O(\epsilon)$.
Adding the selections and applying (2) gives
$$
 p t>p\alpha(G)\ge pM+\frac{pn'}U(\log U-C_{\rm S}-o(1))
              =\log D-C_{\rm S}-o(1).
$$
Rounding the original order by one changes $pt$ by $o(1)$.
This contradicts the stipulated failure of (1).

The contact uniformity input is a mathematical draft. The proof
uses it only on hypothetical equality sequences for the higher
row. The transfer (2) is independent of that input. The estimates
here do not give uniform errors for growing $m$.

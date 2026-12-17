# Edge choices along nested clique links

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive

Mathematical draft, 15 December 2026. Proof flow. The argument uses [local density and Gaussian sampling](bonus-density.md). It is outside Lean. The positive saving remains open.

## What a counterexample would have to do

Write $L=\log t$, $m=\lfloor t^{1/5}\rfloor$, $b_0=L$, $b_i=b_{i-1}+L-\log b_{i-1}$. Suppose along a sequence there are $K_{m+2}$-free graphs with $\alpha<t$ and log order at least $b_m-o(m/L)$. This is the negation, along a subsequence, of a uniform saving $cm/L$ for some $c>0$.

Start with the whole graph and extend a clique by an edge of its link at each step. At remaining index $i$ write $J$ for the current link, $n=|J|$, $H=b_{i-1}$, $p=H/t$, $p'=b_{i-2}/t$. Use unordered edges. For an edge $e=xy$ write $C_e=N_J(x)\cap N_J(y)$ and $c_e=|C_e|$. Let $U$ be uniform on the edges. The reference experiment $R$ first chooses $e$ from $U$, then a uniform $v$ from $C_e$, using a null symbol if $c_e=0$.

There is a rule choosing $(e,v)$ with law $P$ supported on triangles. Append **only the edge** $e$ to the clique. Let $w_v$ denote the conditional edge law given $v$, on the edges of $J[N_J(v)]$. Define
$$
 B(w)=\max_{\|u_x\|=1}-\sum_{xy}w(xy)\langle u_x,u_y\rangle,\qquad
 q=\frac{\bar d}{np},\qquad V=\frac{\operatorname{Var}(d)}{\bar d^2},
$$
where the degree statistics use uniform vertices of $J$. With probability $1-o(1)$ the rule makes $\lfloor m/4\rfloor$ steps. All visited even-depth links on such typical paths have log order $b_i+o(m/L)$. Averaged over the steps, with probability tending to one,
$$
 \boxed{\displaystyle
 \operatorname{avg}\left[
 L|\log q|+L\log(1+V)+L D(P\|R)
 +\mathbb E_{v\sim P_v}(2H B(w_v)-4.72)_+
 \right]=o(1).} \tag{1}
$$
Here $P_v$ denotes the vertex marginal. In particular at all but $o(m)$ steps the edge law costs $o(1/L)$ in relative entropy against uniform edges, and even after revealing the common neighbor most conditional laws have $H B(w_v)\le 2.36+o(1)$. The vector tests can be chosen separately in every neighborhood. The same rule produces the next link. The entropy term decomposes exactly into the edge cost and the mean conditional cost of choosing the common neighbor given the edge.

## Reducing the density constant

First improve the order threshold in the clique count. Retain its notation $0<\beta<1/3$, $\lambda=1-\beta$, $0<\kappa<1-3\beta$, $2\beta<\gamma_0<\lambda-\kappa$ and
$$
 r_j=\begin{cases}1/(4t)&j\le L^3,\\
 (1-10/\sqrt L)\kappa jL/t&j>L^3.\end{cases}
$$
For $\alpha<t$ and $1\le h\le t^\beta$ the same count of ordered cliques holds under a weaker size condition.
$$
 S\ge S_h:=\prod_{j=1}^h r_j^{-1}
 \quad\Longrightarrow\quad C_h\ge S^h L^{-h}\prod_{j=1}^h r_j^{j-1}. \tag{2}
$$
Indeed the vertex branch at rank $j$ retains at least $Sr_j\ge S_{j-1}$. The edge branch retains at least $Sr_jt^{-\gamma_0}/4\ge Sr_jr_{j-1}\ge S_{j-2}$. The sampling proof of the alternative at $j>L^3$ needs only $S\ge\lceil t^{\kappa j}\rceil$, true since $r_j\le t^{-\lambda+o(1)}$ uniformly. Its sampled degree bound has logarithm $\kappa jL+O(L)$ as before. For smaller $j$ the old threshold is unchanged. Thus both the branching argument and the comparison of factors go through.

When $\log h=(\beta+o(1))L$, summing the logarithms gives
$$
 \log S_h=(\lambda+o(1))hL,\qquad
 \log\left(L^{-h}\prod_{j\le h}r_j^{j-1}\right)
 =-(\lambda/2+o(1))h^2L.
$$
For example, on every fixed final fraction $[\epsilon h,h]$ the individual logs are $-(\lambda+o(1))L$ uniformly, and the omitted contributions are $O(\epsilon hL)$ and $O(\epsilon^2h^2L)$.

In [the hit estimate](bonus-density.md#hit-fractions-on-live-paths), apply (2) with $h=r$ to the random intersection of order $z$, using $(z-S_r)_+^r$ in place of $S^r$ on the right. If $C_1>\lambda+\gamma d$ then $\mu\gg S_r$. The lower bound after Jensen becomes
$$
 \exp(-(\lambda/2+o(1))r^2L)(\mu/2)^r.
$$
Comparison to the unchanged upper bound now requires only $(\rho-\gamma)d>\lambda/2$. All the moment and trimming estimates are unchanged. Thus for the local density theorem one may use any constant above
$$
 \inf_{\beta<\rho<\lambda}
 \left(1+\frac{\rho+\lambda+\beta\lambda/(2(\rho-\beta))}{\lambda-\rho}\right).
$$
At $\beta=1/5$, $\rho=0.33$ gives $1+(1.13+0.08/0.13)/0.47<4.72$. We use $K=4.72$ below. This improvement still spends one full unit on the log order of the set alone.

## Uniform density inside the links

The [row ceilings](actual-divisors.md) give $\log n\le b_i+o(m/L)$ uniformly. Call a state live if $m/2\le i\le m$ and $D_i=b_i-\log n\le m/L$. At each live state, for $W=J$ or $W=J[N_J(v)]$ of order $s\ge n t^{-2}$ and fixed $a>0$,
$$
 |A|\ge s e^{-aH/L}/L\quad\Longrightarrow\quad
 \frac{2e(A)}{|A|^2}\ge p(1-Ka/L-o(1/L)). \tag{3}
$$
Indeed $\log s=H+O(m/L+L)=H+o(H/L)$. The common neighborhood of an $r$-clique inside $W$ has size at most $\exp(b_{i-r}+o(m/L))\le s p^r\exp(O(m/L+L))$ by the ambient rows. For $r=\Theta(H/L^2)$ the overhead is $\exp(o(rL))$, absorbed by the strict starting margin of the [density proof](bonus-density.md#local-density-from-a-large-clique-cap). All errors are uniform by taking subsequences. In particular $\log q\ge-o(1/L)$ by taking $a$ arbitrarily small. No maximum degree relative to the current order is assumed.

## A Gaussian test with a free choice of scale

For a neighborhood $W$ as in (3) let $f_W=2e(W)/s^2$ and $U_W$ be its uniform edge law. There exists a law $w$ on its edges with
$$
 D(w\|U_W)+\frac{(2H B(w)-K)_+}{L}
 \le \log(f_W/p')+o(1/L). \tag{4}
$$
The positive part is important for adding the inequalities without losing a fixed multiple of $m/L$.

For a Gram matrix $X$ of unit vectors on $W$ and $0\le u\le 2H/L$ we have
$$
 \log\mathbb E_{U_W} e^{uX_e}
 \ge \log(p'/f_W)-Ku/(2H)-o(1/L). \tag{5}
$$
To see uniformity, take any sequence and pass to a subsequence with $uL/(2H)\to a\in[0,1]$. Use a Gaussian threshold $z$ with $z^2=\max(u,L^3)$ and Gram matrix $(u/z^2)X+(1-u/z^2)I$. The tail mass $Q$ satisfies $\log Q=-(a+o(1))H/L$. Apply (3) with any fixed $a+\epsilon$ to the sample. Lost second moment below its cutoff is $o((sQ)^2/L)$, by bounding the sample size there by the cutoff. The [joint-tail bound](bonus-density.md#intermediate-gaussian-samples) is at most $(1+O(1/z^2))e^{uX_e}$ after division by $Q^2$. Also $\log(p/p')=O(L/H)=o(1/L)$. Taking $\epsilon$ down to zero proves (5), including $a=0$.

Minimize $\log\mathbb E_{U_W} e^{Y_e}+Ku/(2H)$ over $Y\succeq0$ with diagonal $u\in[0,2H/L]$. This is a compact convex domain. At a minimizer, tilt $U_W$ by $e^{Y_e}$ to obtain $w$. The directional derivative implies the same point minimizes $\mathbb E_w Y_e+Ku/(2H)$, whose minimum is $-(2HB(w)-K)_+/L$ by first fixing $u$. Since $D(w\|U_W)=\mathbb E_w Y_e-\log\mathbb E_{U_W}e^{Y_e}$, (5) gives (4).

## Paying for the edge choice with its common neighborhood

Let $A=\{v:d_v\ge nt^{-2}\}$, $Z=\sum_{v\in A}d_v^2$ and $M=\sum_v d_v$. Choose $v$ with probability $d_v^2/Z$ on $A$, then choose $e$ according to (4) in its neighborhood. This defines $P$. The log gain of the transition is exactly
$$
 g_e=D_i-D_{i-2}=\log\frac{c_e}{npp'}.
$$
On a triangle $R(e,v)=2/(M c_e)$, and $U_{N(v)}(e)=2/(d_v^2 f_{N(v)})$. Therefore
$$
 \mathbb E_P g_e-D(P\|R)
 =\log\frac Z{Mnp}
 +\mathbb E_{v\sim P_v}
 \left[\log(f_{N(v)}/p')-D(w_v\|U_{N(v)})\right].
$$
The omitted squares total at most $n^3t^{-4}=o(n\bar d^2/L)$ by (3). Thus $\log(Z/(Mnp))=\log q+\log(1+V)-o(1/L)$. Substituting (4), and using $\log q\ge-o(1/L)$, proves
$$
 \boxed{\displaystyle
 L\,\mathbb E_P g_e\ge
 L|\log q|+L\log(1+V)+L D(P\|R)
 +\mathbb E_{v\sim P_v}(2H B(w_v)-K)_+-o(1).} \tag{6}
$$
This cancellation is why the reference law chooses the edge first while the construction chooses the common neighbor first.

Stop at the first deficit above $m/L$ or after $\lfloor m/4\rfloor$ transitions. The ending deficit is at least $-o(m/L)$, even on stopped paths, by the row ceilings. Sum (6) up to this bounded stopping time. The expected total of the nonnegative terms on the right is $o(m)$, and the expected ending deficit is at most $o(m/L)$. The latter gives probability $o(1)$ of stopping early. Stopping instead at the first deficit above $\epsilon m/L$ for each fixed $0<\epsilon<1$ controls the maximum deficit as well. Markov's inequality proves (1). The argument concerns random paths generated by the stated rule.

## Codegrees and the probability of good paths

There is a strengthening with a slightly different rule for generating paths. At each state keep $P$ as above, and form $P^0$ by taking the same common-neighbor marginal and then a **uniform edge in its neighborhood**. Toss a fair coin between $P$ and $P^0$ to generate each transition. The exact identity preceding (6) gives
$$
 L\mathbb E_{P^0}g_e\ge
 L D(P^0\|R)+L\mathbb E_{v\sim P_v}|\log(f_{N(v)}/p')|-o(1)
$$
since (3) bounds the negative part of every log ratio by $o(1/L)$. Both rules have nonnegative gains up to $o(1/L)$. Thus the same stopping argument gives (1) for the candidate law $P$ at the visited links **and** vanishing step averages of both new terms. The bias conclusion concerns $P$, not the mixture.

Write $r_e=c_e/(npp')$. For any fixed $\epsilon>0$, these paths satisfy
$$
 \boxed{\displaystyle
 \operatorname{avg}\Pr_{e\sim U}(|r_e-1|>\epsilon)=o(1/L).} \tag{7}
$$
In fact put $h=dP^0/dR$, setting it to zero where $P^0$ vanishes. On its support
$$
 r_e=h\,\frac{Z}{Mnp}\,\frac{f_{N(v)}}{p'} .
$$
The $R$-mean of $(\sqrt h-1)^2$ is at most $D(P^0\|R)$ by the scalar inequality $(\sqrt x-1)^2\le x\log x-x+1$. Thus the event $|\log h|>\eta$, including $h=0$, has $R$-probability at most $O_\eta(D(P^0\|R))$ for each fixed $\eta>0$. On its complement, $R$-probabilities are bounded by $e^\eta$ times $P^0$-probabilities. Apply Markov to $|\log(f_{N(v)}/p')|$ under $P^0$. Finally $|\log(Z/(Mnp))|\le|\log q|+\log(1+V)+o(1/L)$. Averaging and taking $\eta$ small enough that $[e^{-3\eta},e^{3\eta}]\subseteq[1-\epsilon,1+\epsilon]$ proves (7), including edges with no common neighbors.

This also gives a counting criterion. The reference walk chooses a uniform edge at each step and uses the same stopping rule, stopping on an empty edge set as well. By convexity and the entropy chain rule, the relative entropy of the mixed walk against this reference is at most
$$
 \frac12\mathbb E_{\rm mix}\sum_{\text{live steps}}\big[D(P\|R)+D(P^0\|R)\big]=o(m/L).
$$
Forgetting the marks can only decrease this cost. Any path event of mixed probability $1-o(1)$ consequently has reference probability at least $\exp(-o(m/L))$, by the two-cell entropy inequality. In particular this holds for reaching the full length within the deficit cutoff and satisfying (7), with a suitable vanishing tolerance.

Thus it suffices to show that, for some fixed $\epsilon,\delta,\eta>0$, the uniform-edge walk has probability at most $\exp(-\eta m/L)$ of reaching full length within the cutoff with average bad-edge fraction at most $\delta/L$, uniformly on the candidate graphs. A deterministic lower bound above $\delta/L$ on every such path also suffices. A bound on the probability that merely tends to zero would not yield this contradiction.

## An obstruction to using the counts alone

The [label construction](label-links.md) can be tuned to pass (7) on **every** path, even at the new ideal heights. In fact there are $K_{m+2}$-free graphs of log order $b_m-o(m/L)$ respecting every ceiling $e^{b_i}$, in which uniformly through the first half of every clique all degrees are $np(1+o(1/L))$ and all edge codegrees are $npp'(1+o(1/L))$. They have very large independent sets. Thus the proposed probability bound cannot follow from these counts and the ceilings alone.

Put $\lambda=4/5$ and $k=\lceil\lambda L\rceil$. Give each vertex independent uniform labels of sizes $m+a$ for $1\le a\le A$, **omitting multiples of $k$ in the index $a$**. Join vertices differing in all retained coordinates. The first coordinate makes this graph $(m+1)$-colorable. After conditioning on any fixed clique of length $m-j$, the one-step probability factor for extending its link by one vertex of that link is
$$
 u_j=\prod_{\substack{1\le a\le A\\k\nmid a}}\left(1-\frac1{j+a}\right)
 =\frac j{A+j}\exp\left(\frac1k\log\frac{A+j}{j}+O(1/j)\right).
$$
Indeed each missing term restores the integral of $1/(j+x)$ over $[a-1,a]$ in the logarithm. Comparing these integrals with the means over the successive blocks of length $k$ costs at most $O(1/j)$ by monotonicity, including the last partial block.

Take the first $A$ for which $u_m\le b_{m-1}/t$. Then $A=\Theta(t/L)$ and $\log(u_m t/b_{m-1})=O(1/A)$. For the order estimate, at $A\sim C t/L$ the displayed formula gives $u_m\sim e mL/(Ct)$, while $b_{m-1}\sim\lambda mL$. The overshoot costs at most the last retained factor.

For $m/L^2\le j\le m$ we have uniformly
$$
 \frac{b_{j-1}}j=\lambda L+\log(m/j)-\log(\lambda L)+1+O(\log L/L).
$$
Indeed the recurrence first gives $b_\ell\asymp(\ell+1)L$ by bounding $b_\ell$ above by $(\ell+1)L$ in the increments. Summing those increments gives $b_\ell/(\ell+1)=L-\log(\ell+1)-\log L+O(1+L/(\ell+1))$ by the log factorial estimate. For $\ell\ge m/L^4$ this gives $\log b_\ell=\log(\ell+1)+\log(\lambda L)+O(\log L/L)$. Earlier terms in this last replacement cost $O(1)$ each, hence $O(L^{-2})$ in the average. A second summation gives the asserted expansion. It follows that
$$
 \log\frac{b_{j-1}/j}{b_{m-1}/m}
 =\frac{\log(m/j)}{\lambda L}+O((\log L)^2/L^2)
 =\log\frac{u_j/j}{u_m/m}+O((\log L)^2/L^2).
$$
For smaller $1\le j<m/L^2$ the crude bound $|\log(u_jt/b_{j-1})|=O(1)$ follows from the product formula and $b_{j-1}\asymp jL$. Consequently $\sum_{j=1}^m|\log(u_jt/b_{j-1})|=O(m(\log L)^2/L^2)$.

Take $N=\lfloor\exp(b_m-m/L^{3/2})\rfloor$ vertices. Conditional on the labels of a fixed $(m-i)$-clique, its link order is binomial with parameters $N-(m-i)$ and $\prod_{j=i+1}^m u_j$ by independence of the outside labels. Its log mean is $b_i-(1+o(1))m/L^{3/2}$ uniformly. For $i\ge m/2$ the mean is $\exp(\Omega(mL))$, so relative errors at most $L^{-2}$ hold simultaneously by binomial tails and a union bound over $\exp(O(m^2L))$ choices. For all other rows the probability of exceeding $e^{b_i}$ for one clique is at most $\exp(-\Omega(t))$, since the threshold is at least $t$ and exceeds the mean by a diverging factor. The same union bound works. Ratios of successive link orders give the claimed degrees and codegrees (extend the concentration range to $i\ge m/2-2$). In particular the uniform walk stays within the cutoff with probability one and has zero bad edges for every fixed tolerance eventually. The simplex vectors from the first coordinate still violate the bias requirement.

## Tests that would suffice

Define the local cost of a link to be the infimum of the bracket in (1) over all laws on its marked triangles, with infinite cost if there are none. If along every path of $\lfloor m/4\rfloor$ edge extensions staying within $m/L$ of the ideal log orders a fixed positive fraction of the links have cost at least a fixed $\delta>0$, then a positive $cm/L$ saving follows. The fraction and $\delta$ must be uniform in $t$. One need only test graphs with starting log order at least $b_m-m/L$. This is an immediate contradiction to (1) on any escaping sequence.

A concrete sufficient test at one link uses possibly different unit vectors $u_{v,x}$ for $x\in N(v)$ at each $v$. Suppose
$$
 H\langle u_{v,x},u_{v,y}\rangle\le -2.5
$$
except on marked triangles of reference probability at most $0.01$, where the bound is $+2.5$. Any law of cost tending to zero has $D(P\|R)=o(1/L)$, so its exceptional probability is at most $0.01+o(1)$ by Pinsker. It follows that $H\mathbb E_v B(w_v)\ge 2.45-o(1)$, contradicting the last term of (1). In fact the cost is at least $0.1$ for all sufficiently large $t$ by the same argument assuming cost below $0.1$. A different sufficient test is that a fraction $\delta/L$ of edges have no common neighbor. Avoiding them alone costs at least $-\log(1-\delta/L)$ in relative entropy.

The [label](label-links.md) and [spherical](spherical-links.md) examples fail the vector test for surviving links throughout this range, since their edge inner products are at most $-1/m$ and $H/m\to\infty$. Those two examples were already excluded by the single-link test. The group perturbation fails too. Its within-group edge fraction is $\exp(-\Omega(m^{9/10}))$ by the group size estimate, hence under any law with bounded cost the fraction is $O(m^{-9/10})$ by the two-cell entropy inequality. Their correlation at most $m^{-1/3}$ contributes $o(1/m)$, while the other edges have correlation at most $-1/m$.

The new condition allows different assignments in overlapping neighborhoods even when no global assignment is available. No argument here forces a positive cost on enough links in every avoiding graph. In particular, a large count of exceptional triangles measured uniformly on triangles can be misleading, since $R$ weights each marked triangle inversely by the codegree of its chosen edge.

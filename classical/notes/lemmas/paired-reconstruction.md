# How accurately can one root identify the other neighborhoods?

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft, 15 December 2026. This studies the [minimal candidate supply](overlapping-cuts.md#at-minimal-supply-the-agreement-is-automatic). The proof uses [uniform cuts in the links](uniform-links.md#statements) and the [residual weight bound](biased-deletion.md#input-on-the-remaining-graph). These inputs and the deductions below have no Lean verification.

## The data and the error scale

At four the data are a root $x$, the graph on $H=N(x)$, and all sets $S_y=H\cap N(y)$ for outside vertices $y$. Edges inside the outside set are hidden. Let $L=\log t$, $q=L/t$, $U=t^2/L$ and $n\sim U/(2q)$. A graph prediction is accurate at leading order if it makes $o(nU)$ edge mistakes.

The [eligibility rule](reversed-labels.md#a-joint-budget-for-forbidden-cliques) is a decoder from these data **provided** the choices $I_y\subseteq S_y$ are themselves made from the visible data. Empty sets work for the total-overlap test alone. For a stronger deterministic rule one may use a fixed ordering of $H$ to break ties between maximum independent subsets of $H[S_y]$. The pruning uses only the candidate graph. If the resulting candidate count is $(1+o(1))nU/2$, the previous retention estimate gives $o(nU)$ mistakes. Allowing the choices to depend on hidden edges still gives necessary tests for a completion, but the resulting graph is not automatically an output from the view. Also, changing the choices need not preserve the near-minimum count.

## Removing hidden choices from the decoder

Fix the thresholds of the contact and pruning rules in advance. Use a sequence of typical roots for which the total overlap test and the uniform contact estimates have vanishing relative errors. For **each** family $I=(I_y)_y$ of independent sets $I_y\subseteq S_y$, form the stable candidate graph $P(I)$ using the same thresholds. All these families can be defined using $H$ alone. Pruning has a unique maximal stable result since the first deletion of an element from any stable subgraph is impossible. Pad with the exact edges touching $H\cup\{x\}$.

Let $G$ be an avoiding completion for which this root is typical in the preceding sense. Then
$$
 b_G=\max_I |E(G)\setminus E(P(I))|=o(nU).
$$
Indeed, if this failed, choose one maximizing family in each graph of a counterexample sequence. The [contact and retention argument](reversed-labels.md#a-joint-budget-for-forbidden-cliques) permits exactly these graph-dependent choices. No probabilistic union bound over families is needed.

Set $M=\min_I e(P(I))$. Any minimizer $P$ satisfies the finite estimate
$$
 |E(P)\triangle E(G)|\le M-e(G)+2b_G .
$$
Take $\widehat G$ to include an edge if at least half the minimizing families include it. Every mistake costs at least half the average mistake mass on that edge, so
$$
 \boxed{\quad |E(\widehat G)\triangle E(G)|\le 2(M-e(G)+2b_G).\quad} \tag{A}
$$
In particular if **any** allowed family, even one originally chosen using hidden information, has $(1+o(1))nU/2$ edges after pruning, the visible prediction makes $o(nU)$ mistakes. This is a statement about information. Enumerating the families may be expensive. The majority rule is invariant under all permutations preserving the view.

For two completions $G,G'$ of the same view the same minimizer gives
$$
 |E(G)\triangle E(G')|\le 2M-e(G)-e(G')+2b_G+2b_{G'} . \tag{B}
$$
If the root passes the estimates in both, distance at least $\delta nU$ forces $M\ge (1+\delta-o(1))nU/2$. Typicality for one completion does not by itself give typicality for every other completion.

There is a counting consequence for any family with a common rule and uniform $o(nU)$ error in (A), allowing the root to vary. At any fixed positive separation $\delta nU$ there are at most $\exp(O(U^2 L))$ pairwise separated labeled graphs in the family. Encode the root, its $O(U)$ neighbors and the lists of at most $O(U)$ neighbors of each of them. This costs $O(U^2\log n)=O(U^2 L)$ bits and reconstructs the whole view. By (A) at most one member of a separated collection can have each view. Even without separation the number of labeled graphs is at most $\exp(o(nUL))$, by also encoding the $o(nU)$ exceptional edges. An independent lower bound on this family size would be required to turn the count into an exclusion.

## Separation of full neighborhoods

The following lemma gives a rate at which even merging pairs of rows becomes impossible. Write
$$
 \eta=\frac{1}{L},\qquad s_j=\frac{t^{j+1}}{j! L^j}.
$$
For every fixed $m\ge1$ suppose $G$ is $K_{m+2}$-free, $\alpha(G)<t$ and $n\sim s_m$. Write $D=s_{m-1}$. For every fixed $C>0$,
$$
 \boxed{\quad
 \left|\left\{i:\exists j\ne i,\quad
       |N(i)\triangle N(j)|\le C\eta D\right\}\right|=o(n).
 \quad} \tag{1}
$$
Thus the minimum distance from a uniform row to any other row, divided by $\eta D$, tends to infinity in probability. We first prove this for triangle-free graphs by taking two vertices per selection in a short initial phase.

## Getting disjoint pairs

If a positive fraction of vertices have a partner at distance at most $C\eta D$, take a maximal matching of these pairs. Unmatched vertices with a partner can each be assigned to a matched endpoint at that distance. Pair them off within each assigned group, losing at most one per endpoint. All these new distances are at most $2C\eta D$ by the triangle inequality. Hence we have $\Omega(n)$ disjoint pairs after allowing a fixed change of constant. Discard pairs meeting exceptional vertices of degree below $(1-o(1))D$, still losing only $o(n)$ by [degree saturation](uniform-links.md#tightness-in-every-preceding-row). The pairs are nonedges since adjacent codegrees are $o(D)$.

## A short phase with paired selections

Suppose $m=1$, so $D=t$ and $n\sim t^2/L$. Write $A$ for the set of **both** endpoints of our disjoint pairs, and $i'$ for the partner of $i$. Write $C$ for the enlarged distance constant. The pairs are nonedges. Uniform cuts give degree $(1+o(1))q|A|$ into $A$ at almost all its vertices since $|A|=\Omega(n)$. Discard a vanishing fraction of whole pairs to ensure maximum degree at most $1.1q|A|$ in the remaining set, still called $A$.

Give every vertex of $A$ initial weight $1/|A|$. Put
$$
 D_i(w)=q^{-1}\sum_{j\sim i}w_j,\qquad Q(w)=\sum_i w_iD_i(w),\qquad W=\sum_i w_i .
$$
Use the original triangle-free graph on $A$. We have $Q(w(0))=1+o(1)$. Define the exclusive neighborhood and its normalized weight by
$$
 E_i=A\cap(N(i)\setminus N(i')),\qquad B_i=q^{-1}\sum_{j\in E_i}w_j.
$$
Initially $B_i\le C_0/L$ for a fixed $C_0\ge1$ since $q|A|=\Omega(t)$. Set $K=5/4$, $b=30C_0/L$. Choose a fixed $x>0$ with $x<1/20$ and $30C_0 x<1/4$.

### Dynamics

Every pair starts active. Only active pairs can be selected in this phase. When a pair is retired its surviving vertices stay in the weight system as singles, available for the final independent set.

* Each active pair $P=\{i,i'\}$ rings once at instantaneous rate $t a_P$ with $a_P=\min(w_i,w_{i'})$. When it rings, select both endpoints, delete $U_P=N_A(i)\cup N_A(i')$, and remove the selected vertices separately. Retire every pair losing a vertex.
* Between events set $w'_j=Lw_j h_j$ where $h_j=q^{-1}\sum_{P:j\in U_P}a_P$ over active pairs. Thus $h_j\le D_j$ since each contributing pair supplies a distinct neighbor of weight at least $a_P$.
* At $D_j=K$ remove $j$ and retire its pair if active. At $B_i=b$ for an active endpoint retire its pair without removing weight. Resolve reached thresholds before further growth.

The selected set is independent, and all surviving vertices avoid it. There are finitely many events. Positive weights are at most $t^{-2+Kx+o(1)}$ and $W$ is bounded by the [residual estimate at exponent $1/2$](biased-deletion.md#input-on-the-remaining-graph), since $D_j\le K$ on the support. For an active pair, the rates of rings hitting just $i$ or just $i'$ are at most $LB_i$ and $LB_{i'}$, respectively. Indeed a pivot hitting $i$ alone has an endpoint in $E_i$. Thus
$$
 |\log(w_i/w_{i'})|\le Lbx<1/4 . \tag{2}
$$
The ratio of the two weights is always less than two while the pair remains active.

### Cost of a simultaneous deletion

Write $R$ for the number of pair selections by time $x$, $r=\mathbb E R/t=\mathbb E\int_0^x\sum_P a_P\,du$, and $m_*$ for expected mass removed at the $K$ threshold. In particular $r\le1/2$. The expected mass of selected pivots removed separately is $o(1)$ by the atom bound and the cap $2R<t$.

The growth and jumps on $U_P$ alone give zero drift to each weight because $tq=L$. A product on an edge has positive residual drift only from events deleting both endpoints together. Inside $U_P$ every edge joins $E_i$ to $E_{i'}$ by triangle-freeness. Consequently the positive drift of $Q$ for this part of the process is at most
$$
 \frac tq\sum_P a_P\, 2(qb)^2
   =2Lb^2\sum_P a_P .
$$
This bound also applies to the sum over any fixed subset of the ordered edges. A degree-threshold removal of mass $d$ lowers $Q$ by $2Kd$. Integration gives
$$
 \mathbb E W(x)=1-m_*-o(1),\qquad
 \mathbb E Q(w(x))\le1+o(1)+2Lb^2 r-2Km_* . \tag{3}
$$
Here $Lb^2=o(1)$. One must count simultaneous deletions. Charging the mass of all additional neighbors as an uncompensated loss instead would introduce a factor $L$ times the relative neighborhood error.

### Paying for the remaining independent set

For a survivor put $J_j=\int_0^x h_j\,du\le Kx$. Its weight is $t^{-2+J_j+o(1)}$. Apply [the weighted residual bound (2)](biased-deletion.md#input-on-the-remaining-graph) to the surviving graph with exponents $1-J_j$. Together with the selected pairs it gives
$$
 1\ge 2R/t+2\sum_j w_j(x)\sqrt{1-J_j}-Q(w(x))-o(1).
$$
The error is uniform over paths by the mass and exponent bounds. The history sum $\sum w_jJ_j$ gains only $\sum w_jh_j$ in drift apart from nonpositive removal terms. At every time
$$
 \sum_j w_jh_j=\sum_P a_P\frac{w(U_P)}q\le(K+b)\sum_P a_P,
$$
since the union adds at most one exclusive side to one neighborhood. Use $2\sqrt{1-z}\ge2-(1+Kx)z$ for $0\le z\le Kx$. Taking expectations and using (3) yields
$$
 0\ge [2-(1+Kx)(K+b)-2Lb^2]r+(2K-2)m_*-o(1). \tag{4}
$$
Both coefficients are bounded below by positive constants. Therefore $r,m_*=o(1)$.

### Why many pairs must ring

Track the sum $\sum_{i\ \mathrm{active}} w_i B_i$ over active endpoints. Its initial value is at most $C_0/L$. Its positive drift is at most the edge-product drift already bounded, and losing an active pair can only lower the sum. Each retirement due to $B_i=b$ costs at least $bw_i$, while the pair's combined weight is at most $3w_i$ by (2). Thus the expected weight becoming single from these retirements is at most
$$
 3(C_0/L+2Lb^2r)/b=1/10+o(1).
$$
At a degree-threshold removal, the weight of a partner becoming single is at most twice the removed weight. When a ring breaks another pair by deleting only one endpoint, the expected rate of mass becoming single is at most $Lb\sum_{i\ \mathrm{active}} w_i\le3Lb\sum_P a_P$ by (2). These two sources together cost at most $2m_*+3Lbr=o(1)$.

Once single, a weight has nonpositive drift including removals. Thus at **every** time up to $x$, the expected mass of singles is at most $1/10+o(1)$. The expected total mass is $1-o(1)$ by (3) and monotonicity in expectation. Since each active pair has combined weight at most $3a_P$, we obtain $r\ge x(9/10-o(1))/3$, contradicting (4). This proves (1) at three.

## Transfer through the links

Induct on $m\ge2$. Each of the disjoint pairs $i,j$ above has $(1+o(1))D$ common neighbors. At a common neighbor $v$, their neighborhood distance in the induced link at $v$ is $|(N(i)\triangle N(j))\cap N(v)|$. Summing over common neighbors gives at most
$$
 (1+o(1))s_{m-2}|N(i)\triangle N(j)|,
$$
since a point on either exclusive side has at most $(1+o(1))s_{m-2}$ common neighbors with its adjacent endpoint. Thus at least half the common neighbors see distance at most $3C s_{m-2}/L$ in their links. If there were $\Omega(n)$ disjoint pairs, this would give $\Omega(nD)$ pair-link incidences. Each link contains $O(D)$ pairs and almost all links are at the preceding ceiling by [degree saturation](uniform-links.md#tightness-in-every-preceding-row). A typical link with $\Omega(D)$ such disjoint pairs contradicts the preceding row of (1). This proves (1) for every fixed row.

One consequence for **identification**, assuming the true rows are available as a reference table, is that $O(t\log t)$ random coordinate probes suffice to distinguish all but $o(n)$ rows. Sample $\lceil3nL\log n/D\rceil$ independent uniform coordinates. Outside the exceptional set of (1) with $C=1$, the chance of agreeing with a particular different row is at most $n^{-3}$. Take a union bound. The probes here are sampled uniformly in the parent. This is not a proof that one graph neighborhood is such a sample or that an unknown adjacency table can be recovered.

## How many different outputs does reconstruction need?

Consider any common collection of predicted neighborhoods $T_i$, each of size at most $K D$ for a fixed $K$. An encoder assigns each vertex to one output, even with full knowledge of the graph. There are two bounds.

1. **Positive recall.** With at most $n/t^\epsilon$ outputs for fixed $\epsilon>0$, the total number of correctly listed ordered edges is $o(nD)$.
2. **Small error.** With $M$ outputs, at most $M+o(n)$ vertices can have symmetric difference at most $C D/L$ from their assigned output, for any fixed $C$.

For the first bound, reduce $\epsilon$ if necessary and split each output class into parts of size at most $k=\lceil t^{\epsilon/2}\rceil$. There are $O(n/k)$ parts, each still using its original output. Apply [group capture](group-capture.md#a-statement-for-arbitrary-groups) with $r=k/D$, changing $D$ to its asymptotically equivalent value $mLn/t$ if needed. Indeed $rn\sim kt/(mL)\ge t^{1+\epsilon/3}$ eventually, the total internal edge count is at most $nk/2$, and the sum of target sizes with multiplicities is $O(nD/k)=O(n/r)$. This step needs no internal sparsity assumption on the original output classes. The second bound follows from (1) with $2C$ by the triangle inequality.

In particular, a decoder using the **same** output on identical support rows needs $n^{1-o(1)}$ distinct rows to achieve leading-order reconstruction at four. More precisely, for every fixed $\epsilon>0$ only $o(n)$ vertices can lie in classes of multiplicity at least $t^\epsilon$. Clip outputs larger than $2U$ to the empty set, since such outputs already cost order $U$ mistakes per vertex. Apply positive recall to only the large classes. If the total error is $O(nU/L)$, there must be $(1-o(1))n$ distinct support rows. Indeed for fixed $C$, the error exceeds $CU/L$ on at most $O(n/C)$ vertices, and the remaining repetitions involve at most $o(n)$ exceptions by (1). Send $C$ to infinity.

The visible majority decoder is invariant under permutations of rows with the same support. For a twin class of supports the predicted neighborhoods outside the class coincide, and the class itself is a clique or an independent set in the prediction. One may include the diagonal on a predicted clique so the outputs agree exactly, costing at most one mistake per vertex. Edges touching $H\cup\{x\}$ are visible and can be included exactly. These conclusions need not hold for a program that uses a separate stored answer for each vertex identifier.

In fact **any bounded multiplier of the required candidate count** already rules out polynomial multiplicity on a positive fraction of rows. If $M=O(nU)$ then the majority graph has at most $2M$ edges and misses at most $2b_G=o(nU)$ actual edges. For any fixed large $K$, at most $O(n/K)$ predicted rows have more than $K U$ entries. Among the remaining rows in classes of size at least $t^\epsilon$, the positive-recall bound applies to at most $n/t^\epsilon$ outputs. Only $o(n)$ of these rows can capture even $U/2$ true neighbors, whereas degree saturation and the miss bound require almost every row to do so. Send $K$ to infinity. Thus a positive fraction in such classes forces $M=\omega(nU)$. For merely repeated rows on a positive fraction, (A) and (1) instead force $M-e(G)+2b_G=\omega(nU/L)$.

## Randomly shortened support rows

Fix a typical first root at four, with $h=|H|\sim U$. On almost every outside row $|S_y|=(2+o(1))t$ by [the typical-pair estimate](uniform-links.md#statements). Fix a common decoder whose input for the queried vertex is the observation of its support, without its identity. The decoder may have a common table tailored to the graph and the experiment. Its outputs have size at most $K U$. A success means either capturing at least $\gamma U$ true neighbors for fixed $\gamma>0$ or, in the stronger task, making at most $C U/L$ mistakes.

### Observing a random subset of positive entries

For a uniform outside row reveal a uniform unordered $j$-subset of its support. With $j=1,2$ the chance of positive recall tends to zero. With $j=1,2,3$ the chance of small error tends to zero.

For small error each observation can serve at most one nonexceptional vertex by (1). Discarding the exceptional vertices and rows of atypical size, the total success probability is at most
$$
 \frac{\binom hj}{(1-o(1))n\binom{\lfloor(2-o(1))t\rfloor}j}+o(1)
 =O\left(\frac{(t/L)^j}{n}\right)+o(1).
$$
For $j=3$ the principal term is of order $1/L$. The exceptional-set estimate has no claimed rate.

For positive recall, suppose a positive fraction of typical rows succeed for a fixed positive fraction of their $j$-subsets. Draw a common list of $\lceil(h/t)^j\rceil$ independent uniform $j$-subsets of $H$. Each such row has probability bounded below of getting a successful entry on the list. Hence some list serves $\Omega(n)$ rows, letting each pick any successful output. The number of outputs for $j\le2$ is at most $n/t^\epsilon$ for some fixed $\epsilon>0$, contradicting positive recall. This argument concerns random positive hints. An encoder deliberately choosing a rare informative subset is a different experiment.

### Probing random coordinates, including negative answers

Read $k\sim a t/L$ distinct uniform coordinates of $H$ for fixed $a>0$. Use the same probe set for the rows, and allow the decoder to depend on it. Conditional on the probes, the number of possible messages with at most $j$ hits is at most $\sum_{i\le j}\binom{k}{i}$. At $j=2$ it is below $n/t^\epsilon$ for some fixed $\epsilon>0$, and at $j=3$ it is $o(n)$. Therefore the probability of success **and** at most that many hits is $o(1)$ for the respective criteria, uniformly in the probe set. This message count also holds for a common deterministic adaptive binary decision tree of depth $k$, by padding transcripts. The hit law below uses nonadaptive uniform probes.

On typical rows the number of positive answers is hypergeometric with mean tending to $2a$. Its fixed factorial moments converge to those of a Poisson variable $Z$ of mean $2a$, since $k,|S_y|\to\infty$ and $k|S_y|/h\to2a$. Thus
$$
 \boxed{\begin{aligned}
 \Pr(\text{positive recall})&\le\Pr(Z\ge3)+o(1),\\
 \Pr(\text{small error})&\le\Pr(Z\ge4)+o(1).
 \end{aligned}}\tag{5}
$$
For $a=1$ these upper bounds are $1-5e^{-2}\approx0.3233$ and $1-(19/3)e^{-2}\approx0.1429$. In particular vanishing relative total error requires $\omega(t/L)$ uniform probes. For arbitrary fixed nonadaptive probe sets, the total hit count is at most $k(1+o(1))U$ by the degree cap. Thus recovery with success tending to one requires at least $(3/2-o(1))t/L$ probes for positive recall and $(2-o(1))t/L$ for small error.

## What is left

A full root supplies about $2t$ positive entries per row and $U$ coordinates. Neither the transcript count nor separation forbids a decoder using these nearly unique full signatures. The estimate $o(nU)$ from minimum supply also need not be $O(nU/L)$. To improve the leading coefficient by reconstruction one still needs a reason that the full predictions can be compressed, or that two avoiding completions with the same visible data must disagree on a positive fraction of edges. The last alternative would exclude a common accurate visible decoder on both completions.

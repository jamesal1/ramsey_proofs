# Charging partner losses in the reverse incident scan

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


[Reverse threshold](reverse-potential.md) · [Degree budget](../targets/degree-growing.md) · [Incident refresh](single-log-incident.md)

**Mathematical draft outside Lean.** For powers of two $q$ let
$\sigma=\log q$, $Y=\log\sigma$, $k=d+1$, $J=d\sigma$,
$D=(d+1)\sigma$. There are absolute $C,A>0$
such that for $q$ sufficiently large,
$$
 Y\le Z\le\sigma/Y,\qquad Y\le d\le \sigma^2,\qquad
 t\ge CqDZ
 \quad\Longrightarrow\quad
 \boxed{\displaystyle R(k,t)\ge
 t q^{k-2}\exp\!\left[-A\frac{\sigma+d}{Z}\right].}       \tag{1}
$$
At $d\asymp\sigma$, $Z=Y$ the previous log loss
$O(\sigma/\sqrt Y)$ at the same admissible field becomes
$O(\sigma/Y)$. More generally the ratio of the previous error
scale $\sigma/Z+\sqrt{d\sigma/Z}$ to the new one diverges
for $\sigma/Z\ll d\ll \sigma Z$ with both comparisons strict
in the little-oh sense. At $t_0=\lceil CqDZ\rceil$ the proof
also gives the iid incident list guarantee below throughout the
displayed range. For $d\gg \sigma Z$ the
[nonincident bound](../targets/growing-frontier.md) can be
stronger for the Ramsey number. This gain applies at prescribed fields.
In the optimized base, the allowed constant in the field choice
still matters, and the crossover in the [frontier](../../README.md)
is unchanged.

## Common-domain scan

For this lemma any prime power is allowed. Suppose
$2\le d\le\sigma^2$, $0\le\Delta\le D$, and $S$ is a
known domain of at most $\exp(J+\Delta)$ incident flags in
$\mathrm{PG}(d,q)$. Write
$$
             B=1+\log D+\Delta/\sigma .
$$
A consistent word in $S$ admits a temporary history recording
$O(qD)$ slots in full. All unrecorded slots have domains of
size $\exp(J+O(B))$ known from those records and
$O(n\log(d+1))$ nats of masks, for word length $n$. In particular
the log number of words is at most
$$
              Jn+O(nB+qD\Delta).                           \tag{2}
$$
For $\Delta=O(\sigma)$ this reaches the $O(qD\sigma)$ record
charge of the [common-domain example](incident-domain-scan.md)
with only $O(\log D)$ overhead per position even for $d\gg\log D$.

We use the same orientation and live partners as in the reverse
scan. A conflict from $(a,b)$ to $(x,y)$ means $a\perp y$ and
$x\not\perp b$. On recording a slot $(a,b)$, replace each
current partner set $X_y$ with $X_y\cap b^\perp$ if $a\perp y$,
leaving all other sets intact. Here $b^\perp$ denotes the points
annihilated by the form $b$. No unrecorded slot causes any update.

Take levels $w$ from $1$ to $q^d$ with ratio $q^{1/4}E$,
where $E=\exp(\Delta/\sigma)$. Shorten the last interval if
needed and write $w'$ for the next level. At each level scan only the positions
passed by the preceding level. Maintain a known set $U_w$ of
permitted forms, with
$$
                         w |U_w|\le 2E q^d.                 \tag{3}
$$
Start with all forms, and start each level with fresh partner
sets from $S$ on $U_w$. Write $n_y=|X_y|$ and set
$$
 \psi(g)=(1+g/4)\exp(4g/\sigma),\quad
 f_v(n)=
 \begin{cases}
 n & n\le v,\\
 v\psi(\log(n/v)) & n>v,
 \end{cases}
 \quad
 M(v)=\sum_{y\in U_w:\ n_y\ge w} f_v(n_y).
$$
For $q$ large, $(\log\psi)'\le1/2$. Thus $f_v(n)$ is
nondecreasing in each variable and $f_{v'}(n)\le(v'/v)f_v(n)$
for $v'\ge v$. Take the least $v\in[w,w']$ with $M(v)\ge q^d$,
when feasible. Put $G=2\Delta+20\log D$, $H=\psi(G)$.
We have $\log H=O(B)$ and
$$
  \sum_{n_y>v e^G} f_v(n_y)
         \le e^{-G/2}|S|\le q^d D^{-10}.                  \tag{4}
$$
Consequently $M(w)\le(2EH+D^{-10})q^d$ by (3).

A slot $(a,b)$ with $n_b<w$ is cheap by (3). If the threshold
is infeasible, count $w\le n_b<w'$ as cheap using $M(w')<q^d$,
and pass $n_b\ge w'$. At feasibility count $w\le n_b<v$ as
cheap using $M(v)=q^d$ if $v>w$. We are left with $n_b\ge v$.

## Forward hits with small partner loss

Put $M=M(v)$ and $P_y=f_v(n_y)/M$ on active forms. Draw $x$
uniformly from $X_y$ conditional on $y$. Let
$R(b)=\Pr(x\perp b)$, using the full distribution. If
$$
                        R(b)> q^{-1/4}/(1000 D^2),
$$
pass the position. The bound on all passed forms is checked below.

For all remaining tests omit from the form law the terms
$n_y>ve^G$, without renormalizing. This loses mass at most
$D^{-10}$ by (4). Write $p(a)$ for the remaining mass of
$a\perp y$. If $p(a)<1/(2q)$ declare the slot cheap.
Indeed each retained weight is at most $Hv/M$, so the
[incidence variance](incident-law-compression.md#1-covariance-and-the-last-scan)
gives $O(q^{d+1}Hv/M)$ possible points $a$. There are at most
$M/v$ forms $b$ of degree at least $v$. Incidence mixing gives
$O(q^d H)$ incident flags on these two sets.

For $g_y=\max(0,\log(n_y/v))$ put
$$
       \lambda(g)=\tfrac12\exp(-\min(g/2,\sigma/4)).
$$
A retained hit $a\perp y$ is decisive if
$|X_y\cap b^\perp|/n_y\le\lambda(g_y)$.
Record the slot if the mass of decisive hits is at least $1/(8q)$.
Otherwise declare it cheap. To bound the latter possibilities
partition the retained forms into bins $l=\lfloor g_y\rfloor$.
There are at most $2D$ bins since $n_y\le 2q^d$.
Some bin has nondecisive hit mass at least $p(a)/(4D)$.

Use the subprobability on flags $(x,y)$ in that bin, and
denote by $p_l,r_l,m_l$ its first hit, reverse hit, and
simultaneous hit probabilities for $(a,b)$. Then
$$
 m_l\ge \lambda(l+1)p(a)/(4D),\qquad
 p_l\le p(a),\qquad r_l\le R(b).
$$
Writing $\rho$ for the incidence density, $\rho\le1/q$.
Both centering terms $\rho p_l,\rho r_l$ are negligible
compared with the lower bound on $m_l$ since
$\lambda(l+1)\ge q^{-1/4}/2$, $p(a)\ge1/(2q)$ and $D\to\infty$.
The bin's maximum flag atom is at most $H e^{-l}/M$,
also for $l=0$. Hence the [centered tensor inequality](incident-law-compression.md#1-covariance-and-the-last-scan)
on this subprobability gives at most
$$
 O\left(\frac{q^{2d} D^2 H e^{-l}}{M\lambda(l+1)^2}\right)
                   =O(q^d D^2 H)
$$
possible slots in this bin. The tensor is centered with final
term $\rho^2$ times bin mass, by linearity. Summing over bins
proves the claimed cheap-domain bound.

## Progress and the next level

On each decisive hit, $f_v(n_y)$ decreases by an absolute
positive fraction. Indeed if $g_y\le1$ and $n_y\ge v$, the
updated count is at most $e^{1/2}v/2$, and if $n_y<v$ the
updated count is at most half its old value.
For $1<g_y\le\sigma/2$ the new nonnegative log gap is at most
$g_y/2$, so the ratio of the linear factors is at most $9/10$.
For $g_y>\sigma/2$ the exponential factor alone drops by at
least a factor $e$. Falling below $w$ also removes the summand.
Each record thus decreases the potential at its current argument
by a fraction at least $1/(80q)$. With $v=w$ this allows
$O(qB)$ records. After $v>w$ the feasible threshold must
increase by a factor at least $(1-1/(80q))^{-1}$ at each
further record, until infeasible. The cost is
$O(q(\sigma+\Delta/\sigma))$ per level, with
$O(D/(\sigma+\Delta/\sigma))$ levels.

At the first infeasible state all forms of degree at least $w'$
number at most $q^d/w'$. Include them in $U_{w'}$. Also include
every form passing the reverse test at any feasible state.
For clarity, the [completed-history bound](reverse-potential.md#a-union-over-the-completed-history)
still applies. The threshold is nondecreasing, and
$M(v)=\max(M(w),q^d)$ is nonincreasing while feasible.
Partition that history into $O(D)$ pieces on which these two
quantities vary by factors at most two. In each piece the form
mass at any test is bounded by four times its initial value
since partner counts decrease and $f_{2v}\le2f_v$.
The pointwise supremum of the uniform laws on the nested
partner sets has maximum atom at most $1/w$ and mass at most
$1+\log(2q^d)$ for each form. Mixing these envelopes with
four times the initial form weights gives a dominating point
measure of mass $O(D)$ and maximum atom at most $4/w$.
Its mean hit rate is $O(D/q)$, so incidence variance over all
pieces bounds the number of reverse passes in distinct forms by
$$
                   O(D^6 q^{d-1/2}/w)=o(E q^d/w').
$$
Here $d\le\sigma^2$ suffices. This proves (3) at the next level.
At the terminal level all form degrees are below $q^d$. Sending
the final level and record mask of each slot, then the records,
now decodes the history exactly as in the reverse scan. This
proves (2).

## Transfer to the incident construction

We give the changes to the [degree budget proof](../targets/degree-growing.md#2-compression-with-the-two-costs-separated)
so the dependence on the two scales is explicit. Take
$t_0=\lceil CqDZ\rceil$, $P=(\sigma+d)/Z$ and
$N=\lfloor t_0 q^{d-1}e^{-A_0P}\rfloor$. Draw $N$ independent
uniform incident flags and put an edge on $i<j$ for a conflict
from slot $i$ to slot $j$. In a clique each point after the first
lies outside the span of its predecessors, since the preceding
form vanishes on those points and is nonzero at this one.
The last form annihilates the entire clique, so the size is at
most $d$. If the probability of a consistent $t_0$-subword is
at least $e^{-t_0}$, select one conditional on this event.
Every further random subsequence $F$ of length $n$ then satisfies
the [prescribed-word bound](incident-law-compression.md#2-initial-information-budget)
$$
            H(F)\ge (J+A_0P)\mathbb E n - 3t_0.            \tag{5}
$$

Put $L=\sigma+d/Z$. Start with $\Delta=D$ and halve while $K=\eta\Delta\ge L$
for fixed small $\eta>0$. Keep a message of at most
$C_1qD(\Delta+d)$ nats specifying a domain with log cap
$J+\Delta$. In each round use the scan of (2). Thus we
always record $O(qD)$ slots and the others have known individual
domains with log cap $J_*=J+O(B_\Delta)$, where
$$
 B_\Delta=1+\log D+\Delta/\sigma.
$$
In particular $J_*\le J+K$ eventually since $\log D=O(Y)$.
Given the history, the expected joint deficit of the remaining
word from $J_*$ per slot is bounded by
$$
                O(qD(\Delta+d)+t_0B_\Delta).              \tag{6}
$$
Indeed use the previous message, charge $\Delta$ over $J$ per
record and $O(t_0\log(d+1))$ for the masks and labels, and
subtract (5). The [fixed empirical tests](entropy-recycling.md#fixing-low-forms-before-exposure)
add $o(qD)$ plus the same order of label cost.

Use the [single stopping time](single-log-incident.md#one-stopping-time)
and the dimension checks of the degree budget proof. In detail,
degree labels need only $J_*\le J+K$ and the full cheap domains
before exposure. Trimming and empirical removals lose at most
a constant times (6) divided by $K$ in expectation. Exposing
$O(D/K)$ donors for up to $\lceil qK\rceil$ steps costs $O(qD)$
positions. Total correlation at the start is bounded by (6)
in expectation. Thus the conflict test at the uniform stopping
step costs at most a constant times (6) divided by $K$ as well.
The low-form reverse exceptions and batch errors sum to $o(t_0)$
over all rounds, since $D$ is polynomial in $\sigma$ and
$d\ge Y$. The [joint and forward validations](joint-flag-compression.md#4-batches-for-a-single-selected-donor)
take $O(qd)$ joint samples per donor and $O(qD)$ forward
samples in total, each costing $O(K)$, with other descriptions
costing $q^{9/10}\operatorname{poly}(\sigma)$. Here we use
$K\ge\sigma$ throughout. The replacement message thus costs
$O(qD(K+d))$ and the new common domain has log cap $J+O(K)$.
Choose $C_1$ large and $\eta$ small to preserve the invariant.

The total expected loss, divided by $t_0$, is at most
$$
 O_\eta\left(
   \frac{Y+d/L}{CZ}
   +\frac{\log D}{L}+\frac{Y}{\sigma}
 \right)+o(1).
$$
Indeed $\sum_{\Delta}1/\Delta=O(1/L)$ and there
are $O(Y)$ rounds. Since $Y+d/L\le 2Z$, for large enough $C$
half the word survives in expectation. Now $\Delta<L/\eta$, so (2) applies and
the total entropy cost above $J\mathbb E n$, divided by $t_0$,
is at most
$$
 O_\eta\left(\log D+\frac{L}{\sigma}+\frac{L+d}{CZ}\right)=O_\eta(P).
$$
This contradicts (5) for large $A_0$. For larger integer $t$ use
$\lfloor t/t_0\rfloor$ disjoint copies and absorb rounding and
constant factors by increasing $A$. This proves (1).

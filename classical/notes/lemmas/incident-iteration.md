# Three rounds for growing incident rows

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


Mathematical draft. We use the notation and tests of
[one round of incident compression](incident-law-compression.md).
Write $D=(d+1)\sigma$, $J=d\sigma$, $\sigma=\log q$ for a power
of two $q$. All constants are absolute.

For $\sqrt\sigma\le d\le\sigma$ take
$$
 t=\lceil C qD\sqrt\sigma\rceil,\qquad
 N=\lfloor t q^{d-1}e^{-Ad}\rfloor .
$$
With sufficiently large fixed $C,A$, the probability that the iid
incident list admits a consistent subsequence of length $t$ is less
than $e^{-t}$. Along with the one-round result this gives, for
$L=\log(t/k)$, $k\to\infty$, $k=o(L)$,
$$
 R(k,t)\ge t\left(\frac{c t}{L^2+kL^{3/2}}\right)^{k-2}. \tag{1}
$$
Indeed use $d=k-1$ and a dyadic field of order a small constant
times the displayed base. Then $\sigma\sim L$ and the applicable
threshold is a constant fraction of the requested one. The new
term improves the one-round base by an unbounded factor when
$\sqrt L\ll k\ll L$.

Suppose the probability assertion fails and select the word as in
the one-round proof. Retain its entropy lower bound (3) under all
subselections. We keep all three messages. A previous message
supplies a common domain to encode raw donor samples in the next round.

## 1. Scales and temporary scans

Take a sufficiently small constant $\eta>0$, then a large fixed
$M\ge 2/\eta$. The three successive scales $K$ are
$$
 K_1=M d\sqrt\sigma,\qquad K_2=\sqrt{K_1 K_3},\qquad K_3=M\sigma .
$$
Thus $\kappa=\eta K\ge 2\sigma$. Require an output common domain of
size at most $\exp(J+C_0 K)$ for an absolute $C_0$ independent of
$\eta,M,C,A$. At the first round use all flags as input. Later use
the previous output of log excess $\Delta=C_0 K_{\rm prev}$.

In each round record a preliminary history including the old
messages and the following temporary scan. Only expensive slots
are recorded in full, and **only these slots update the scan**.
Delete them from the targets. Remaining slots have history-determined
domains of log size at most $J_* = J+O(\kappa)$.

* Initially run the [weighted offset scan](weighted-incident-ranks.md)
  with weight base two, recording a slot if its offset $h$ satisfies
  $h\sigma\ge\kappa$. The inexpensive bound follows from (2) there,
  summing smaller offsets, since $d\le\sigma$. The recorded
  subsequence undergoes exactly the weighted scan on itself.
  Thus $\sum h=O(qd^2\sigma)$ there. This gives $O(qD^2/\kappa)$
  deletions and total excess cost $O(qD^2)$ beyond $J$ per
  recorded position, including the $O(d)$ overhead per deletion.
* In later rounds use the common domain scan of Section 1 of
  the one-round proof with levels $w=e^{j\kappa}$ and
  $w\le n_b<e^\kappa w$. Take $w\le v\le e^\kappa w$ in its
  potential. The two crude counts and the forward and covariance
  counts are unchanged. The reverse-heavy forms number
  $O(q^{d-1}/w)$ since the point law has maximum atom $1/w$ or
  smaller. They contribute $O(q^{d-1}e^\kappa)$ flags, within the
  allowed cap. There are $O(D/\kappa)$ levels. Each starts at
  potential at most $e^{J+\Delta}$ and the moving threshold ranges
  over a factor $e^\kappa$. Thus there are
  $O(qD(\Delta+\kappa)/\kappa)$ deletions. Charge at most
  $\Delta$ beyond $J$ per deletion using the old domain.

Write $P$ for the total excess charge, respectively $O(qD^2)$ and
$O(qD\Delta(\Delta+\kappa)/\kappa)$. After also recording masks and
the degree labels below in $O(t\log(d+1))$ nats, the expected joint
deficit from $J_*$ on all remaining slots is at most
$$
 B=O(t\kappa+P+\Lambda), \tag{2}
$$
where $\Lambda$ bounds the old messages' entropy. This follows by
the entropy lower bound on the input word, subtracting the history
cost. The $J$ costs cancel on every deletion. The same upper bound
holds for expected marginal deficit sum and expected total correlation
after adaptive exposures.

## 2. Endpoint bounds from arbitrary domains

View each cheap flag domain as a bipartite graph. At the realized
form $y$ label the slot by $u$ obtained by rounding
$J-\log\deg(y)$ up on a grid of spacing at most $K$ in $[\sigma,J]$,
clamping first. Use both endpoints of the interval and
$O(D/K)$ grid labels. Similarly label the realized point by $s$.
Degrees are computed **before** restricting by either label.
A degree is at most $Q_{d-1}$, so clamping changes a log by $O(1)$.
The form and point support bounds are $e^{u+O(\kappa)}$ and
$e^{s+O(\kappa)}$, by dividing the total flag count by the minimum
degree. The partner counts are at most $e^{J-u+K+O(1)}$ per form
and $e^{J-s+K+O(1)}$ per point. These remain valid after conditioning.

Classify $s+u\le D+100K$ as reciprocal and all other slots as
high. This gives reciprocal bounds $e^{D-u+101K},e^{u+101K}$
for small enough $\eta$. In both types group by $u$ only.
Apply the one-round trimming argument with joint cutoff
$e^{-J+3K}$, reciprocal endpoint cutoffs $e^{110K}$ divided
by $e^{D-u},e^u$ and high cutoffs $e^{5K}$ divided by $e^s,e^u$.
The joint positive log likelihood relative to $e^{-J_*}$
has expectation at most $\delta_i+1$, where
$\delta_i=J_*-H(F_i)$ at the current history. The heavy joint
mass costs $O((1+\delta_i)/K)$. A high endpoint heavier than
its cutoff can occur on at most $e^{J-4K+O(1)}$ flags by the
partner bound, hence has negligible nonheavy mass. In the reciprocal
case the product of the heavy endpoint count and opposite support
is at most $e^{D-9K}$ and mixing gives $O(e^{J-4.5K})$ flags.
Thus the expected cost of trimming and ignoring slots losing over
half their mass is $O((t+B)/K)$.

## 3. Nested cutoff tests

Use the decreasing chain of reciprocal prefixes $u\le v$ in the
one-round proof, with the following refinement. For each individual
nonempty bin form the mixture of all its normalized trimmed point
laws at nonignored slots. At cutoff $v$ call a form high if it hits
**any** of these mixtures in the prefix at rate at least $q^{-9/10}$.
The union of the corresponding cheap tests has size $e^{v+O(K)}$,
since each mixture has maximum atom $\le 2e^{-D+v+110K}$.
Use one sample test per bin and reuse it for every containing prefix.
The complementary low sets are nested. A slot is eligible when its
trimmed low mass is at least $.001$ of its original law. The total
loss beyond trimming from ineligibility at any containing prefix
is at most $.001$ per slot, since the union of those low sets is
the largest one.

Apply the dichotomy of Section 4 of the one-round proof at every
eligible slot and cutoff, using sparse-set threshold $e^{u-120K}$
and binary piece parameter $C_2K$. The support and atom bounds above
justify this replacement of $\sigma$ by $K$. Rounding the sparse-set
size up to one changes its log by at most $120K$. Each donor event
has mass at least $.0003$. For each bin use its earliest second-kind
donor over all containing prefixes, if any, to handle later slots
in the bin directly. For the remaining parts of the bins one
earliest eligible first-kind donor per prefix suffices. Use one
trimmed donor per high bin as before. There are $O(D/K)$ donors
and tests in both orientations together.

Use $T=\lceil qK\rceil$ adaptive exposure rounds with conflict
threshold $\epsilon/q$. By the same vector information argument
the expected conflict losses are $O_\epsilon(qB/T)=O_\epsilon(B/K)$,
and exposed slots including the last donors cost $O(qD)$.
The mutual validation and high-rate tests are unchanged, except
that the joint maximum atom after conditioning is $\le e^{-J+4K}$.
Thus the mutual cap from the covariance inequality is
$O(q^{d+1}e^{4K})$. For high bins the forward scarcity probability
is $O(e^{D+10K-s-u})$ by variance, and the two high-rate
probabilities have the same bound with the corresponding point
label. They are negligible since both slots are high at the same
$u$. For reciprocal bins the low-mixture argument applies separately
to each bin in the prefix, losing at most $q^{-1/10}t$ per donor.
The second-kind sparse-set error is at most $e^{-10K}$ per slot.
All other validation errors sum to $o(t)$ as in the one-round note.

The binary output caps have size $e^{v+O(K)}$. The reverse chain
gives complementary endpoint labels $D-u$. Union the final bin
products and all full-flag successes to obtain the required common
domain of log size $J+C_0K$. Its constant is absolute since the
binary filter's cap is independent of its input size.

## 4. Pricing donor samples and closing the estimates

The binary filters use $O(qDK+(D/K)D^2\log\sigma)$ nats per
round by telescoping. Mixture and single endpoint tests can use
uncompressed labels throughout. Their total cost is
$O((D/K)D^2 q^{9/10})=o(td)$. For mutual tests use $O(qd)$ iid
flag samples per donor.

Initially pay $O(D)$ per such sample. Subsequently the donor law
is supported in the old common domain and has maximum atom
$\le e^{-J+4K}$. Use independent public uniform draws from the
old domain and uniforms on $[0,1]$ to rejection-sample this law.
Acceptance probability $e^{-\Delta-4K}$ is valid by the old
domain size. As in the binary note record just the index, truncating
at $e^{2(\Delta+4K)}$ trials and returning empty on failure. This
costs $O(\Delta+K)$ nats per sample with negligible aggregate error.
All old messages are retained, so the decoder knows this domain.
Fix public tables by averaging losses after each round.

The total message cost including labels is therefore
$$
 O\left(qDK_1+qdD\left(\frac{D}{K_1}
       +\frac{K_1}{K_2}+\frac{K_2}{K_3}\right)\right)+o(td)
 =O_M(td).
$$
Here $D/K_1=O(\sqrt\sigma)$ and both successive ratios are at most
$\sigma^{1/4}$. More precisely the displayed main term is at most
$O_M(td/C)$, with constants independent of $C,A$. The old messages
in (2) thus cost $O_M(t/C)+o(t)$ after division by $K\ge d$.

In the first round $P/K=O(qD^2/K_1)=O(qD\sqrt\sigma)$. In later
rounds $P/K=O_\eta(qD(K_{\rm prev}/K)^2)=O_\eta(qD\sqrt\sigma)$.
The temporary scan deletions in all rounds are also
$O_\eta(qD\sqrt\sigma)$. Consequently (2) and the exposure and
trimming bounds give total expected losses at most
$$
 .006t+O_\epsilon(\eta t)+O_{\epsilon,\eta,M}(t/C)+o(t).
$$
Choose $\epsilon$ first for the conflict tests, then $\eta$ small,
$M$ large and finally $C$ large. The expected remaining length
is at least $t/2$. Use the final common domain scan (2) in the
one-round note with $\Delta=C_0M\sigma$ to pay only $O_M(qd\sigma^2)$
additional nats beyond $(J+O(d))$ per slot. This is $O_M(td)$
since $d\ge\sqrt\sigma$. The entropy lower bound contradicts this
for sufficiently large $A$.

## 5. Remaining cost

Here the first message is kept so that the second round's raw
samples can be described from it. Its binary term $qDK_1$ and
the initial raw sample term $qdD^2/K_1$ balance at $K_1$ of order
$d\sqrt\sigma$. Improving that tradeoff requires reducing the
initial validation cost or avoiding retention of the first binary
description. This is a limitation of this proof.

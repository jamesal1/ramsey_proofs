# Using a density estimate in either color

[Technical notes](../README.md) · [Results and status](../../README.md) · 17 December 2026 archive


15 December 2026 · [Graph argument and score inequality](dense-ratio.md) · Checker · Runs

**Computer-assisted draft.** The natural log exponents obtained by the new calculation are
$$
\limsup_{s\to\infty}\frac{\log R(s,5s)}s\le 2.4131481421,\qquad
\limsup_{k\to\infty}\frac{\log R(k,k)}k\le 1.2322703910 .
$$
The second gives $R(k,k)\le 3.42901^k$ eventually. Indeed, with $z=242901/442901$, the lower sum $2\sum_{j=0}^{16}z^{2j+1}/(2j+1)$ for $\log(3.42901)$ exceeds $1.2322715$ by rational arithmetic. The original numerical comparison used $2.4375972984$ and $1.2346413411$ respectively. The application of the two-set score is a paper proof. The executable checks its numerical hypotheses.

## A degree step

Suppose every red–blue complete graph on $n$ vertices avoiding red $K_k$ and blue $K_l$, with red density at least $p<1$, has
$$
 \log n \le Uk+Vl+\epsilon(k+l)+C_\epsilon
$$
for every $\epsilon>0$, with $U,V\ge 0$ and $C_\epsilon$ independent of the targets. Then every avoiding graph, regardless of its density, satisfies the same asymptotic bound with coefficients
$$
  (U,\max\{V,-\log(1-p)\}).
$$

In fact, keep going to a blue neighborhood while the current red density is less than $p$ and at least two vertices remain. There is a vertex with more than $(1-p)(n-1)$ blue neighbors. Passing to that set decreases the blue target by one. After $h$ steps the residual order $m$ is positive, $h<l$, and reversing the inequalities gives
$$
  n\le (1-p)^{-h}(m+h).
$$
If $m>1$ apply the density hypothesis at $(k,l-h)$. A singleton satisfies the same bound after increasing $C_\epsilon$ to be nonnegative. Thus
$$
 \log n\le Uk+V(l-h)-h\log(1-p)+\epsilon(k+l)+C_\epsilon+\log(1+l).
$$
The last logarithm is absorbed in the arbitrary allowance. Interchanging colors gives the reversed coefficients. No global estimate of the remaining cases at a different ratio is needed for this step.

## Why the chosen ratio matters

For fixed first coefficient $a$, a pair of valid lines with coordinates $(a_1,b_1),(a_2,b_2)$, $a_1<a<a_2$, can be interpolated to a line at $a$. If $b_1>b_2$, the clique ratio $l/k$ where the two lines meet is $(a_2-a_1)/(b_1-b_2)$. This locates the region to refine. In the old calculation, at $a=1.06$ and $1.07$ the active ratios were about $2.24$ and $2.30$. The limiting intervals had lower endpoints $127/360$ and $125/360$ for red density. These observations guide the grid only.

In the reversed color order, $p=236/360$ gives $-\log(1-p)$ just below $1.066$. Consequently a density estimate there with blue coefficient up to this cost is particularly useful. The refined interval $230/360$ through $242/360$ brackets this choice. At ratio five, higher densities also matter. The larger weights let the bound place more emphasis on $X$ in $w\log|X|+\log|Y|$. The rules still evaluate the full interval of possible blue masses. No assumption on the actual ratio of the residual targets is used.

## How to replay the added steps

The first two phases of the executable reproduce the original calculation. Phase III retains the resulting global upper bounds and all 360 families of density bounds. In the code, a density estimate is stored in reversed coordinates $(V,U)$.

1. For a density $i/N$, `promote` rounds $a=-\log(1-i/N)$ upward and replaces the first coordinate by $\max(V,a)$. It also interpolates at $V=a$ before this replacement, since that may give a tighter price. Apply the degree step and include both color orders. Every point added is valid by itself.
2. `extendGrid` is the same variable-cost increment as in the [baseline](dense-ratio.md#variable-blue-costs-and-the-diagonal). Higher-density inputs may only come from bounds available before the call. The helper `strengthen` exports a result to higher densities by inclusion and promotes it only after completing the call. Repeating these operations uses a finite sequence of implications.
3. On the 360 grid use two passes up to weight $6.7$, then two up to weight $66$. At index $180$ the maximum is $0.83$ throughout. Revisit indices $230$ through $242$ at finer cost spacing. A geometric sequence of weights retains small increments near zero. The integer rules need only strict increase of the weights. Products use signed 128-bit intermediates.
4. Duplicate the bounds at index $i$ into $2i,2i+1$ on a grid of 720 intervals. Refine from $480/720$ down to $360/720$. Evaluate density $1/2$ a final time with 200 weights and 301 blue cost choices per weight. At least one color has density at least half, so a single line applies on the diagonal. This gives 1.2323530897 before the final refinement.

## Transfer from one affine estimate

For the last step it suffices to have
$$
 \log R(k,l)\lesssim 1.066 k+B l.
$$
The phase III price at 1.066 gives $B=0.3209118742$. The transfer program starts afresh with this plane, its color reversal and binomial estimates. It uses the same weight increment with initial pair coefficients $A_0=1.066$, $C_0=0$ and fixed $B$. It does not need the entire table of bounds from phase III.

Specifically, set $N=1200$. For $i=800,799,\ldots,601$ derive new planes at $i/N$ with 74 weights and 101 prices. Add them at that density and higher. Then use 465 weights and 566 prices at $600/N$. At each price, the first possible cutoff uses the blue-only rule, the last covers all blue masses, and every intermediate cutoff $j$ uses the local tangent on $[1-j/N,\mu]$ together with a previously proved plane at density $j/N$. If $1-j/N\ge\mu$ the blue-only argument suffices. The search evaluates the tangent only where needed. Both final choices bound the entire relevant interval. As in phase III, the minimum is over valid implications and does not rely on monotonicity of the search. The final two coefficients in each row below are in ordinary color order.

| Source of $B$ | $B$ | Red coefficient | Blue coefficient | Diagonal log exponent |
|---|---:|---:|---:|---:|
| Phase III | 0.3209118742 | 0.7601314925 | 0.4721388985 | 1.2322703910 |
| Conditional on Gu | 0.3200200000 | 0.7607380497 | 0.4709126340 | 1.2316506837 |

The independent row requires no other numerical Ramsey input. The second row assumes the uniform estimate with $B=0.32002$ listed in the [summary of Gu's v5 manuscript](https://teorth.github.io/optimizationproblems/constants/17a.html). Under that hypothesis it gives $R(k,k)\le3.4269^k$ eventually, since the first 17 terms of the same log series at $z=24269/44269$ give more than 1.231656. This is a conditional reduction of 0.000059406615862 from the diagonal exponent listed for Gu. The cited summary identifies the assumption. We have not verified Gu's derivation of that input or the status of any later improvement. Neither draft is a claim of priority.

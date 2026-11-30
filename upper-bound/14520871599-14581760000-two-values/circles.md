# Periodic consistency circles for the binary and three-price ceilings

Let $p=9133/43008$ be the certified uniform independent-pin score per input occurrence for the labelled parity graph, and let $1/3$ be its uniform odd-hub count per input occurrence. The following two terminal-expansion certificates give the hardness thresholds shown here. Each threshold excludes fixed guarantees strictly above its endpoint if $P\ne NP$.

| Input class | Period of gaps | Distinct checkers per contact | Expansion $\lambda$ | Differential ceiling |
| --- | --- | ---: | ---: | ---: |
| Two prices | 44544544544545 | $61/28$ | $20001/20000$ | $14520871599/14581760000$ |
| Three prices | 677 | $10/3$ | $767/500$ | $1621736621/1628741632$ |

The second construction uses the fixed palette $\{0,500,767\}$, obtained by scaling the physical rewards $\{0,2/\lambda,2\}$. Adding 767 to each edge gives the metric palette $\{767,1267,1534\}$. The first ceiling also transfers to the equally spaced ternary palette by the predecessor's single-edge perturbation.

## Terminal expansion

Let $g_1,\ldots,g_k$ be one listed period, with sum $g$ and minimum $g_*$. Each of two fixed cyclic orders has $q$ checker positions, where $q$ is a large multiple of $g$. Mark edges of each order at these repeated spacings. Subdivide each marked edge with one contact. The two circles together have $d=2kq/g$ contacts. Identify the checker positions of the two circles by a uniform bijection. The contacts of the two circles are distinct. A parallel edge from each circle counts as two wires. Every checker in this range of sizes has four incident physical wires, with multiplicities.

For all sufficiently large admissible sizes some identification has this property for every two-colouring: if $c$ is the smaller number of contacts of either colour, at least $\lambda c$ wires cross between the colours. We establish this by showing that the probability of any violation tends to zero.

### A cut witnessing failure

Consider all colourings of both checkers and contacts. Maximize $\lambda c$ minus the number of crossing physical edges, and then minimize the number $s$ of one-checkers. Complement symmetry gives $s\le q/2$. If a contact with equal-coloured neighbours disagrees with them, resetting the contact saves two crossings and changes $c$ by at most one. Both certificates have $\lambda<2$, so this cannot occur in such a cut. In a gap with checker endpoints of different colours there is precisely one physical crossing whatever colour the intervening contact takes. Hence the physical crossing count equals the underlying checker transitions $J$, summed over both circles. Write $T$ for the total number of marked gaps touching at least one checker of colour one. All one-contacts are in those gaps, so $c\le T$ and $c\le d/2$. A positive violation requires both $J<\lambda T$ and $J<\lambda d/2$. The constant checker word $s=0$ has $c=0$ after the resets.

Every one-checker has at most one incident physical boundary edge among its four wires. Indeed, flipping just this checker to zero and fixing all contact colours changes the crossing count by $4-2b$ if it had $b$ boundary edges. For $b\ge2$ this would preserve or increase the violation while decreasing $s$. In particular, a one-checker seeing two transitions across ordinary (unmarked) gaps of its own circle is forbidden. Mark every one-checker seeing exactly one such ordinary transition. Let $A_i$ denote the number marked in circle $i$. The two sets of marked checkers have to be disjoint under identification. This argument includes singleton one-runs: if both adjacent ordinary gaps change, the word is excluded. A singleton with only one ordinary boundary still cannot be paired to an ordinary-boundary checker from the other circle. Marked physical gaps are already accounted for in the cut argument. Leaving their possibly forced boundary endpoints out of the ordinary-boundary test only enlarges the set counted.

Given a pair of words each with $s$ ones, the probability that they describe the same checker colouring is $1/\binom qs$. Conditional on this event, the pairing between the two one-sets is uniform.

### Small checker sets

There are $r_i\ge1$ cyclic one-runs in word $i$ when $0<s<q$. Write $r=r_1+r_2$, so $J=2r$. A run of length $h$ touches $h+1$ consecutive gaps, at most $1+\lfloor h/g_*\rfloor$ of which are marked. The latter quantity is at most $1+(h-1)/(g_*-1)$: if $h\ge g_*$, use $h/g_*\le(h-1)/(g_*-1)$, and otherwise the floor vanishes. Each circle contains $s$ one-checkers. It follows that $T\le r+(2s-r)/(g_*-1)$, and any violation has

$$
 r/s<t=\frac{2\lambda}{2(g_*-1)-\lambda(g_*-2)}<1.
$$

Put $x=s/q$. For a specified number $a$ of runs, the number of circular words on labelled positions is $\frac{q}{q-s}\binom{s-1}{a-1}\binom{q-s}{a}$, by enumerating an initial run boundary and the positive compositions of the two colours. For fixed $r_1,r_2$, their product is at most $4\cdot4^s(2eq/r)^r$. Here $q/(q-s)\le2$, $\binom{q-s}{a}\le(eq/a)^a$, and $r_1^{r_1}r_2^{r_2}\ge(r/2)^r$. Also

$$
 \binom qs\ge\frac{1}{es}\left(\frac{e(1-x)}{x}\right)^s,
$$

since each numerator factor is at least $q(1-x)$, and $\log(s!)\le\int_1^s\log y\,dy+\log s=s\log s-s+1+\log s$. Dividing the word count by this lower bound, and using $5/2<e<3$, bounds the expected number of compatible pairs at these run counts by

$$
 4es\left[\frac{8}{5(1-x)}(6/t)^t x^{1-t}\right]^s.
$$

In this step $(2e/v)^v x^{1-v}$ increases for $0<v\le1$, as follows by logarithmic differentiation. The bracket increases in $x$. For each certificate the verifier checks at its first positive endpoint $x_0$, by raising to the denominator of $t$, that the bracket is strictly less than one. There are at most $s^2$ choices of the run counts. For fixed $s$, as $q\to\infty$ the bound tends to zero. For all $s/q\le x_0$ it is dominated by a summable geometric bound times $4es^3$. Thus the total expected number of small witnesses tends to zero.

### Hypergeometric estimate

For $x_0\le x\le1/2$ place the fraction $A_1/s$ in one of the certificate intervals $[l,h]$. Let $r_0$ be the supplied rational with $0<r_0\le1-l$. When $l=0$ the verifier requires $r_0=1$ and uses the trivial disjointness bound. Otherwise put $p_0=1-r_0$. The conditional probability of disjointness of the two marked sets is bounded by

$$
 (s+1)e^{sD(l\Vert p_0)}r_0^{A_2},\qquad
 D(l\Vert p_0)=l\log(l/p_0)+(1-l)\log((1-l)/r_0).
$$

For $a=A_1$ with $a/s\ge p_0$, successively exposing the $A_2$ positions without replacement gives probability at most $(1-a/s)^{A_2}\le r_0^{A_2}$. If the sets exceed available capacity the desired probability is zero. For $l\le a/s\le p_0$, sample each of the $s$ positions independently with probability $p_0$. Its subset is uniform conditional on size $a$, and the unconditional probability of avoiding the second marked set is $r_0^{A_2}$. The probability of size $a$ is at least $e^{-sD(a/s\Vert p_0)}/(s+1)$. This follows by changing from the Bernoulli parameter $a/s$, under which $a$ is a mode and has probability at least $1/(s+1)$. Finally $D(a/s\Vert p_0)\le D(l\Vert p_0)$ because this divergence decreases on $[0,p_0]$. This proves the displayed bound with integral set sizes, including either value of $A_2$ at its extremes.

### Exact transfer and existence

Choose the positive rational node prices $z_1,z_2$, tilts $\ell,\mu\ge1$, and boundary price $u>0$ from the box. A violating pair has weight at least one under the factors $\ell^{\lambda d/2-J}\mu^{\lambda T-J}$. In the transfer charge $1/(\ell\mu)$ per transition and the certified rational $c_\mu\ge\mu^\lambda$ per touched marked gap. Let $j$ count the ordinary transitions incident to the central checker in a word window $(a,b,c)$. The transfer from $(a,b)$ to $(b,c)$ is zero for $b=1,j=2$. Otherwise multiply $z^c$, the transition factor if $b\ne c$, the touched-gap factor if gap $bc$ is marked and $b\lor c$, and the boundary price if $b=1,j=1$. Use boundary prices $u$ in the first circle and $r_0$ in the second. The interval extraction costs at most $u^{-sv}$, with $v=l$ for $u\ge1$ and $v=h$ for $u<1$.

For each gap length $j$, take $j-2$ ordinary-to-ordinary steps followed by ordinary-to-marked and marked-to-ordinary steps. Their consecutive products over the declared period form a four-state nonnegative matrix. The trace of its $(q/g)$-th power sums the weights of circular words. The reverse loop in the verifier applies the forward-ordered product to a column vector. Each box supplies a positive rational vector for each circle. Given $Pv\le Rv$ coordinatewise, the operator norm for the weighted maximum norm is at most $R$, hence the trace is at most $4R^{q/g}$. Call these two certified bounds $R_1,R_2$.

Combining the two traces, the disjointness estimate, the factors $z_i^{-s}$ for selecting the right number of ones, and $\binom qs\ge e^{q[-x\log x-(1-x)\log(1-x)]}/(q+1)$, the expected number in a box at fixed $s$ is at most $16(s+1)(q+1)e^{qF(x)}$, where

$$
 F(x)=\frac{\log R_1+\log R_2+k\lambda\log\ell}{g}
 -x\log(z_1z_2)-xv\log u+xD(l\Vert p_0)+x\log x+(1-x)\log(1-x).
$$

Set the divergence term to zero when $l=0$. The positive sign before the divergence accounts for conditioning the hypergeometric event. For each box this function is convex in $x$, so its endpoint values bound the whole rectangle. The verifier checks both endpoints with rational upper bounds on logarithms. Specifically, it reduces the argument to $[1,2]$ and uses $y=(x-1)/(x+1)$, the first 18 terms of $2\sum_{j\ge0}y^{2j+1}/(2j+1)$, and an explicit geometric remainder. On each vertical slice between adjacent horizontal-coordinate breakpoints it verifies that the intervals in the other coordinate cover $[0,1]$. A finite cover and its strictly negative maximum give an exponentially decaying bound after summing over at most $q$ sizes. Together with the small-set argument this proves the required existence.

At each fixed source tolerance the number of occurrences per source variable is bounded, as in the preceding bounded-occurrence reduction. Repeat all signed blocks by one sufficiently large common constant multiple making the wheel sizes admissible. Every required template can be selected deterministically by enumerating checker bijections and all cuts, with the contact labels included. One can enumerate increasing common repetition factors and finite template tables until all required sizes have good templates. Eventual existence for all large admissible sizes guarantees termination. The time for this stage is independent of the source input length at fixed tolerance.

## Exact certificates

The binary proof uses 517 boxes covering $[10^{-3},1/2]$ in the first coordinate. The three-price proof uses 237 boxes starting at $10^{-7}$. Each certificate begins with the gap period, expansion and integer scale. Each data row gives the two coordinate intervals, seven scaled rational parameters and two positive integer vectors of length four. With the corresponding pin mean, the checker also recomputes the two ceiling formulas. The one-sided logarithm estimates and the rectangle coverage use exact arithmetic. [Verifier](verify_wheel.py) · [Binary certificate](expansion_certificate.txt) · [Three-price certificate](../1621736621-1628741632-three-values/expansion_certificate.txt)

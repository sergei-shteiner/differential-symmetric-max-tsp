# A contact every five checkers gives a ceiling of 461/462

A deterministic polynomial-time guarantee strictly above **461/462** for differential symmetric Max-TSP would imply **P = NP**. The hard instances can use binary weights. The [three-weight transfer](../485-486-three-price-embedding/hardness.md) gives the same ceiling for any three prescribed distinct rational weights, including genuinely ternary metric lengths 1, 2, 3. The proof uses the regular-XOR source and symmetric tour gadget in [Liu, Spalding-Jamieson and Zheng, Appendix A](https://arxiv.org/html/2611.09421#A1).

Place one contact in every fifth checker gap on a circle with $m=5d$ checkers, for every sufficiently large even $d$. Add a uniform perfect matching of the checkers. This note proves that a simple wheel exists in which every cut separates at least as many edges as the number of contacts on the smaller contact side. The total-to-contact density is exactly six.

## Choosing the orientation of a canonical cut

We use the [cut and short-run arguments of the 73/12 construction](wheel73.md#the-canonical-cut-and-forbidden-matching-endpoints). Write $s$ for the number of one-checkers. On the checker circle let $J$ be the number of colour transitions, $b$ the number of crossing matching edges, and $p_{ii}$ the number of marked gaps with both checkers of colour $i$. For any choice of checker colours the best possible deficiency over contact colours is $D=C-J-b$, where $C=\min(d/2,d-p_{00},d-p_{11})$. First maximize $D$, then minimize $J$, then minimize $b$. Call all checker words achieving this same ordered triple optimal. All such words have the same $C$. Each transition has a distinct endpoint on each side because singleton runs are impossible. Both endpoints are forbidden as crossing matching endpoints. Runs of lengths two, three and four satisfy the additional restrictions in the linked construction.

A word is *center* if both $p_{00}$ and $p_{11}$ are strictly below $d/2$. Choose the canonical optimum in either of the following ways.

* If there is a center optimum, choose one with the fewest one-checkers among center optima. Its complement is among the candidates, so $s\le m/2$. Let $U$ be the set of one-coloured ends of **ordinary**, unsubdivided checker transitions. No two vertices of $U$ form an internal matching pair. If two such vertices were paired and nonadjacent, flip both to zero. The matching cost stays the same. Each has an equal and an opposite checker neighbour, so the nonadjacent flips leave $J$ unchanged. Any marked gap affected had two one-checkers and now has different colours. Neither $p_{ii}$ increases. The resulting word is still center with the same triple and two fewer one-checkers. If the vertices were adjacent, they would constitute a length-two one-run, which the center restrictions already exclude.
* If there is no center optimum, consider all pairs $(w,P)$ where $w$ is an optimal checker word and $p_{PP}\ge d/2$ in $w$. Every optimum has at least one such colour. Choose a pair with the fewest checkers of colour $P$. Simultaneously complementing the word and renaming $P$ preserves this count, so we can arrange $s\le m/2$. If at least three marked gaps are mixed, then $p_{1-P,1-P}\le d/2-3$. Let $U$ be the $P$-coloured ends of **all** checker transitions. No two of them can form an internal matching pair. A pair of adjacent ends would form a forbidden length-two $P$-run. For a nonadjacent matching pair flip its two vertices to $1-P$. Again $J$ and $b$ stay fixed. Now $p_{PP}$ cannot increase and the other count increases by at most two, remaining strictly below $d/2$. Thus $C$ cannot fall. If $C$ increased, $D$ would improve. Otherwise the new word is optimal, and the assumed absence of center optima forces $p_{PP}\ge d/2$ in the new word. This gives an eligible pair with two fewer $P$-checkers.

The remaining case has no center optimum and its chosen word has at most two mixed marked gaps. It requires no restriction on internal matching pairs. It can use the **tie** transfer from the previous proof, with at most two exceptional five-step blocks. At ordinary blocks no marked transition occurs. A run of length two terminating there can touch only that block's marked gap. It cannot touch the mark at either boundary of the run because this would make a marked transition. Thus its internal gap must be marked, precisely the tie rule. The restrictions on the extra forbidden endpoints used in the tie transfer are valid for every colour when there is no mark, and in runs of length at most three even with a mark. In each exceptional block admit all paths with a fixed finite dominating matrix. At most $O(d^2)$ choices of the exceptional blocks suffice. If $Pw\le Lw$ for the ordinary five-step transfer and $Bw\le Mw$ for the dominating block, a product containing $j\le2$ exceptional blocks has trace at most $10L^{d-j}M^j$. The exponent per checker is unchanged. The contact tilt for this case is the general tilt valid for all words. Certificate rows called *plain* use only universal short-run restrictions and require no restriction on internal matching pairs.

## Conditioning on both kinds of matching restriction

Condition first on a fixed word and $b$. The crossing endpoint sets on the two sides are independent uniform $b$-subsets. Conditional on those sets, and independently of the bijection between them, the unused vertices on either side carry uniform internal perfect matchings. This follows by counting the completions for each choice of the two subsets. On each side there are $F_i=J+e_i$ specified forbidden crossing endpoints, where $e_i$ counts the extra interior checkers of short runs from the 73/12 proof. These sets depend only on the word and the branch.

Consider one side with $n$ vertices. The probability of avoiding its specified $F$ vertices is zero if they cannot all be avoided. Otherwise the factors are $1-b/(n-i)$ for $0\le i<F$. If $b<n$, division by $1-b/n$ gives
$$
 1-\frac{bi}{(n-i)(n-b)}\le \exp\!\left(-\frac{bi}{n(n-b)}\right).
$$
The case $b=n>0$ with $F>0$ has probability zero. Set $x=s/m\in[l,R]$ and $b/m\in[p,q]$. When $p<R$, use
$$
 k_1=\frac{p}{R(R-p)},\quad k_0=\frac{p}{(1-l)(1-l-p)},\quad
 \gamma=1-\frac{p(1-p)}{R(1-R)} .
$$
These constants give $b/[n(n-b)]\ge k_i/m$ on their respective sides. For a boundary transition, $(1-b/s)(1-b/(m-s))\le\gamma$. For each additional forbidden one and zero the respective factors are bounded by $h_1=1-p/R$ and $h_0=1-p/(1-l)$. Applying the correction to the **whole** forbidden set on each side gives an extra factor $\exp[-k_i F_i(F_i-1)/(2m)]$. With $T=13/200$ it is at most
$$
 e^{k_i/2}\exp(m k_iT^2/2)(1+k_iT)^{-F_i},
$$
by completing the square, $F_i\le m$ and $1+t\le e^t$. Thus the transition factor is $\gamma/[(1+k_1T)(1+k_0T)]$ and the extra interior factors are $h_i/(1+k_iT)$. When $p\ge R$ use $k_0=k_1=0$, $\gamma=(1-2p)^2$, $h_1=1-2p$ and the same $h_0$ as before. Feasible points there force $b=s$, so every nonconstant witness has probability zero.

In a branch with an internal-pair restriction, every vertex of $U$ has already survived as a noncrossing endpoint. Let $N$ denote the number of unused vertices of its side, equal to the side size minus $b$. Write $t=|U|$. In the uniform perfect matching of these $N$ vertices we require no pair joining two of the $t$ specified vertices. If $2t>N$ this is impossible. Otherwise expose these $t$ vertices in order, conditional on all previous partners belonging to their complement. The successive factors are $1-(t-i-1)/(N-2i-1)$. Their product for $t>0$ is at most
$$
 \exp[-t(t-1)/(2N)]
 \le e^{1/2}\exp(N\tau^2/2)(1+\tau)^{-t},\qquad \tau=1/10 .
$$
The first bound uses $N-2i-1\le N$ and $1-z\le e^{-z}$. The second uses $t/N\le1$ and completes the square. The last bound also holds for $t=0$, including $N=0$. Thus charge a factor $(1+\tau)^{-1}$ at every ordinary switch in center and every switch in a major branch. The additional exponent per checker is at most $\max(0,S-p)\tau^2/2$, where $S=R$ on the one side and $S=1-l$ on the zero side. Use $\tau=0$ in tie and plain branches.

## Certificate and differential gap

The [exact rational verifier](direct_wheel6.py) checks [231 rows](direct_wheel6_rows.py) covering the four branches for $1/10000\le x\le1/2$, $0\le b/m\le1/10$. The checker uses the ten-state transfer from the [73/12 proof](wheel73.md#the-transfer-for-each-rectangle), now with a single five-step block. In its formula for $F(x)$ the period terms become $\log L/5-\log(ua)/10$. The corrections are $(k_0+k_1)T^2/2+\max(0,S-p)\tau^2/2$. The other tilted-matching, entropy and checker-count terms are unchanged. On all 462 rectangle endpoints the upper bound is strictly below $-1/100000$. The largest upper bound rounded upwards is $-14/1000000$. Convexity extends each pair of endpoint bounds throughout its interval. Polynomial factors from summing over checker sizes and exceptional blocks do not change convergence to zero. A violating cut has $b/m<d/(2m)=1/10$.

The [small-set bound](../497-498-alternating-wheel/WHEEL.md#small-checker-sets) covers $0<s/m\le1/10000$, because the spacing is five. Simplicity fails only if an ordinary checker edge is duplicated by the matching, with probability at most $(m-d)/(m-1)$ by the union bound. Thus the probability of simplicity is bounded away from zero while failure of expansion tends to zero.

With wheel density six the tour city count is $N/E=36\cdot6+15+9/d+1/E=231+9/d+1/E$. For every fixed $\alpha>461/462$, the strict inequality $231(1-\alpha)<1/2$ permits the source error, the inverse regular occurrence count and the inverse instance size to be taken sufficiently small in that order. The [existing gap conversion](wheel31.md#converting-the-gap) then distinguishes source YES and NO instances.

Run `python3 -B upper-bound/461-462-uniform-wheel/direct_wheel6.py` from the repository root. This certificate uses exact rational arithmetic for the transfer and logarithm enclosures. The internal-pair argument and the reduction above are mathematical proofs in prose. The [Lean endpoint theorem](direct_endpoints.lean) covers the checker-boundary flip used before imposing the additional internal-pair restriction.

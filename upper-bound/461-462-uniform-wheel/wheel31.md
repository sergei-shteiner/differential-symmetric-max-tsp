# A five-contact period and the ceiling 2377/2382

In the one-circle regular-XOR construction, mark checker gaps with successive spacings $(5,5,5,5,6)$ and repeat this period $r$ times, with $r$ even. Subdivide marked gaps with contact vertices and add a uniform perfect matching of the $m=26r$ checkers. There are $d=5r$ contacts, for a total-to-contact density of $31/5$. For every sufficiently large even $r$ there exists a simple wheel whose every cut has at least as many crossing edges as there are contacts on its smaller contact side.

Inserting this wheel in the [regular-XOR to symmetric tour reduction](https://arxiv.org/html/2611.09421#A1) gives a limiting city count per source equation of $36(31/5)+15=1191/5$. The limiting YES/NO gap in tour reward per equation is $1/2$. Thus a deterministic polynomial-time algorithm guaranteeing differential ratio strictly above $1-5/2382=2377/2382$ would imply $P=NP$. This is an upper bound on achievable differential approximation. It applies to binary prices and, by the [ternary transfer](../485-486-three-price-embedding/hardness.md), to three prescribed distinct prices, including the genuinely ternary metric $(1,2,3)$ family. The proof uses the regular-XOR hardness and symmetric tour gadgets as external inputs.

## Choosing a witness

For a fixed checker colouring let $J$ count colour changes around the checker circle, ignoring the subdividing contacts, and let $b$ count changes across matching edges. Let $p_{00}$ and $p_{11}$ count marked gaps whose two checkers are both zero or both one. On any cut define its deficiency as the smaller contact count minus the total number of crossing edges.

The maximum deficiency for these checker colours is exactly
$$
D=C-J-b,\qquad C=\min\{d/2,d-p_{00},d-p_{11}\}.
$$
A contact opposite two equally coloured neighbours can be recoloured to their colour. This saves two crossings while changing the smaller contact count by at most one. At a marked gap with distinct checker colours either contact choice costs exactly one crossing. Consequently the feasible counts of one-coloured contacts at minimum circle cost are all integers between $p_{11}$ and $d-p_{00}$. Taking the best of these gives $C$ since $d$ is even.

If a violating cut exists, maximize $D$ over checker colours and break ties by minimizing $J$. Both quantities are invariant under complementation, so we may assume that the number $s$ of one-coloured checkers is at most $m/2$. Two restrictions on the cyclic checker word follow.

* An isolated bit, in a cyclic triple $010$ or $101$, is impossible even next to a contact. Flipping that checker saves two changes in $J$ and increases $b$ by at most one. At most one marked gap touches the checker, so $C$ falls by at most one. This would give no smaller deficiency and strictly smaller $J$.
* A run of exactly two equal bits, $0110$ or $1001$, is impossible if all three intervening gaps are ordinary. Flipping the two middle checkers saves two changes in $J$, increases $b$ by at most two and leaves $C$ unchanged.

Choose contacts realizing $D$. At any checker, at most one of the three incident edges crosses, because flipping the checker with all contacts fixed would otherwise strictly increase the deficiency. In particular the $j$ ordinary crossing checker edges have distinct endpoints on each side, and none of those endpoints can lie on a crossing matching edge. All of these statements hold also for the regular multigraph before simplicity is imposed.

## Transfer on the surviving words

In a row of the certificate take a rectangle $x=s/m\in[l,r']$ and $b/m\in[p,q]$, and rational parameters $0<u<1$, $1\le a\le1/u$, $v,y,z>0$. Put $h=\log a/\log(1/u)\in[0,1]$. For a contact count $c$, the bound $\min(c,d-c)\le hc+(1-h)d/2$ gives the common factor $(ua)^{-d/2}$. Maximizing $u^{\text{circle crossings}-hc}$ over each contact individually gives an ordinary checker step $i\to f$ weight $z^f u^{[i\ne f]}$, and a marked step weight $z^f u^{[i\ne f]}a^{[i\lor f]}$.

Conditional on crossing count $b$, the endpoints of the $b$ crossing matching edges are independent uniformly random $b$-subsets on the two sides. The probability of avoiding the $j$ specified endpoints on both is at most
$$
\left((1-b/s)(1-b/(m-s))\right)^j
\le(1-2b/m)^{2j}\le (1-2p)^{2j}.
$$
If there are too few eligible endpoints the conditional probability is zero. The first bound follows by exposing the forbidden vertices successively. This accounts for the additional factor $\gamma^{[i\ne f]}$ on **ordinary** steps only, where $\gamma=(1-2p)^2$.

The six states are the triples in $\{0,1\}^3$ other than $010,101$. On reading bit $f$, state $(a_0,b_0,c_0)$ shifts to $(b_0,c_0,f)$ when the latter is allowed. Reject a step also when the four bits form $0110$ or $1001$ and the current and two previous gaps are ordinary. At position $i=0$ within a gap block use the marked step; at $1\le i<g$ use the ordinary step. The extra four-bit rejection begins at $i=3$. Form $P$ by multiplying in order the step matrices for the five spacings. The trace of $P^r$ sums each admissible indexed cyclic checker word with its intended weight exactly once, as the consecutive triples overlap including at closure. A positive vector $w$ with $Pw\le Lw$ gives $\operatorname{tr}(P^r)\le6L^r$.

Put $t=p$ if $v\ge1$ and $t=q$ otherwise. Multiplying the matching weight of any configuration in the rectangle by $v^{b-tm}\ge1$ allows the remaining crossing-count restriction to be dropped. The unrestricted matching moment is bounded by
$$
\frac{(1+2uvy+y^2)^{m/2}}{y^s\binom ms}.
$$
This follows by taking the coefficient of degree $s$ over a fixed matching whose pairs contribute $1,2uvy,y^2$ as their selected endpoint count varies. The forbidden-endpoint factor was applied conditional on $b$ before this relaxation. Using $\binom ms\ge \exp(mH(x))/(m+1)$, the probability of a canonical violating witness at a fixed size and in that rectangle is at most $6(m+1)\exp(mF(x))$, where
$$
F(x)=\frac{\log L}{26}-\frac{5\log(ua)}{52}
+\tfrac12\log(1+2uvy+y^2)-x\log(zy)
+x\log x+(1-x)\log(1-x)-t\log v.
$$

The [standard-library checker](wheel31.py) checks each of the [29 rational witnesses](wheel31_rows.py) independently. It uses positive rational vectors for the matrices and enclosing rational series for logarithms. The rectangles cover $[1/10000,1/2]\times[0,1/10]$; a violating witness necessarily has $b/m<d/(2m)=5/52<1/10$. Convexity of $F$ makes the two endpoint upper bounds sufficient throughout each row. The largest of the 58 upper bounds rounds up to $-129/10^6$. Summing over at most $m+1$ sizes and all 29 rectangles gives probability tending to zero.

For $0<s/m\le 1/10000$ use the [small-set estimate](../497-498-alternating-wheel/WHEEL.md#small-checker-sets), which requires spacing at least five. With no selected checkers there is no violating cut. The probability of simplicity is at least $(d-1)/(m-1)$ by a union bound on ordinary checker edges duplicated in the matching. This tends to $5/26>0$. Hence there is a simple expander for every sufficiently large even $r$.

## Converting the gap

For $E$ source three-variable equations there are $3E/d$ wheels. Each has $31r$ circle equations and $13r$ matching equations, so there are $132E/5$ binary equations. The tour gadget has $N=(1191/5+9/d)E+1$ cities. A YES instance has a tour of reward at least $N-e$; in a NO instance every tour has reward at most $N-E/2+e$. The majority-rounding and encode/decode argument is the [one used for the previous wheel](../485-486-three-price-embedding/wheel19.md#conversion-to-the-tour-gap).

For any fixed rational $\alpha>2377/2382$, $(1-\alpha)1191/5<1/2$. Choose a source error fraction $e/E$ sufficiently small, then a sufficiently large occurrence count $d$ divisible by ten, then $E$ large enough. These choices give $(1-\alpha)N+(1+\alpha)e<E/2$. On YES instances a differential solver returns reward at least $\alpha(N-e)$ because the minimum is nonnegative. This exceeds the NO ceiling, deciding the external NP-hard promise problem. The fixed wheel can be found by finite search independent of $E$. A stronger real guarantee also implies a rational guarantee between it and the threshold.

## Verification boundary

[The Lean 4.14 certificate](Wheel31.lean) independently checks the rectangle partition, the 29 scaled-integer matrix–vector inequalities, and the signs of all 58 endpoint expressions as integer-power inequalities after clearing denominators. The Python checker separately bounds logarithms by rational intervals. Run `python3 -B upper-bound/461-462-uniform-wheel/wheel31.py` from the repository root. To check the Lean file with no Mathlib dependency, first compile [WheelEntropy.lean](../497-498-alternating-wheel/WheelEntropy.lean) to an empty directory and include that directory on `LEAN_PATH`. The characterization of the canonical cut, probabilistic assembly and use of the published complexity interface are proved in prose.

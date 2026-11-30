# A wheel of density 73/12 and the ceiling 467/468

For complete symmetric Max-TSP, a deterministic polynomial-time algorithm guaranteeing any differential ratio strictly above **467/468** would imply **P=NP**. The reduction already works on binary inputs. The [previous ternary reduction](../485-486-three-price-embedding/hardness.md) preserves this ceiling for any fixed three distinct rational prices, including metric lengths 1, 2, 3 with a positive fraction of edges of each price. The result uses the external regular-XOR hardness and symmetric tour gadget in [Liu, Spalding-Jamieson and Zheng, Appendix A](https://arxiv.org/html/2611.09421#A1).

Use eleven checker spacings of length five followed by one of length six. Repeat the period $r$ times, for $m=61r$ checker vertices and $d=12r$ contact vertices, and choose every sufficiently large even $r$ so the perfect matching exists. We show that with positive probability the matched circle is simple and every cut has at least as many crossing edges as the smaller number of contacts on either side.

## The canonical cut and forbidden matching endpoints

Use checker bits, $p_{00},p_{11}$ for the counts of marked gaps of the two equal types, $b$ for crossing matching edges, $J$ for transitions between consecutive checker bits before subdividing marked edges, and
$$ C=\min\{d/2,d-p_{00},d-p_{11}\}. $$
The largest deficiency realizable by choosing the contact bits is $D=C-J-b$ as proved in [the five-contact construction](wheel31.md#choosing-a-witness). Among checker words maximizing $D$, minimize $J$, and among the remaining words minimize $b$. The three quantities are unchanged by complementation, so take the number of selected checkers $s\le m/2$.

A checker flip can change $C$ by at most one, since at most one marked gap touches that checker. The single-bit runs $010$ and $101$ are impossible by the earlier argument. Now each checker on a colour transition has one equal and one opposite checker neighbour. Flipping it leaves $J$ unchanged. If it lay on a crossing matching edge, flipping it would decrease $b$ by one, so $D$ would not decrease. This contradicts the three-level choice. Consequently **both endpoints of every checker transition** are forbidden as endpoints of crossing matching edges, including at marked gaps. There are exactly $J$ distinct such checkers on each side.

Consider a whole monochromatic checker run of length $k\in\{2,3,4\}$, and let $t$ of its vertices lie on crossing matching edges. Flipping the run lowers $J$ by two. The matching crossing count increases by at most $k-2t$: each old crossing incident to the run joins the outside and disappears, and a matching edge internal to the run contributes no actual change. The $k+1$ gaps touching the run contain at most one mark because successive marked gaps are separated by at least five steps.

* If none of those gaps is marked, $C$ does not change. Thus the canonical choice requires $k-2t>2$. In particular $k=2$ is impossible, and $k=3,4$ force $t=0$.
* If the run touches one marked gap, $C$ can fall by at most one. We must have $k-2t>1$. In particular every run of length two or three still has $t=0$.
* If $C$ cannot fall when the run is flipped, the stronger first bound holds even with a mark.

There are four exhaustive cases for using the last statement. The names correspond to the certificate data.

1. **Center** means both $p_{00},p_{11}<d/2$. They are integral, so after any such run flip both counts are at most $d/2$ and $C$ remains $d/2$. The stronger bounds apply to both colours.
2. **Major 0** means $p_{00}\ge d/2$ and $p_{11}<d/2$. Then $C=d-p_{00}$. Flipping a zero run decreases or preserves $p_{00}$, and leaves $p_{11}\le d/2$. Hence $C$ cannot fall on that flip. The stronger bounds apply to zero runs.
3. **Major 1** is the colour reversal and the stronger bounds apply to one runs.
4. **Tie** means $p_{00}=p_{11}=d/2$. There are no marked checker transitions. In particular a surviving run of length two must have its *internal* gap marked. If its two boundary gaps and its internal gap were ordinary it would be forbidden, while a marked boundary gap would be a marked transition.

A row denoted **plain** uses only the restrictions valid in all four cases. For every word in a given case the forbidden sets just constructed depend solely on the checker word and the case, regardless of which matching is sampled. Some additional vertices might also be forbidden. We only count those specified above.

## Sampling without replacement

Write $x=s/m$ and take a certificate rectangle $l\le x\le R$, $p\le b/m\le q$. Conditional on $b$ and the checker word, the sets of crossing matching endpoints on the two sides are independent uniform subsets of size $b$. This follows by counting completions for any pair of endpoint sets, as in [the original matching argument](../2449-2454-wheel/WHEEL64.md#the-new-restriction-on-witnesses). If too few vertices are available the conditional event is empty.

First expose just the $J$ forbidden boundary vertices on each side. On a side of size $s$ the probability of avoiding them is
$$ \prod_{i=0}^{J-1}\left(1-\frac{b}{s-i}\right)
\le (1-b/s)^J \exp\left(-\frac{bJ(J-1)}{2s^2}\right). $$
For positive feasible probabilities and $s>b$, divide each factor by $1-b/s$ and use $1-bi/((s-i)(s-b))\le\exp(-bi/s^2)$. The other side has the same bound with $m-s$ in place of $s$. The only canonical words of interest have $0<s<m$ and $J>0$. If $b=s$ avoidance has probability zero.

For $p<R$ put
$$ \gamma=1-\frac{p(1-p)}{R(1-R)},\qquad
K=p\left(R^{-2}+(1-l)^{-2}\right). $$
The product $(1-b/s)(1-b/(m-s))$ is at most $\gamma$ because $b/m\le 1/2$, $b/m\ge p$ and $x(1-x)\le R(1-R)$ on $x\le1/2$. The two exponential corrections give the factor $\exp[-KJ(J-1)/(2m)]$. Put $T=13/200$. Completing the square and using $J\le m$ gives
$$
\exp[-KJ(J-1)/(2m)]
\le \exp(K/2)\exp(mKT^2/2) (1+KT)^{-J}.
$$
Thus each crossing pays $G=\gamma/(1+KT)$, with a constant prefactor $\exp(K/2)$ and a per-checker exponent correction $KT^2/2$. On rectangles with $p\ge R$ the checker instead safely takes $K=0$ and $\gamma=(1-2p)^2$.

Every further specified forbidden one vertex costs at most $e_1=1-p/R$ if $p<R$, and at most $1-2p$ otherwise. Each further specified forbidden zero vertex costs at most $e_0=1-p/(1-l)$. These bounds follow by continuing the same exposure on each side after the first $J$ vertices. For every short run on which all matching endpoints are forbidden, its two end vertices were already charged. Only its $k-2$ interior vertices require these additional factors. Interiors from different monochromatic runs are disjoint.

## The transfer for each rectangle

Use positive rational parameters $u,a,y,z,v$ with $u<1$. In a major case require $a\ge u$. If $P$ is the count of marked gaps with **both** endpoints of the preferred colour, then $P\ge d/2$ and $C=d-P$. The contact contribution satisfies
$$ u^{-C}=u^{-d+P}\le(ua)^{-d/2}a^P. $$
This follows by multiplying the left-hand side by $(a/u)^{P-d/2}\ge1$, including in the equality case $P=d/2$.

In all other cases require $1\le a\le1/u$ and use the contact bound from the earlier construction,
$$ u^{-C}\le(ua)^{-d/2}a^{d-p_{00}}. $$
Indeed $h=\log(a)/\log(1/u)$ belongs to $[0,1]$ and $C\le (1-h)d/2+h(d-p_{00})$.

There are ten states $(f,k)$ where $f$ is the latest checker bit and $k\in\{1,2,3,4,5\}$ is the current run length capped at five. At a stay, increment and cap $k$. At a switch, reject length one and all forbidden runs from the case table, apply the boundary weight $uG$, and multiply by $e_f^{k-2}$ whenever $k=2,3,4$ and that entire run has forbidden matching endpoints. The state resets to the new colour and length one. Every newly read one carries $z$. At a marked gap apply the factor $a$ on the events specified by the two displayed contact bounds. In the tie case reject a marked transition. No bound requires the exact length once a run reaches five.

At step $i=0$ in each block the just-traversed gap is marked. At a switch terminating a run of $k\le4$, the run touches a mark precisely when its current block position is at most $k$. This follows because the $k+1$ gaps include the current boundary and the one $k$ steps back. In the tie branch a length-two run has its internal gap marked exactly at position one. These rules also apply across period boundaries.

Let $P_*$ be the product of the step matrices for the full 61-step period. The trace of $P_*^r$ sums the indexed cyclic checker words allowed by these rules, with the prescribed weights. Each nonconstant word determines its compatible states uniquely by its most recent switch, including at wraparound. Constant words remain at capped length five. Words in a case can only contribute to its transfer if they satisfy the case restrictions. Overcounting other words is harmless because all weights are nonnegative. A vector $w>0$ satisfying $P_*w\le Lw$ gives $\operatorname{tr}(P_*^r)\le10L^r$.

As before, put $b_* = p$ if $v\ge1$, and $b_*=q$ otherwise. The residual crossing-count restriction is removed by multiplying by $v^{b-b_*m}\ge1$ and using the matching moment bound from [the five-contact construction](wheel31.md#transfer-on-the-surviving-words). For a fixed size $s$, in the appropriate rectangle and case, the probability of a deficient canonical witness is at most $10e^{K/2}(m+1)\exp(mF(x))$, where
$$
 F(x)=\frac{KT^2}{2}+\frac{\log L}{61}-\frac{6\log(ua)}{61}
 +\tfrac12\log(1+2uvy+y^2)-x\log(zy)
 +x\log x+(1-x)\log(1-x)-b_*\log v.
$$

The [exact Python checker](wheel73.py) verifies [159 rational rows](wheel73_rows.py), checks coverage separately for all four cases, and proves $F(x)<-1/100000$ at all 318 endpoints. The largest verified upper bound rounds upwards to $-14/10^6$. Convexity gives the bound on each closed interval, and $b/m<d/(2m)=6/61<1/10$ on every violating cut. Summing the finitely many row bounds over the $O(m)$ sizes gives $o(1)$. The [small-set estimate](../497-498-alternating-wheel/WHEEL.md#small-checker-sets) applies below $x=1/10000$. Simplicity has probability at least $(d-1)/(m-1)\to12/61$, so simple expanding wheels exist for every sufficiently large even $r$.

## Gap and verification

The asymptotic city count is $N/E=36(73/12)+15+9/d+1/E=234+9/d+1/E$. For a fixed ratio $\alpha>467/468$, the strict margin $234(1-\alpha)<1/2$ absorbs the source error, then the $9/d$ term and finally the $1/E$ term, with $d$ chosen among multiples of 24 above the regular-XOR occurrence cutoff. The completeness and soundness transfer is [unchanged](wheel31.md#converting-the-gap).

Run `python3 -B upper-bound/461-462-uniform-wheel/wheel73.py` from the project root. The matrix–vector comparisons are exact over rational numbers; logarithm enclosures have rational remainder bounds. The analytic cut and matching argument and the reduction are supplied in this note. [The Lean proof](Wheel31.lean) checks a separate, smaller 31/5 certificate.

[An independent finite test](wheel73_local.py) enumerates all 3,072 checker words on the ten- and eleven-checker test circles, explicitly searches the best contact assignment, checks the local flip inequalities, and verifies ten rational four-mode-plus-plain cyclic traces against direct enumeration by runs. Run `python3 -B upper-bound/461-462-uniform-wheel/wheel73_local.py`.

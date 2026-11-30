# A wheel of density 19/3 and the differential TSP ceiling 485/486

**Result.** A deterministic polynomial-time algorithm with differential ratio strictly above $485/486$ for symmetric maximum TSP implies $P=NP$, even on binary weights. The corresponding ordinary symmetric $(1,2)$ minimization gap is $487/486$. The former ceiling was $2449/2454$, and the difference is $5/2454$ subtracted from $1/486$, or $2/99387$. The [dense ternary reduction](hardness.md) gives the same new differential ceiling on metric $\{1,2,3\}$ inputs a quadratic number of edge edits away from any binary graph with vertex potentials.

## Cut proof for every sufficiently large admissible period count

Use one circle with $m=16r$ checkers and $d=3r$ contacts. Successive marked checker edges have checker spacings $(5,5,6)$ repeated $r$ times, including the wrap-around gap. Subdivide each marked edge with its contact, and take a uniformly random perfect matching on all checkers. For the hardness reduction it suffices to take every sufficiently large $r$ divisible by 50. This ensures an even occurrence count and an integer matching cutoff $m/50$.

The existing [small-set argument](../497-498-alternating-wheel/WHEEL.md#small-checker-sets) excludes witnesses with $0<s/m\le 10^{-4}$ with probability tending to one. It only needs marked gaps separated by at least five checker steps. The case $s=0$ satisfies the cut bound, and complementing all colours gives $s\le m/2$. We bound all larger sizes below.

Fix the contact colours of a violating cut, and choose the checker colours that minimize the boundary with these contact colours. Flipping any checker having at least two crossing incident edges strictly reduces this boundary. Consequently, two ordinary crossing edges on the circle cannot share a checker. This statement remains true if the matching contains an edge parallel to an ordinary circle edge, since the checker’s three incidences are counted with multiplicity. Write $b$ for the number of crossing matching edges. On each side of the cut the endpoints of the ordinary crossing edges are distinct and cannot be used by crossing matching edges. The [existing conditional matching count](../2449-2454-wheel/WHEEL64.md#the-new-restriction-on-witnesses) therefore bounds the probability for $j_0$ ordinary crossings by the usual matching factor multiplied by $\gamma^{j_0}$ whenever $b\ge\beta m$, where $\beta=1/50$ and $\gamma=(1-2\beta)^2=576/625$. For $b<\beta m$ keep $\gamma=1$ and apply a matching tilt $0<v\le1$ with $v^{b-\beta m}\ge1$. Rows labelled plain use $\gamma=v=1$ and need no split.

## Accounting for two successive ordinary edges

Fix $t\in(0,1)$, $u=t^8$, $h=j/8$ with $0\le j\le 8$, and $y,z>0$. In the notation of the [two-state transfer proof](../2449-2454-wheel/WHEEL64.md#bounding-all-cut-sizes) the scalar checker transitions are

$$
 A=\begin{pmatrix}1&zu\gamma\\u\gamma&z\end{pmatrix},\qquad
 B=\begin{pmatrix}1&zt^{8-j}\\t^{8-j}&zt^{-j}\end{pmatrix}.
$$

Track consecutive checker colours $(a,b)\in\{0,1\}^2$. A transition to $(b,c)$ has weight $B_{bc}$ at a marked edge, forming matrix $C$. At the first ordinary edge after a marked one use unrestricted weight $A_{bc}$, forming $U$. At any remaining ordinary edge use $A_{bc}\mathbf1\{a=b\text{ or }b=c\}$, forming $O$. All transitions whose pairs fail to overlap have zero weight. Thus an alternating triple is rejected precisely when **both** involved steps are ordinary. Dropping further restrictions on minimizing cuts only increases the sum. For one period, in the displayed circular order, take

$$P=(CUO^3)(CUO^3)(CUO^4).$$

The circular sum for $r$ periods is $\operatorname{tr}(P^r)$. An assignment of colours to the indexed checker positions determines exactly one compatible closed walk, and overlap reconstructs the assignment from that walk. In particular the closing constraint is enforced across successive periods and the end of the circle. A positive vector with $Pw\le Lw$ gives $P^rw\le L^rw$ and $(P^r)_{ii}\le L^r$ for each state, hence the trace is at most $4L^r$ for **every** $r\ge1$.

For a row at checker density $x=s/m$, the matching polynomial, contact-count bound and inverse binomial term are those of the original argument. Since there are three contacts per 16 checkers the exponent is

$$F(x)=\frac{\log L}{16}-\frac{3(1-h)}{32}\log u+	frac12\log(1+2uvy+y^2)-x\log(zy)+x\log x+(1-x)\log(1-x)-\beta\log v.$$

At a fixed size the probability of a witness in that regime is bounded by $4(m+1)\exp(mF(x))$. The function $F$ is convex in $x$, so two endpoint upper bounds cover their **entire** interval. Thirteen rows cover both matching regimes on the whole interval $[10^{-4},1/2]$. Each endpoint is strictly below $-1/25000$; the largest certified rational upper bound rounds up to $-187/10^6$. The sum over sizes and both regimes tends to zero. An ordinary circle edge occurs in the random matching with probability $1/(m-1)$. The chance of simplicity is at least $1-(m-d)/(m-1)=(d-1)/(m-1)\to 3/16$. A simple expanding wheel therefore exists for every sufficiently large multiple of 50 periods. A fixed wheel can be found by finite search independently of the size of the input.

## Conversion to the tour gap

A wheel has $19r$ circle edges and $8r$ matching edges. Its $3r$ contacts serve $3r$ regular variable occurrences. There are $3E/(3r)$ wheels per $E$ ternary equations, giving $m_2=27E$ total equality equations. With $d=3r$, the symmetric tour gadget has

$$N=8m_2+27E+3(3E/d)+1=(243+9/d)E+1.$$

On YES instances the best binary reward is at least $N-e$; on NO instances it is at most $N-E/2+e$. Here $e/E$ is arbitrarily small. This follows by the same majority rounding on the expanding wheel and the published regular-XOR and tour-gadget interfaces. For a claimed real guarantee above the threshold, choose a rational $p/q$ strictly between the threshold and that guarantee, and put $\alpha=p/q$. First choose an allowable source error fraction $e/E$ small enough for the fixed strict margin. Next take $d$ sufficiently large among the multiples of 150, including the occurrence cutoff required by the PCP at this error fraction. Finally take $E$ large enough to absorb the additive constant; bounded smaller instances can be decided exactly. One explicit sufficient budget is $e/E\le1/(100q)$, $d\ge100q$, and $E\ge100q$, since $486p-485q\ge1$. A differential solver on nonnegative binary rewards returns at least $\alpha(N-e)$ on YES instances, which exceeds the NO ceiling when $(1-\alpha)243<1/2$. For ordinary minimization the limiting ratio is $(243+1/2)/243$. [Prior derivation and external interfaces](../2449-2454-wheel/WHEEL64.md#the-threshold) · [Liu, Spalding-Jamieson and Zheng, Appendix A](https://arxiv.org/html/2611.09421#A1) · [Karpinski and Schmied, Theorem 6](https://arxiv.org/pdf/1201.5821).

## Verification

The [Python verifier](wheel19.py) checks rational matrix bounds, all interval endpoints and coverage in both matching regimes. It separately enumerates all 65,536 indexed checker colourings of one period to compare their full cyclic weight with the four-state trace. Run `python3 -B upper-bound/485-486-three-price-embedding/wheel19.py`.

The [Lean certificate](Wheel19.lean) independently checks the scaled integer matrices and endpoint products. [The real-exponent proof](Wheel19Exponent.lean) identifies the verified expression with the formula for $F$ above and proves $F(x)<-1/25000$ for a valid row at every real $x$ in the interval, in either matching regime. [The four-state trace proof](Wheel19Filter.lean) proves that every boundary-minimizing checker set passes the filter and identifies the weighted sum of passing cyclic words with the trace for arbitrary circle length and marks. The [final numerical lemmas](HardnessLift.lean) check the strict separation for the stated finite error budget.

The remaining assembly from these results and the conditional matching counts to the existence of the new simple expanding wheel is proved in the text. The round-three end-to-end Lean theorem concerns the earlier wheel. The PCP and symmetric tour gadget are external theorem inputs.

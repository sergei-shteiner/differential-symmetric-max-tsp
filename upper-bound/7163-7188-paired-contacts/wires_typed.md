# A contracted two-type bi-wheel and the ceiling 39861/40000

For symmetric Max-TSP on complete graphs with weights in $\{0,1,2\}$, any fixed polynomial-time differential guarantee strictly greater than $39861/40000=99.6525\%$ implies $P=NP$. The same bound holds for the metric palette $\{2,3,4\}$ by shifting every edge. Its independent terminal-expansion proof improves the preceding certified ceiling $7211/7236$ by $1451/72360000$. It is also $1/360000$ below the earlier conditional figure $287/288$. [Preceding seven-site bound](transfer_split_medium.md) · [Status of the weighted construction](transfer_weighted.md)

## The graph and its expansion claim

Place $q=8k$ distinct checker positions on each of two circles. Use the repeated type word $XYXYYXYX$ in the first circle and its $X/Y$ complement in the second. Subdivide each period boundary with one contact. Independently for each type, identify the $q/2$ checker positions of that type in one circle with those in the other by a uniformly random bijection. Circle edges are counted with multiplicity. In the signed bi-wheel used by the tour compiler the two copies of an identified checker are complementary: flipping the second circle's spins gives precisely this contracted graph.

Put $\lambda=417/500$. With probability tending to one as $k$ increases, every checker and contact cut with $K$ crossing circle edges satisfies
\[
 K/2\ge \lambda\min(\#\text{one-contacts},\#\text{zero-contacts}).
\]
To prove this, suppose a violating colouring exists. If a contact between equal checkers disagrees with them, resetting it saves two cut edges while changing the smaller contact count by at most one. Since $\lambda\le1$, strict violation persists. After all resets the cut has exactly $J$ edges, where $J$ counts colour changes in the two bare checker circles. Complement colours if needed so that the number $s$ of one-checkers among the $q$ identified checkers is at most $q/2$. Write $T$ for the number of marked gaps in both circles touched by at least one one-checker. All one-contacts touch such a checker. Each identified checker touches at most one marked gap across both circles, because those gaps use type $X$ in the first circle and type $Y$ in the second, and marks are spaced eight apart. Thus $T\le s$. With $k$ half the number of contacts, strict violation requires
\[
 J/(2\lambda)<\min(k,s,T).
\]
Constant checker words admit no violation. Let $s_X,s_Y$ count one-checkers of each type and put $n=q/2$. For two fixed indexed circle words with these same two counts, the probability that they agree under the type-preserving identification is
\[
 [\tbinom{n}{s_X}\tbinom{n}{s_Y}]^{-1}.
\]

## Small checker sets

In a circle word with $0<s<q$, let $a$ denote its number of one-runs. The number of indexed words with $s$ ones and $a$ runs is
\[
 \tfrac{q}{q-s}\tbinom{s-1}{a-1}\tbinom{q-s}{a}\le2\,2^s(eq/a)^a.
\]
The formula counts cyclically ordered positive compositions of the two colour counts, with a distinguished first one-run. For two circles let $r=a_1+a_2=J/2<\lambda s$. The product of the two word counts is at most $4\,4^s(2eq/r)^r$, by convexity of $a\log a$. This bound ignores the type requirement and thus remains an upper bound. The typed matching denominator is at least $(q/(2s))^s$, using $\binom{n}{j}\ge(n/j)^j$ on each nonzero type count. Since $(2eq/r)^r$ increases for $r<2q$, at fixed $s_X,s_Y,a_1,a_2$ the expected number of implicated word pairs is at most
\[
 4\,[8(2e/\lambda)^\lambda(s/q)^{1-\lambda}]^s.
\]
For $s/q\le10^{-10}$ the base is strictly less than one, using $e<11/4$, $(2(11/4)/\lambda)^\lambda<5$ and $40^{500}<10^{830}$. There are at most $(s+1)s^2$ choices of the three auxiliary counts at fixed $s$. The resulting geometric-polynomial bound is summable and each fixed-$s$ term tends to zero. Dominated convergence proves that this entire region contributes $o(1)$.

## Macroscopic checker sets

Write $x=s_X/n$, $y=s_Y/n$ and $t=s/q=(x+y)/2$. Swapping the two circles and simultaneously exchanging the names $X,Y$ preserves the model, so it suffices to consider $x\ge y$, up to a factor two. Set $r=y/t$, so $x=t(2-r)$ and $y=tr$. The remaining domain is the rectangle $10^{-10}\le t\le1/2$, $0\le r\le1$.

Choose rational fugacities $z_X,z_Y>0$, $0<p\le1$ and $\mu\ge1$ with $\ell=p^{-2\lambda}/\mu\ge1$. In a circle, when the next checker is of type $h$, define
\[
 A_h=\begin{pmatrix}1 & pz_h\\ p & z_h\end{pmatrix},
 \qquad B_h=\begin{pmatrix}1 & p\mu z_h\\ p\mu & \mu z_h\end{pmatrix}.
\]
Use $B_h$ for the marked transition entering the first letter of a period, and $A_h$ at the other seven transitions. The trace of the resulting period product to power $k$ counts all cyclic words with weight $p^{J_i}\mu^{T_i}z_X^{s_{X,i}}z_Y^{s_{Y,i}}$. Each trace is at most twice its block Perron root to power $k$. Denote the two roots or certified upper bounds by $R_A,R_B$.

Put $c(t)=\min(t,1/8)$. For every implicated pair of words the factor
\[
 \ell^{q c(t)-J/(2\lambda)}\mu^{T-J/(2\lambda)}
 =\ell^{q c(t)}\mu^T p^J
\]
is at least one. Insert the two type fugacities, divide by the matching denominator, and bound each binomial coefficient below by $\exp(n h(s_i/n))/(n+1)$, where $h(w)=-w\log w-(1-w)\log(1-w)$ by continuous extension at 0 and 1. This follows by taking the mode of $\mathrm{Binomial}(n,s_i/n)$. The expected number at these type counts is at most $4(n+1)^2\exp(qF)$, with
\[
 F=\frac{\log R_A+\log R_B}{8}
 +c(t)(-2\lambda\log p-\log\mu)
 -x\log z_X-y\log z_Y-\frac{h(x)+h(y)}2.
\]
For fixed parameters, on either side of $t=1/8$ this function is separately convex in $t$ and $r$: each of $x,y$ is affine in either coordinate when the other is fixed. Therefore four corner bounds suffice on each closed rectangle.

The [135 rational parameter rows](wires_typed_rows.py) cover this whole domain. The [exact checker](wires_typed.py) verifies coverage, all parameter constraints, the two eigenvalue upper bounds and strict negativity at all 540 rectangle corners. It checks the period trace independently by enumerating all 256 words of one period. Logarithms are enclosed with the rational atanh-series remainder. The maximum certified exponent bound is less than $-3.206410\cdot10^{-10}$. There are only polynomially many pairs of type counts. Together with the small-set estimate, the probability of any violating cut tends to zero.

## Tour gap

Start with the bounded-occurrence three-variable parity gap of Håstad as stated in Karpinski, Lampis and Schmied, Theorem 2. Their sign-balancing operation gives ternary right-hand side one and equally many positive and negative occurrences per variable. Repeat every equation by the same sufficiently large constant factor. Every nonempty variable then has sufficiently many contacts $2k$, and $v/m$ can be made arbitrarily small for the number $v$ of original variables and $m$ of equations after repetition. At a fixed target accuracy the checker sizes are bounded constants. A suitable graph can be selected deterministically by enumerating bijections and all cuts at each size; its existence was proved above. [Source theorem and balancing](https://arxiv.org/pdf/1303.6437#page=8)

Use the [weighted tour compiler](transfer_weighted.md) with $3m$ contacts and $12m$ matched checker pairs. Each device has budget eight, so $H=120m$. Its source-independent forest inequalities and triangle parity accounting imply that a tour of reward $W$ decodes to complementarily paired checkers and contact bits with $C+K/2\le H-W$, where $C$ is the number of failed ternary clauses and $K$ is the total number of violated rail equalities. The [finite device certificates](transfer_weighted.lean) and [global port accounting](transfer_accounting.lean) apply to this wiring.

After flipping the second-circle bits, round contacts to their source variable's majority bit. The change count per variable is at most its cut size divided by $2\lambda$. Each changed literal can create at most one failed clause. The rounded assignment therefore fails at most $C+K/(2\lambda)$ clauses. In NO this implies
\[
 H-W\ge C+K/2\ge \lambda(C+K/(2\lambda))\ge\lambda(1/2-\epsilon)m.
\]
In YES the consistent paths and triangle joins of the compiler give $W\ge120m-v-\epsilon m$. All rewards are nonnegative. A differential $\alpha$-algorithm therefore distinguishes the two promises whenever $120\alpha>120-\lambda/2$, after taking $\epsilon$ and $v/m$ sufficiently small. This is exactly $\alpha>39861/40000$. The argument leaves equality at this endpoint open.

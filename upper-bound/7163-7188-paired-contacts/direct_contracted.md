# A contracted consistency graph with seven checker sites per three contacts

The [canonical-cut refinement](direct_contracted_canonical.md) improves the density from $7/3$ to $9/4$ and the resulting binary and marked three-price ceilings to $311/312$ and $299/300$ respectively.

For every sufficiently large $d$ divisible by six, two cycles on the same $q=7d/3$ checker sites admit the following terminal expansion. Subdivide $d/2$ designated edges on each cycle with disjoint contacts. For every cut of the graph, the number of crossing edges is at least the number of contacts on the smaller contact side. In the signed bi-wheel formulation the two appearances of each checker are constrained to be complementary. Flipping all second-circle labels identifies them and gives exactly the graph described here. The contacts on the two circles represent the equally numerous positive and negative source occurrences.

The eight-city binary construction consequently has differential ceiling **$319/320$**, an improvement over $383/384$ for this compiler. With the marked three-price construction, the same source gives **$307/308$**. Both conclusions use the complete unit-weight cut proof below. A separate weighted three-price calculation gives $287/288$ conditional on a stronger terminal-expansion premise. The uniformly random matching in the published proof of that premise has a fixed local obstruction with probability tending to one. An independent proof of the existential premise would settle that calculation. [Binary and marked constructions](marked_triangles.md) · [Weighted comparison](transfer_weighted.md) · [Cut obstruction](direct_contracted_obstruction.md)

## Random graph and cut events

Fix a cyclic order on $q$ sites in each of two circles, and identify their sites by a uniform bijection. In each circle mark the gaps at spacings $4,5,5$ repeated; each block of fourteen sites contributes three marks. Subdivide every marked gap. Parallel core edges present in both circles are counted separately here. In the tour reduction their endpoints are separate ports.

For a fixed checker cut let $J$ be the total number of colour changes in the two unmodified circles. Let $T$ be the number of marked gaps touching at least one checker of colour one. If any contact colouring yields a cut violating the theorem, then

$$J<d/2,\qquad J<T.$$

To see this, a contact in a gap with two different checker colours contributes one cut edge whichever colour it takes. A contact between equal checker colours contributes zero when it agrees and two otherwise. Resetting the disagreeing contacts in monochromatic gaps reduces the cut by two per reset and changes the smaller contact count by at most one. A violation remains after all resets. For such a colouring the cut is $J$, there are at most $T$ one-contacts, and the smaller side has at most $d/2$ contacts. Complement the checker and contact colours if necessary, so the number $s$ of one-checkers is at most $q/2$. Constant checker words admit no violation by the same argument.

Each checker subset is represented by one circular word on each fixed circle, each with exactly $s$ ones. For a fixed pair of words the probability that the random identification is consistent is $1/\binom qs$.

## Small checker sets

Let $r_i$ be the number of one-runs in circle $i$ and $r=r_1+r_2$, for $0<s<q$. Then $J=2r$. A one-run of length $h$ touches $h+1$ consecutive gaps. Since two marks are at least four gap positions apart, this run touches at most $1+\lfloor h/4\rfloor$ marks. Consequently $T\le r+s/2$ and $J<T$ implies $r<s/2$.

The number of circular words on labelled positions with $s$ ones and $a$ one-runs is

$$\frac{q}{q-s}\binom{s-1}{a-1}\binom{q-s}{a}\le 2\cdot2^s(eq/a)^a.$$

The equality follows by choosing an initial run boundary and the positive compositions of the two colour counts, dividing by the number of possible initial one-runs. The inequality uses $s\le q/2$. For two prescribed positive run counts the product is at most $4\cdot4^s(2eq/r)^r$, by convexity of $a\log a$. The function $(2eq/r)^r$ increases for $r\le s/2$. Dividing by $\binom qs\ge(q/s)^s$ yields at most $4(14\sqrt{s/q})^s$. There are at most $s^2$ choices of the run counts. For $s/q\le1/1000$ the resulting sequence is bounded by a summable geometric sequence times $4s^2$, and each fixed-$s$ term tends to zero. Dominated convergence gives total failure probability $o(1)$ for these small sets.

## Remaining checker sets

Write $x=s/q$. For positive rational $z$ and $\ell,\mu\ge1$, put $p=1/(\ell\mu)$. An ordinary gap and a marked gap have respective transfer matrices

$$A=\begin{pmatrix}1&pz\\p&z\end{pmatrix},\qquad B=\begin{pmatrix}1&p z\mu\\p\mu&z\mu\end{pmatrix}.$$

Rows and columns are the colours on the two ends. The weight gives $z$ per incoming one, $p$ per change, and $\mu$ for a marked gap touched by a one. The fourteen-step block is $P=A^3BA^4BA^4B$. The trace of $P^{q/14}$ is the weighted sum over one circle. If $R$ is an upper bound on its block Perron root, that trace is at most $2R^{q/14}$ because both eigenvalue moduli are at most $R$. On every implicated pair of words the weight $\ell^{d/2-J}\mu^{T-J}$ is at least one. Together with $\binom qs\ge e^{q h(x)}/(q+1)$, where $h(x)=-x\log x-(1-x)\log(1-x)$, the expected number of such pairs is at most $4(q+1)e^{q F(x)}$, where

$$F(x)=\tfrac{2}{14}\log R+\tfrac{3}{14}\log\ell-2x\log z-h(x).$$

The binomial estimate follows by taking the modal term of the binomial distribution with success probability $s/q$. For fixed parameters $F$ is convex. The [rational certificate](direct_contracted.py) covers $1/1000\le x\le1/2$ by thirteen intervals. In each one it checks the spectral upper bound using the quadratic characteristic polynomial and $F<0$ at both endpoints by raising to an integer power. Its finite set of strict inequalities gives a uniform negative margin. Summing over at most $q$ sizes proves total failure probability $o(1)$. Hence a suitable ordering exists for every sufficiently large multiple of fourteen.

## Source and tour budgets

Start with the regular bounded-occurrence gap for three-variable parity cited in the [weighted reduction](transfer_weighted.md), normalized to balanced signed occurrences and ternary right-hand side one. Alternatively use the signed balancing in the proof of [Karpinski, Lampis and Schmied, Theorem 3](https://arxiv.org/pdf/1303.6437#page=8). Repeat all equations equally often before introducing the wheels, by a sufficiently large constant multiple of six. Each $d$ is then admissible, the number $v$ of original variables divided by the number $m$ of equations can be made arbitrarily small, and occurrences remain bounded for any fixed required accuracy. For the finitely many wheel sizes needed, enumerate the bijections and all checker and contact cuts to choose the first eligible graph. This preprocessing takes constant time relative to an input with fixed accuracy.

Given any decoded complementary checker pairs and any contact bits, flip second-circle spins. For each source variable round its contacts to their majority spin. Changing these contacts can introduce at most one failed ternary equation per change. The expansion just proved charges their number to the violated circle equalities. Thus the rounded global source violation count is at most the local ternary failures plus the local circle failures. Copying a global assignment to both circles with the appropriate signs proves completeness.

With $3m$ contacts there are $7m$ checker pairs. In the binary construction give the contact ports numbered 3 a clique. The $10m$ eight-city selectors give $80m$ cities. Its decoder charges one source violation to at most two missing binary rewards in the sense that the number of violations is at most twice the number of missing rewards. In YES the loss is at most $\epsilon m+2v$ using the clique at the free ends. In NO every tour loses at least $(1/4-\epsilon/2)m$. The ratio of the limiting NO maximum to the limiting YES reward is therefore $(80-1/4)/80=319/320$. The marked construction has $2(8\cdot7+7\cdot3)m=154m$ reward slots and loses at least $(1/2-\epsilon)m$ in NO, giving $307/308$. Both ceilings exclude guarantees strictly greater than the stated fractions assuming $P\ne NP$.

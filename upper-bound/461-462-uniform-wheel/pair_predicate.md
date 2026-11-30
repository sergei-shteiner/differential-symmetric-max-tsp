# An alternative hardness target using pairs of equations

Take two disjoint copies of a MAX-E3-LIN instance with $m$ equations. For every ordered pair $(i,j)$, introduce one predicate requiring equation $i$ from the left copy and equation $j$ from the right copy. There are $P=m^2$ predicates. Each reads six distinct variables when each original equation uses three distinct variables. If two assignments satisfy $s$ and $t$ equations in their respective copies, they satisfy exactly $st$ predicates. Taking an optimal assignment in both copies proves that the new optimum acceptance fraction is exactly the square of the old one.

It is NP-hard, for every sufficiently small fixed $ε>0$, to distinguish original optimum at least $1-ε$ from optimum at most $1/2+ε$. On pairs the corresponding thresholds are $(1-ε)^2$ and $(1/2+ε)^2$. Their difference is $3/4-3ε$. The construction takes polynomial time. A variable occurring $d$ times in the original instance occurs $md$ times in its copy in the product. A tour construction using bounded occurrence would have to account for this increase. [Håstad, Theorem 5.4](https://johanhastad.se/optimalinap.pdf) · [Karpinski and Schmied, unweighted source promise, Theorem 2](https://eccc.weizmann.ac.il/report/2012/008/revision/1/download/)

### A bounded-occurrence variant

For any fixed $η>0$, bounded occurrence can be retained at the price of $η/4$ in soundness and $ε^2$ in completeness. On each side take $m$ disjoint copies of the source, so that its $m^2$ equations can index an explicit constant-degree expander on the square grid modulo $m$. Add one stay move per original move and let $T$ be the resulting lazy walk. Its spectrum on mean-zero functions lies in $[0,ρ]$ for an absolute $ρ<1$. Choose a fixed $r$ with $ρ^r≤η$. Use one pair predicate per labelled length-$r$ walk, checking the left equation at its start and the right equation at its end. If the lazy walk has degree $D$, every occurrence has become $D^r$ occurrences, independent of $m$. [Formal construction and spectral bound for the Margulis–Gabber–Galil graphs](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

For any two assignments let $f,g$ be their satisfaction indicators on the equation lists and $s,t$ their respective means. The accepted fraction equals $⟨f,T^r g⟩$ with the uniform inner product. By Cauchy–Schwarz its difference from $st$ has absolute value at most $ρ^r\sqrt{s(1-s)t(1-t)}≤η/4$. In NO instances this gives acceptance at most $(1/2+ε)^2+η/4$. In YES instances the union bound gives acceptance at least $1-2ε$ because each endpoint is uniform. Taking $ε,η$ arbitrarily small recovers the limiting source gap of $3/4$ with constant occurrence for each fixed strict margin. The degree constant can be large.

## What a tour gadget would have to prove

The finite-set product count for two assignments, the squared completeness/soundness gap, and the one-percent comparison are formalized in Lean. [GapBudget.lean](GapBudget.lean)

Suppose there is a polynomial-time encoding into the desired tour class and an efficiently computable reference reward $H$. Let $M$ and $L$ be the maximum and minimum tour rewards, and let $u$ be the minimum number of failed pair predicates. The following sufficient conditions include the cost of ensuring that each copy uses one consistent assignment. Assume fixed constants $C,λ,K>0$ independent of $ε$ and the instance.

* Every instance satisfies $M≤H-λu$.
* Every instance satisfies $M≥H-Ku$.
* Every YES instance satisfies $L≥H-CP$.

A differential algorithm of ratio $a$ returns reward at least $aM+(1-a)L$. On YES instances, $u/P≤2ε-ε^2$, hence the returned reward is at least

$$H-[(1-a)C+aK(2ε-ε^2)]P.$$

On NO instances, every reward is at most

$$H-λ[1-(1/2+ε)^2]P.$$

For any fixed $a>1-3λ/(4C)$, taking $ε$ sufficiently small makes the YES lower bound strictly larger than the NO upper bound. Comparing the output reward to a rational separating threshold relative to $H$ would solve the NP-hard promise. Thus $C/λ<75$ would suffice to exclude a 99% algorithm unless P=NP. For example, $C=70$ and $λ=1$ would give the ceiling $277/280$, approximately **98.92857%**. The width in reward units determines $C$. For binary rewards the number of cities can bound that width.

This note constructs the paired source. A tour encoding meeting these constants remains open. Encoding the two checks separately consumes two copies of the old budget. When penalties add, both the total penalty and the budget double, leaving their ratio unchanged. A single penalty per failed pair would yield an even weaker ratio with that doubled budget.

There is an exact alternative local target. Let $p,q$ be the two parity violation bits. The three checks with violation bits $p,q,p⊕q$ have exactly two violations whenever either original equation fails and zero otherwise. The third check is the six-variable XOR of the original equations. An encoding that charges all three checks additively would therefore get $λ=2$ per failed pair. Its budget would have to be below 150 to cross 99%. Three checks each costing at least 50 cannot meet that threshold without some shared cost.

There is also a quantitative obstruction to changing just the source predicate while retaining separate occurrence copies and the old consistency mechanism. The [subcubic graph bound](frame.md#the-consistency-bottleneck-extends-beyond-wheels) requires asymptotically four unit equality tests per occurrence for unit cut expansion in the large-occurrence limit. Each pair predicate has six occurrences. At eight cities per equality test, **the consistency checks alone cost at least 192 cities per pair**, before implementing either parity test. Thus the 75-unit target requires a different cost accounting, a stronger penalty, or consistency encoded more cheaply.

## A restriction on taking the source degree small

Suppose each equation uses three distinct variables and each variable occurs at most $d$ times. For each triple, pair off as many equations on that triple with opposite right-hand sides as possible. Let $U$ count these pairs. Every assignment satisfies exactly $U$ of their $2U$ equations. On the $m-2U$ remaining equations a greedy matching of supports chooses at least $(m-2U)/(3d-2)$ pairwise variable-disjoint equations, since each choice removes at most $1+3(d-1)$ occurrences.

Give each selected triple a uniform satisfying assignment, independently across triples, and choose the remaining variables uniformly. Every equation on a selected support is satisfied. Every other residual equation is unbiased because it uses at most two coordinates from each selected triple, which have uniform joint marginals. Thus some assignment satisfies at least the fraction

$$\frac12+\frac{1-2U/m}{2(3d-2)}.$$

One can find it by conditional expectations, fixing one triple block (four choices) or free variable at a time. For the original promise above, $U>εm$ already excludes YES. For $U≤εm$ the bound exceeds the NO allowance $1/2+ε$ whenever $d<(1/ε+2)/6$. In that regime testing $U$ alone distinguishes the promised cases. Fixing a small degree while sending $ε$ to zero therefore cannot supply the original half-gap under P≠NP.

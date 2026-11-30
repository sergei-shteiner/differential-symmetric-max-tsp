# A bi-wheel reduction with 99 cities per parity equation

For every fixed differential guarantee strictly greater than $395/396$, a polynomial deterministic algorithm for symmetric Max-TSP on binary rewards would imply $P=NP$. The same ceiling applies when three distinct rewards are required. The gap approaches the stated fraction. Equality at the endpoint is open in this argument.

## Source

Use the bi-wheel Hybrid instances of Karpinski, Lampis and Schmied, Theorem 3 with $b=0$. There are $m$ ternary equations, $3m$ contact occurrences, $9m$ pairs of complementary checkers and $21m$ circle equalities. Each source variable has two disjoint circles joined by a matching of their checkers. Every contact participates in one ternary equation. For any fixed $\epsilon>0$, YES allows a circle-consistent assignment satisfying every binary equation and failing at most $\epsilon m$ ternary equations. In NO every assignment fails at least $(1/2-\epsilon)m$ equations. Write $v$ for the number of original source variables. Before creating the Hybrid instance, duplicate each source equation by a sufficiently large fixed factor. This preserves both promise fractions and bounded occurrence for each fixed accuracy and makes $v/m$ arbitrarily small. The source authors use this step in their own TSP gap argument. [Theorem 3 and construction, §§4–5](https://arxiv.org/pdf/1303.6437#page=8)

## Graph

Create one eight-city selector per matched checker pair and one per contact. The first four cities are its ports. The internal good edges are
$$
04,06,15,17,25,26,34,37,45.
$$
A checker pair uses ports $(0,1)$ for one circle and $(2,3)$ for the other. A contact uses $(0,1)$ for its circle. Along each circle add a good edge from each site's outgoing port to its successor's incoming port. For a matched pair the circular ordering comes independently from the two source circles. These selectors use $8(9m+3m)=96m$ cities. The selector graph is the symmetric parity gadget drawn in Figure 45 of [Karpinski and Schmied](https://arxiv.org/pdf/1201.5821). The degree argument below uses its entire linear-forest signature.

Give clause $j$ two new cities $L_j,R_j$. Make a good $K_4$ on $L_j$ and port 2 of each of its three contacts, and another on $R_j$ and port 3 of each contact. The six signal sockets of the cliques are thus already cities of the selectors. Finally add a good two-edge path from $R_j$ to $L_{j+1}$ through a new city $w_j$, taking indices modulo $m$. Total size $N=99m$. The complete graph gives reward one to the declared good edges and zero to all others.

## Completeness

Each consistent variable has one active circle. Every checker selector uses a spanning path between the ports of that circle. Every active contact selector uses a spanning path from 0 to 1. Every idle contact uses a spanning path from 2 to 3. The active paths close into one cycle per source variable.

For a satisfied clause, the number of idle contacts is odd. When just one contact is idle, join $L_j$ and $R_j$ to its respective endpoints. When three are idle, pair each backbone city with one signal in its clique and pair the other two signals with each other. Use different signals for the two backbone cities. The resulting single path between $L_j$ and $R_j$ covers all three idle contact paths. These clause paths and intermediate cities make one cycle if all clauses are satisfied.

For a failed clause, leave its idle contact paths separate and leave its two backbone cities as singletons before inserting the intermediate cities. Keep every two-edge spine path $R_j w_j L_{j+1}$. If $f>0$ clauses fail, cutting the abstract cyclic backbone at these $f$ missing clause paths produces exactly $f$ paths in addition to at most $2f$ unused idle contact paths (a failed clause has zero or two idle contacts). Together with the $v$ wheel cycles there are at most $v+3f$ parts. For $f=0$ there are $v+1$ parts. Break one edge per cycle and chain the spanning paths cyclically using the complete graph. At most $v+3f+1$ edges of the resulting tour can have reward zero.

## Soundness

Fix an arbitrary Hamiltonian cycle with $k$ zero edges. For every selector let $z$ count all zero-edge incidences at its eight cities, including its shared clique sockets. The used internal good edges of the selector form a linear forest, since a cycle there would use the entire tour. At each of its four ports let $s_i$ be the number of good incidences used outside the selector. This is zero or one at a circle port, and can also be two at a shared clique socket. Take $a_i=s_i\bmod 2$. There is a choice
$$
p\in\{(1,1,0,0),(0,0,1,1)\},\qquad
d_H(a,p)\le z.
$$
The finite [exhaustive check](transfer_rails.py) enumerates every subset of the nine internal edges and every external degree vector in $\{0,1,2\}^4$, including more cases than the reduction needs. For every admissible internal forest $F$, $z=16-2|F|-\sum_i s_i$. Hence the finite inequalities verify the assertion for every restriction of a tour. Both canonical spanning paths exist. The checker prints the minimum possible $z$ at each parity mask.

Choose such a profile in each selector. Decode paired checkers as complementary, with the chosen pair of ports active. A contact is active precisely when its canonical profile selects the circle. Failed circle equalities with different predictions at their endpoints each consume at least one discrepancy on their two ports, as the same actual circle edge sets both observed bits. Matching equations are always satisfied.

A failed ternary equation predicts an even number of idle contacts. In its left clique let $e$ indicate use of the incoming good spine edge at $L_j$, and $z_L$ count zero incidences at this single private city. Its degree in the used good clique edges equals $2-e-z_L$. The sum of degrees of those clique edges at all four clique cities is even. Consequently
$$
\sum_{i=1}^{3} a_{i,2}\equiv e+z_L\pmod 2.
$$
Thus a failed clause incurs a discrepancy at a port 2, or $z_L\ge1$, or $e=0$. In the last case $w_{j-1}$ has at least one zero incidence because it has only two good neighbors. These charges use separate selector ports for the circle constraints and the clauses. The private left and subdivision cities of distinct clauses are disjoint. In total all decoded failures are at most the sum of zero incidences over all selectors, all $L_j$ and all $w_j$, which is at most $2k$.

## Differential gap and the third weight

YES has binary reward at least $99m-v-3\epsilon m-1$. In NO, $2k\ge(1/2-\epsilon)m$, so maximum reward is at most $(99-1/4+\epsilon/2)m$. For any fixed $\alpha>395/396$ the limiting YES guarantee $99\alpha$ exceeds $99-1/4$. Take the promise error, the original-variable density and $1/m$ small enough for strict separation. Differential reward $W\ge\alpha W_{\max}+(1-\alpha)W_{\min}$ implies $W\ge\alpha W_{\max}$ for these nonnegative weights.

For exactly three levels relabel one zero edge with $1/2$. Every tour's reward changes by at most $1/2$ and the strict promise gap is linear in $m$. Doubling and adding 2 to every edge gives metric distances in $\{2,3,4\}$ with exactly the same differential ratio. Equivalently the unmodified binary instance gives ordinary $(1,2)$ minimization hardness below $1+1/396$ using cost $2-\text{reward}$. The ordinary and differential claims here concern the new construction, separately from the published unrestricted metric ratio.

For the three-reward charging refinement, a contact needs only the coordinates $0,1,2$ of its decoded profile. The same finite cases prove its restricted Hamming error is at most the zero incidences at its seven cities other than port 3. The proof above still charges every circle or clause discrepancy used. Both the full-selector and restricted-contact inequalities, the hub inequality and witnesses for both canonical spanning paths are verified in [Lean 4.14](transfer_rails.lean). The external complexity premise is the published Hybrid gap. The selector and clause enumerations certify finite local arithmetic. The global tour assembly and charging are the proofs in this note.

# Random cuts of a triangle-free cycle cover

Let \(r_{uv}\ge0\) be rational symmetric edge rewards on \(K_n\), \(M=\max_T r(T)\), and let \(\mu=2\sum_{e}r_e/(n-1)\) be the mean reward of a uniformly random Hamiltonian tour. Suppose \(S\) is any given spanning simple 2-factor with no triangle. For \(n\ge21\) one can deterministically construct in polynomial time a tour of reward at least
\[
 \frac34 r(S)+\frac{n-1}{4(n+12)}\mu-\frac{55}{2(n+12)}M
 \ \ge\ \frac34 r(S)+\frac14\mu-\frac{123}{4(n+12)}M. \tag{1}
\]

## Cut distribution

Partition the cyclic edge list of each cycle of \(S\) into contiguous groups of size \(h\in\{4,5,6,7\}\). For cycle length \(4d+s\), with \(0\le s\le3\), use \(d-1\) groups of size four and one of size \(4+s\). Independently for each group, choose a random number \(K\in\{1,2\}\) with \(\Pr(K=2)=(h-4)/4\). Mark a uniformly random \(K\)-subset of its edges. Each edge is marked with probability \(1/4\). Delete the marked edges. The result \(F\) is a spanning linear forest with \(\mathbb E r(F)=3r(S)/4\).

Every cycle has a marked edge. If \(R\) is the number of marks, \(F\) has precisely \(R\) path components counting singletons, \(R\ge n/7\), and \(\mathbb E R=n/4\). Put \(q_u=2-\deg_F(u)\), the number of free endpoint incidences at \(u\); a singleton has two. Its mean is \(1/2\).

Call a pair \(u,v\) near if the two vertices belong to the same cycle of \(S\) and their cyclic distance is at most 14. For every other pair, the groups touching the two edges at \(u\) are disjoint from those touching the two edges at \(v\). Indeed, one group contains at most seven consecutive edges. Thus the endpoint variables are independent and \(\mathbb E q_uq_v=1/4\). Moreover \(u\) and \(v\) always lie in different components of \(F\). A surviving run is contained in a suffix of one group and a prefix of its successor, since no complete group survives. It therefore has length at most \(2(7-1)=12\).

## Joining the paths

Take a uniformly random cyclic order of the \(R\) paths, and orient each path independently and fairly. Join successive endpoints. The result is a Hamiltonian tour. For \(R\ge3\) and \(u,v\) in different paths, the conditional probability of a connector \(uv\) is
\[
                  \frac{q_uq_v}{2(R-1)}.
\]
The paths are adjacent with probability \(2/(R-1)\), and each endpoint supplies its appropriate outgoing or incoming slot with probability \(q_u/2\) or \(q_v/2\). This includes singletons.

For a far pair, change the measure on the mark choices by density \(4q_uq_v\), of mean one. Write \(\mathbb E_*\) for its expectation. The density involves at most four local groups. Every other group has unchanged mean mark count, and the mean of each local group increases by at most one since \(K\in\{1,2\}\). Therefore
\[
               \mathbb E_* R \le n/4+4 .
\]
Convexity of \(x\mapsto1/(x-1)\) for \(x>1\) now gives
\[
 \Pr(uv\text{ is a connector})
     =\frac18\mathbb E_*\frac1{R-1}
     \ \ge\ \frac1{8(\mathbb E_*R-1)}
     \ \ge\ \frac1{2(n+12)} . \tag{2}
\]
The graph of near pairs has maximum degree at most 28. Greedy edge colouring partitions it into at most \(2\cdot28-1=55\) matchings. Each matching extends to a Hamiltonian cycle in the complete graph, and the nonnegative rewards imply that each has weight at most \(M\). The total far-pair reward is consequently at least \((n-1)\mu/2-55M\). Add the expected retained reward to (2) summed with edge rewards to obtain (1), using \(\mu\le M\) for the second inequality.

The [Lean certificate](approx_patching.lean) proves the finite tilted reciprocal inequality used in (2) by summing the pointwise nonnegative square. Scale finite state probabilities to integral masses, including the tilt factor, set each abscissa to \(4(R-1)\) and use an integral common denominator for their reciprocals. The [finite tests](approx_patching.py) also enumerate exact path-order probabilities, joint marking states, and odd-cycle rounding choices. They cover a single 32-cycle as well as mixtures of cycle lengths.

## Deterministic construction

One direct implementation fixes the independent group choices by conditional expectation. Use the surrogate
\[
     r(F)+\sum_{uv\ {\rm far}} r_{uv}\frac{q_uq_v}{2(R-1)}.
\]
Its conditional mean can be evaluated in polynomial time for every prefix of fixed choices. For each far pair, enumerate the remaining states of its at most four incident groups. Given those states, the endpoint factors are fixed. Convolve the remaining independent one-or-two mark count distributions to obtain the exact conditional law of \(R\), and sum the displayed rational expression over this law. All group probabilities have constant-size denominators; products of \(O(n)\) of them and the denominators \(2(R-1)\) have polynomial bit length, even after summation (one common denominator uses their product for \(R=3,\ldots,n\)). Fix a best next group state until none remain. The resulting forest's expected completed-tour value is at least this surrogate.

For a fixed forest define the reward of connecting two paths to be the mean reward over their four endpoint-slot pairs. The mean of these edge rewards on a random path order is the expected total connector reward. Derandomize the order by fixing a prefix of its cyclic permutation. The expectation of the remaining sum can be computed by summing the adjacency probabilities over pairs of remaining paths and the two ends of the fixed prefix. A best possible next item cannot lower this mean. For the resulting order, maximize over independent binary choices of path direction by a two-state dynamic program, trying both initial orientations to handle the final edge. This computes a genuine tour and preserves the lower bound without requiring \(m\), \(M\) or an optimal tour oracle.

## A lower bound on the mean after assignment normalization

Subtract an optimal symmetrized assignment dual from the original edge rewards. In the resulting problem \(r_{uv}\ge0\), every tour has lost the same constant \(b\), and some optimal derangement consists entirely of zero-reward arcs. Write \(m\) for the minimum tour reward after this normalization. For every \(n\ge4\),
\[
 m \le \frac{n-1}{2(n-2)}\mu . \tag{3}
\]
The assignment reduction here uses the actual minimum derangement, which may have 2-cycles. For clarity, given optimal dual row/column values \(u_i,v_i\), take \(p_i=(u_i+v_i)/2\); both arcs \(ij,ji\) obey their inequalities and hence \(p_i+p_j\le w_{ij}\). Every tour weight decreases by \(2\sum_i p_i=b\). The residual directed assignment still has value zero, hence each constituent arc is zero.

Decompose a fixed zero derangement into permutation cycles. Retain the undirected edge of every 2-cycle and alternating edges of every longer even cycle. In each odd cycle fix a vertex \(x\). With probability one half, isolate \(x\) and match the rest along the cycle. Otherwise keep the three-vertex path through \(x\) and match the remaining vertices. Use independent choices across odd cycles.

The union is a zero-reward forest with \(R\ge2\) paths because each path has at most three vertices. Under the independent choices, every \(q_u=2-\deg_F(u)\) has mean one. For distinct \(u,v\), \(\mathbb E(q_uq_v)=1\) because only the fixed vertex can vary in each odd cycle. Since \(2R=\sum_u q_u\), the factor \(2(R-1)/(n-2)\) has mean one. Multiply each forest's probability by this factor before joining its paths.

Given the forest, the expected multiplicity of a connector \(uv\) between different paths is \(q_uq_v/[2(R-1)]\), including when \(R=2\). Count the two directed ways one path can follow the other and average their endpoint orientations. For vertices on the same path the multiplicity is zero. Averaging with the modified probabilities cancels \(2(R-1)\), so every connector has probability at most \(\mathbb E(q_uq_v)/(n-2)=1/(n-2)\), with the expectation on the original independent choices. Summing against the nonnegative rewards gives \(m\le\sum_e r_e/(n-2)\), proving (3). The [minimum-tour audit](min_derangement_audit.md) also gives an equality example at each order.

## Consequence for arbitrary symmetric rational weights

For every fixed \(\rho<7/9\), including \(19/25\), these estimates imply a deterministic polynomial-time differential \(\rho\)-approximation. In normalized rewards, obtain a triangle-free 2-matching of weight \((1-\epsilon)M\) or more by applying the weighted triangle-free 2-matching PTAS: the optimal Hamiltonian cycle is feasible in its relaxation. Complete its path components to an additional cycle if they contain at least four cities in total. If only one to three cities lie outside the cycles, break the cheapest edge of all existing cycles and insert those path components between its endpoints. They use at least \(n-3\) cycle edges, so the loss is at most \(1/(n-3)\) of the returned weight. With no paths there is nothing to add. This gives the necessary triangle-free spanning cover with reward at least \((1-\epsilon)(1-1/(n-3))M\). The PTAS applies to nonnegative rational weights and has deterministic bounded local search. [Bosch-Calvo, Grandoni, Kobayashi and Noguchi, Theorem 1](https://arxiv.org/abs/2603.09144)

For both parities, (3) gives \(\mu/4\ge m/2-m/[2(n-1)]\). Substituting this and the cover bound into (1), and using \(m\le M\), gives a tour of reward at least \(3M/4+m/2-\xi M\), where
\[
 \frac34\left(\epsilon+\frac1{n-3}\right)
 +\frac{123}{4(n+12)}+\frac1{2(n-1)}
 \ \le\ \xi=\frac{3\epsilon}{4}+\frac{33}{n-3}
 \qquad(n\ge21).
\]

Return the better of the new tour and the ordinary \(4/5\)-approximation under the same normalized rewards. In the limit of small PTAS error and large \(n\), the two guaranteed values divided by \(M\) are \(3/4+(m/M)/2\) and \(4/5\), by (1) and (3). They meet at \(m/M=1/10\), yielding differential value \((4/5-1/10)/(1-1/10)=7/9\). Below this breakpoint the ordinary guarantee suffices; above it the random-cut guarantee suffices. Since \(\mu\le M\), (3) also bounds \(m/M\le(1+o(1))/2\), so converting additive losses of order \(o(M)\) to losses on \(M-m\) is uniform. Pick a fixed small PTAS error and a fixed finite size threshold for any strict \(\rho<7/9\), solving smaller instances exactly. [Dudycz, Marcinkowski, Paluch and Rybicki, ordinary \(4/5\)](https://arxiv.org/abs/1512.09236) · [Amano and Makino, previous differential \(3/4\)](https://doi.org/10.1016/j.tcs.2025.115435)

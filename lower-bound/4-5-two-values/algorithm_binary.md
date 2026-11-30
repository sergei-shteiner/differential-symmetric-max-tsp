# Differential approximation for two symmetric edge prices

**Claim.** On a complete undirected graph with two edge prices, a deterministic polynomial-time algorithm returns a tour of length at least
\[
\frac45 M+\frac15 m,
\]
where \(M,m\) are the longest and shortest tour lengths. The proof uses the ordinary [4/5 approximation of Dudycz, Marcinkowski, Paluch and Rybicki](https://arxiv.org/abs/1512.09236). Affine normalization reduces the input to edge prices zero and one. The result also applies to shortest tours by interchanging the two prices. Three or more arbitrary prices are beyond this proof.

The same guarantee holds when a representation \(w_{uv}=p_u+p_v+a+c\,h_{uv}\) is supplied, where \(h_{uv}\in\{0,1\}\), \(c>0\), and the vertex and common charges are arbitrary. Every tour then has weight \(2\sum_v p_v+na+c\sum_{uv\in T}h_{uv}\). Running the binary algorithm on \(h\) and using the original weights therefore preserves the differential inequality. This statement assumes the decomposition is available.

## Closure of the graph of ones

Let \(H\) be the graph of ones. While two nonadjacent vertices \(u,v\) satisfy \(d_H(u)+d_H(v)\ge n\), add \(uv\) to \(H\) and record the addition. There are at most \(\binom n2\) steps. Each step permits recovery of an original tour of at least the price of any specified new tour. To see this, delete \(uv\) if used and orient the remaining path from \(u\) to \(v\). Index its \(n-1\) arcs \(x\to y\). The conditions \(uy\in H\) and \(vx\in H\) each hold on \(d_H(u)\) and \(d_H(v)\) arcs respectively. Some arc satisfies both conditions. It is interior because \(uv\notin H\). Replace \(uv,xy\) by \(uy,vx\), two old edges of price one. Reverse the additions in reverse order to lift all tours from the closed instance. In particular its maximum equals \(M\) and its minimum \(m'\) satisfies \(m'\ge m\).

Let \(G\) be the complement of the closed \(H\). For every edge \(uv\) of \(G\),
\[
d_G(u)+d_G(v)\ge n-1.
\]

## The assignment lower bound misses the shortest closed tour by at most one

Let \(b\) be the minimum price of a derangement of the vertices with the closed prices. Directed 2-cycles are permitted, and a Hamilton tour orients to a derangement, so \(b\le m'\). Set \(k=b+1\), add \(k\) universal vertices to \(G\), and write \(N=n+k\). For an original edge \(uv\), the new degrees sum to at least \(n-1+2k\ge N\).

For \(1\le i<N/2\), suppose \(i\) vertices have degree at most \(i\). Choose \(i\) of them as a set \(L\). All are original vertices. Of their \(i\) outgoing arcs in a minimum derangement, at least \(i-b\) have price zero and end at distinct original neighbours. Each such neighbour has new degree at least \(N-i\). The \(k\) universal vertices also have degree at least \(N-i\). Consequently at least \(i+1\) vertices have degree at least \(N-i\) (also when \(i<b\), since \(k>i\) then).

This is Chvátal's Hamiltonian degree-sequence condition. For completeness, it implies Hamiltonicity by the edge addition argument above. The condition persists as edges are added. In a complete closure there is a Hamilton cycle to lift. Otherwise choose a remaining nonedge \(uv\) with maximum degree sum, naming its ends so \(d(u)\le d(v)\). Let \(i=d(u)\). Universal vertices ensure \(i\ge1\); closure ensures \(i<N/2\). All \(N-1-d(v)\ge i\) nonneighbours of \(v\) have degree at most \(i\). The \(N-1-i\) nonneighbours of \(u\), and \(u\) itself, all have degree at most \(d(v)<N-i\). This contradicts the required \(i+1\) vertices of degree at least \(N-i\).

Deleting the universal vertices from a Hamilton cycle leaves at most \(k\) disjoint paths covering the original vertices; a single isolated vertex counts as a path. Joining the paths cyclically in the complete original graph uses at most \(k\) edges of price one. Hence
\[
b\le m'\le b+1.
\]

## Prepaying a bounded set of edges in ordinary Max-TSP

Suppose an algorithm returns a factor \(\rho\) of the maximum for complete undirected graphs with nonnegative weights \(r\). Let \(F\) consist of at most two edges of an optimum tour. There is a polynomial algorithm finding a tour of weight at least
\[
\rho\,\mathrm{OPT}_r+(1-\rho)r(F)
\]
without knowing \(F\) or the optimum tour. For \(n<6\), use exhaustive search. Otherwise contracting the nontrivial path components of \(F\) leaves at least four vertices. Regard these components and the untouched singleton vertices as blocks.

Enumerate \(F\). For each nonsingleton block, guess two distinct neighbouring blocks on the contracted optimum cycle and which endpoint of its path faces which neighbouring block. The guesses concern at most four endpoints. Define weights on the complete graph of blocks as follows. When two singletons meet, use their original edge weight. When a nonsingleton meets a block omitted from its guessed neighbour list, use zero. For all remaining pairs use the original edge weight at the designated endpoints, using the sole vertex for a singleton. Run the ordinary approximation on this smaller graph.

For any resulting block tour, all edges to neighbours omitted by either endpoint have reduced weight zero. At a nonsingleton block, any incident edge with positive reduced weight therefore uses a guessed neighbour. If two such edges occur, they request different path endpoints. Orient each block to respect all such requests. Expanding gives a tour with weight at least the reduced tour's weight plus \(r(F)\), since every newly connected edge has nonnegative original weight. For the guesses from an optimal tour, its contraction has weight \(\mathrm{OPT}_r-r(F)\). Taking the best expanded result gives the claim. The same construction works for any fixed bound on the number of guessed edges.

## Exact four-fifths on binary input

Take optimal *integral* row and column potentials \(u_v,v_v\) for the minimum-weight bipartite assignment with forbidden diagonal and integer closed prices. Integrality follows from total unimodularity of the bipartite assignment dual constraints. Symmetry gives half-integral potentials \(p_v=(u_v+v_v)/2\) with \(p_x+p_y\le w_{xy}\) and \(2\sum_vp_v=b\). Each residual \(r_{xy}=w_{xy}-p_x-p_y\) is nonnegative and half-integral; every tour's weight decreases by \(b\).

The maximum residual tour value \(M-b\) is an integer. If it vanishes, every closed tour is optimal and its lift attains \(M\) in the original instance. Otherwise an optimal residual tour has one edge of weight at least one, or at least two edges of weight at least \(1/2\). Choose the corresponding set \(F\) of at most two edges with \(r(F)\ge1\). Apply the prepaid-edge lemma with \(\rho=4/5\). Adding back the common constant \(b\) and lifting through the recorded closure steps gives
\[
A\ \ge\ b+\tfrac45(M-b)+\tfrac15
=\tfrac15(4M+b+1)\ \ge\ \tfrac15(4M+m).
\]
The last inequality uses \(m\le m'\le b+1\). Neither extremal tour is needed by the algorithm. Its polynomial degree can be large because the enumeration includes guessed endpoints and neighbours.

Without the prepaid-edge argument, the same proof gives the additive bound \(A\ge(4M+m-1)/5\). The independent argument below shows how fixed integral range can alternatively be handled exactly.

## Handling bounded range without an optimal-tour oracle

A quartet of distinct vertices is defective if its three pair-sums are not all equal. In an appropriate ordering \(a,b,c,d\), the paths \(a,b,c,d\) and \(a,c,b,d\) have the same endpoints and integral weights differing by at least one. A family of \(t\) disjoint defective quartets produces two Hamilton tours differing by at least \(t\): order the blocks and the remaining singleton vertices cyclically, use the lighter path in every block for one tour and the heavier path in every block for the other. If there is just one block, close its path by its endpoint edge. Thus \(t\le\Delta\).

Fix \(L=\lfloor1/(5\varepsilon)\rfloor\), and greedily pack disjoint defective quartets until obtaining \(L+1\) or reaching maximality. In the first case \(\Delta\ge L+1>1/(5\varepsilon)\), and the additive bound already implies differential ratio at least \(4/5-\varepsilon\). In the second case their union \(X\) of at most \(4L\) vertices hits every defect. On \(R=V\setminus X\) there are potentials \(q_v\) such that \(w_{uv}=q_u+q_v\). To see this for \(|R|\ge3\), solve for the three potentials on a base triangle \(a,b,c\), then set \(q_x=w_{ax}-q_a\). Equality of pair-sums on \(a,b,c,x\) supplies the correct prices from \(b,c\) to \(x\). Equality on \(a,b,x,y\) supplies all remaining pair prices. The cases \(|R|\le 2\) are immediate.

Extend \(q_v=0\) on \(X\). Subtracting endpoint potentials leaves only edges incident to \(X\) with possibly nonzero price. Enumerate the two tour neighbours of each \(x\in X\), at most \(n^{2|X|}\) choices. Reject inconsistent choices on edges within \(X\), degrees exceeding two, and cycles of length less than \(n\). A full cycle is already a solution. Otherwise the prescribed edges form vertex-disjoint paths and isolated vertices, and their available ends all belong to \(R\), since every \(x\) already has degree two. Join the components in any cyclic order to obtain a Hamilton tour; all joining edges have residual price zero. Maximizing over this enumeration therefore solves the bounded branch exactly. A feasible tour always exists and the original optimum occurs in the enumeration. The algorithm does not need to know \(m,M\) or \(\Delta\).

The known [ordinary 6/7 approximation to binary Max-TSP](https://eccc.weizmann.ac.il/report/2005/069/download/) can also be run directly on the original or the closed instance, giving \(A\ge 6M/7\). For example this alone certifies a differential \(4/5\) whenever \(m\le 2M/7\). The additive-one argument gives a uniform bound even when the minimum is larger.

## A barrier for the reduction to assignment with three prices

For each \(j=1,\dots,k\), take four vertices \(u_j,v_j,c_j,d_j\). Within each block, price \(u_jv_j\) at \(-1\), price \(u_jc_j,c_jd_j,d_jv_j\) at \(+1\), and make every other edge zero, including all interblock edges. Adding one everywhere gives three nonnegative prices without changing any differential scores.

For \(k\ge2\), the minimum tour costs \(-k\): visit the ordered blocks \((u_j,v_j)\) for all \(j\), then all \(c_j\) in order, then all \(d_j\) in order. The maximum is \(3k\), attained by concatenating the paths \(u_j,c_j,d_j,v_j\). The minimum derangement costs \(-2k\), using each \(u_jv_j\) in both directions and cycling separately through all \(c_j\) and through all \(d_j\). Thus \(m-b=(M-m)/4\).

The weighted bottleneck-assignment test also leaves every edge unchanged. For a candidate edge \(uv\), the test minimizes \(\max_{x\to y}(w_{uy}+w_{vx}-w_{xy})\) over perfect assignments from \(V\setminus\{v\}\) to \(V\setminus\{u\}\) with fixed points forbidden. It raises \(w_{uv}\) only when the resulting value is larger. The companion checker verifies this directly for one and two blocks. For an edge in one block use its one-block witness; if its endpoints are in distinct blocks use the two-block witness. Extend the witness to every other block using both orientations of \(u_jc_j\) and \(v_jd_j\). Each such directed arc \(x\to y\) meets \(w_{uy}+w_{vx}-w_{xy}=-1\le w_{uv}\), as required.

For this family the shifted ordinary guarantee \((4M+b)/5\) yields exactly three quarters of the range. Prepaying a fixed number \(t\) of edges changes this analysis by at most \(O(t/k)\) in differential ratio. Indeed, on every optimal symmetric assignment dual, \(p_{u_j}+p_{v_j}=-1\). For \(k\ge3\), every interblock pair of vertices from \(\{c_j,d_j\}_{j=1}^k\) can occur in a zero-cost derangement of those vertices. One may pair the chosen two vertices, then match all remaining vertices between distinct groups of size at most two; the largest group contains at most half the remaining \(2k-2\) vertices. Complementary slackness therefore gives \(p_x+p_y=0\) for every such interblock pair. Three distinct groups force all these potentials to be zero. For every \(u_j,v_j\), a zero edge to one of those vertices implies its potential is at most zero, so both potentials lie in \([-1,0]\). Every residual edge therefore has weight at most 3. This limits what the ordinary lower bound and bounded prepayment certify. The family itself has the explicit optimal tours given above.

## Verification

[Lean exchange and orientation lemmas](algorithm_lifting.lean) cover the existence of an overlapping pair of path incidences by counting, permutation of all tour vertices under the Ore exchange, the tour-price inequality after reversing an arbitrary path segment, and simultaneous orientation of arbitrarily many blocks with compatible requests. [Degree, projection and endpoint lemmas](algorithm_degree.lean) formalize the assignment count, the degree condition, the cost of deleting universal vertices, and the final prepaid-edge arithmetic. [Hamiltonian closure and binary preprocessing](algorithm_ore.lean) proves the graph-theoretic part end to end. It builds a spanning tour under Chvátal's criterion, lifts arbitrary tours one Ore exchange at a time, and gives the short-tour witness directly on the preprocessed graph of any binary input. These files compile under Lean 4.14.0 without proof placeholders. The assignment-dual construction, the ordinary approximation solver, the end-to-end contraction implementation and its runtime are justified in prose.

[The independent finite checker](algorithm_binary_check.py) tests \(b\le m'\le b+1\), preservation of the maximum and tour lifting on every one of the 1,249 unlabelled binary graphs with 3–7 vertices. It also checks 6,000 block-tour expansions from sampled optimum branches and the finite witnesses underlying the three-price family.


From the repository root, run the finite checker with NumPy and NetworkX installed. For the Lean proof, use Lean and Lake 4.14.0 on `PATH` and a built Mathlib v4.14.0 checkout. The target `algorithm_ore` also builds its degree and tour-lifting dependencies in a fresh directory. [Mathlib revision and cache setup](../../upper-bound/2449-2454-wheel/README.md#reproducing-the-verification)

```sh
python3 -B lower-bound/4-5-two-values/algorithm_binary_check.py
python3 -B upper-bound/2449-2454-wheel/check.py /path/to/mathlib4 --target algorithm_ore
```

# Testing a directed-to-symmetric gap reduction

Let a directed graph on $n\ge3$ cities have arc rewards in $\{0,1\}$.
Construct a complete undirected graph on ports $i^+,i^-$.
Assign the edge $i^+j^-$ the directed reward of $i\to j$, for distinct
cities $i,j$. Give $i^+i^-$ a bonus $b_i$ and all same-side edges
weight zero. A directed tour of score $T$ encodes as a symmetric tour
of score $T+\sum_i b_i$.

## An exact local bonus

Set $b_i=2$ if city $i$ has at least two positive incoming and two
positive outgoing arcs. Otherwise take $b_i=1$.
Then every symmetric tour can be rounded in polynomial time to an encoded
tour of at least the same weight.

To prove this, take a missing pair edge $xy=i^+i^-$, and temporarily
orient the current tour. The two valid 2-opt repairs delete either the
two predecessor edges of $x,y$, or their two successor edges. In each
case insert $xy$ and the edge connecting the other two new endpoints.
Neither repair deletes a pair edge, since pairs form a matching and
the pair of both $x$ and $y$ is missing. Each removed edge has weight
at most one. If $b_i=1$, one of $x,y$ has at most one positive
incident nonpair edge in the whole graph. The four candidate deletions
have total weight at most three. One repair therefore loses at most one.
If $b_i=2$, both repairs lose at most two. Repeating preserves weight
and inserts all pairs.

Contract the pairs. The resulting undirected cycle on the original cities
selects at most one positive incoming and at most one positive outgoing
arc at each city, since each of the two ports has just one remaining
incident edge. A directed cycle made of selected positive arcs would also
be a cycle in this single undirected Hamiltonian cycle, so it must contain
every city. Otherwise the positive arcs form disjoint directed paths,
including isolated vertices. Link these paths in any order in the complete
directed graph and encode the resulting directed tour.

Thus the lifted maximum is $n+B+M_D$, where $M_D$ is the directed
maximum and $B$ counts cities with at least two good arcs in each
direction. I did not establish a low enough value of $B$ on a known
hard family to improve the unrestricted differential TSP hardness bound.

## Two small exact obstructions

* On three cities with just the arcs $0\leftrightarrow1$ and
  $0\leftrightarrow2$ of weight one, both directed tours have value two.
  A uniform pair reward $b<2$ permits the lifted tour
  $0^+,1^-,1^+,0^-,2^+,2^-$ of value $2b+4>3b+2$.
  Thus the uniform threshold $b=2$ is sharp for equality of the optima
  up to the encoded-tour offset.
* On three cities with positive arcs precisely $0\to1\to2\to0$, the
  directed extrema are zero and three. For any nonnegative uniform bonus
  $b$, the lifted extrema are zero and $3b+3$. A tour attaining zero
  is $0^+,1^+,2^+,1^-,0^-,2^-$. The encoding of the worst directed
  tour has value $3b$. Its differential quality in the target equals
  $b/\left[b+1\right]$, even though its quality in the source equals zero.
  Making a forcing bonus large can therefore erase the entire approximation
  signal while still preserving the exact optimum.

The accompanying Lean file proves the two three-city statements and the
local integer inequality used in the repair. It imports the permutation
completeness theorem from [PathCoverBarrier.lean](../support/PathCoverBarrier.lean). The general rounding
proof above is on paper.

The vertex-doubling idea has a classical exact-optimization precedent.
The finite-bonus construction and differential analysis above are worked
out here. [Jonker and Volgenant (1983)](https://www.sciencedirect.com/science/article/pii/0167637783900482).

# An exact set-cover encoding in symmetric Hamiltonian tours

Let a nonempty family of indexed, nonempty sets cover a universe of at least two elements. Write $I$ for the number of incidences, $m$ for the number of sets and $\tau$ for the minimum size of a cover. There is an explicitly constructible complete undirected graph with binary rewards on $N=3I$ cities such that

$$\max_T w(T)=N-\tau.$$

A cover of size $k$ gives a tour using at most $k$ zero edges. From *any* tour using $k$ zero edges one can recover a cover of size at most $k$. Both conversions take polynomial time. When every set contains at least two elements and every element occurs in at least two sets, the same statements hold with $N=3I-2m$.

## Construction and completeness

Give the incidences in each set a linear order, and those of each element a cyclic order. For incidence $i$, use two ports $p_i,q_i$ and a midpoint $t_i$. If $j$ is the next incidence of the same element, add the two positive edges $q_it_i,t_ip_j$. Within a set with incidences $i_1,\dots,i_r$, add the flexible edges $p_{i_a}q_{i_b}$ for all $a\le b$. Every listed edge has reward one, and all other edges have reward zero. The diagonal edges $p_iq_i$ together with all midpoint edges form a cycle $C_u$ for each element $u$, even for an element occurring once.

For a given cover, assign each element to one selected set containing it. In $C_u$ delete the diagonal at its assigned incidence $i$. This gives a spanning path of $C_u$ from $q_i$ to $p_i$. In each group assigned to the same set, concatenate these paths in increasing incidence order using flexible edges from an earlier $p$ to a later $q$. Connect the nonempty groups into a single cycle. Only their joining edges might have reward zero. For a single group containing the whole universe the path has at least three vertices and can be closed the same way.

## Decoding an arbitrary tour

Call a port irregular if its degree in the flexible edges used by the tour is zero or two. Select every set having an irregular port. Denote their number by $D$. Every selected set has at least two irregular ports. Indeed, the sum of flexible degrees within the set is even, as is the number of ports. A unique irregular port would make their difference odd.

In every other set the used flexible edges form a perfect matching. Each matched column index is at least its row index and the sums of the matched indices are equal. Every matched edge is therefore diagonal.

Charge each irregular port a distinct incidence of a zero tour edge. At flexible degree zero, its one midpoint neighbour can provide at most one of its two tour edges, so charge at the port itself. At flexible degree two, its edge to its midpoint is absent. Charge at that midpoint. If both ends of one midpoint request a charge, the tour misses both positive edges there and provides two distinct zero incidences.

Let $Z$ be the number of elements uncovered by the selected sets. For each of them, all incidences belong to unselected sets. Every positive tour edge incident to $C_u$ lies inside $C_u$, since the only used flexible edges there are diagonals. Because the universe has at least two elements, $C_u$ is a proper nonempty vertex set. The tour crosses its cut at least twice. Charge two zero incidences at vertices of $C_u$. These charges are disjoint for different uncovered elements and disjoint from all port charges, each of which lies in an element occurring in a selected set. Thus $2D+2Z\le 2k$. Adding an arbitrary incident set for each uncovered element gives the desired cover.

## Suppressing the two extreme ports of each set

Suppose $x$ has exactly two positive neighbours $y,z$, $z$ also has exactly two positive neighbours, and $yz$ has reward zero. Delete $x$ and promote $yz$ to reward one, assuming at least three vertices remain. Deleting $x$ from a tour never increases its zero count. If both old edges at $x$ were positive, the replacement $yz$ is positive. Otherwise the replacement costs at most one zero. Conversely, if the shortened tour uses $yz$, insert $x$ there. If it omits $yz$, the shortened tour must use a zero edge at $z$, whose only other positive neighbour is the other end of its original second edge. Insert $x$ on that zero edge and the count cannot increase. This constructive lifting applies to tours of every quality.

In each set suppress $q_{i_1}$ and $p_{i_r}$. Their only flexible neighbours are their respective diagonal partners, which survive when $r\ge2$. Their other neighbours are midpoints, which always survive and keep degree two. Even when both terminals of a midpoint segment undergo suppression, their diagonal partners belong to different sets because the associated element occurs at least twice. The two resulting terminals are distinct and the promoted edge was absent. The operations delete exactly $2m$ vertices and the reverse lifting reconstructs a tour in the original graph for the decoder above.

## What gap would be sufficient?

For a common parameter $N$, a hard source promise $\tau\le y$ versus $\tau\ge z$ gives a differential ceiling $(N-z)/(N-y)$. In the YES case the returned weight is at least $\alpha(N-y)$ by nonnegativity of the minimum. In the NO case every tour has weight at most $N-z$. A cutoff strictly below $99/100$ follows when $100(z-y)>N-y$, with a uniform strict margin after normalization for an asymptotic family.

For $B$-regular Vertex Cover, take one set per vertex and one element per edge. On an $n$-vertex input, $I=Bn$, $m=n$, $N=(3B-2)n$ and $\tau\ge n/2$. A differential $\alpha$-algorithm recovers a cover of size at most $\tau+(1-\alpha)(N-\tau)$, hence has ordinary cover factor at most $1+(6B-5)(1-\alpha)$. With $B=4$ the published $53/52$ hardness gives the direct ceiling $987/988$. This value is weaker than the project's $461/462$. The constant can transfer exactly to the three-price metric palette $\{1,2,3\}$ on these bounded-degree positive graphs by adding independent-set vertex potentials and shifting all weights. The strict-margin four-group perturbation also works for prescribed rational palettes and stronger promises on the density of each price. [Chlebík and Chlebíková, Corollary 18](https://pure.port.ac.uk/ws/portalfiles/portal/1887750/3DM_JOURNAL_revision_old.pdf) · [ternary embeddings](../485-486-three-price-embedding/hardness.md)

The executable check builds the graph, constructively lifts and decodes tours, enumerates minimum set covers, and computes exact tour optima independently by Held–Karp on small systems. Run `python3 upper-bound/7163-7188-paired-contacts/direct_cover.py` from the project root. [Checker](direct_cover.py)

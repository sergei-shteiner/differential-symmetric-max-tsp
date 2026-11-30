# Assignment certificates for two price thresholds

Let $B,C$ be binary symmetric edge masks on a complete graph, with objective $B+sC$, where $0<s\le1/150$. A deterministic polynomial algorithm guarantees differential ratio $4/5-6s$. In particular this is at least $76\%$ if the smaller of the two adjacent price gaps is at most $1/150$ of the larger gap. It is above $7/9$ for $s<1/270$. The masks need not be nested.

## A derangement decomposition

View a derangement $D$ as a spanning undirected multigraph of degree two, allowing two parallel copies of an edge. In deterministic polynomial time one can construct three Hamiltonian cycles $H_1,H_2,Q$ with the multiset identity $H_1+H_2=D+Q$.

In each cycle of $D$, color its edges alternately red and blue, so that on an odd cycle just one pair of consecutive edges has the same color. The two edge colors are present on every cycle, and each monochromatic subgraph is a linear forest. Complete each color independently to a Hamiltonian cycle in the complete graph. Give the added edges the color of their corresponding tour. The added multigraph $Q$ has degree two everywhere. At any vertex incident to both colors of $D$, the two added incidences also have distinct colors. Hence some component of $Q$ is mixed. If a different component remains, choose an edge there and an edge of the same color in the mixed component. Within the Hamiltonian tour of this color replace those two edges by the cross-pairing that preserves a single tour. Either cross-pairing joins the two distinct $Q$-components. The merged component retains edges of both colors since all newly inserted edges have the color of those removed. Repeat. This includes components of length two in $Q$. Exact solution handles graphs of fewer than four vertices.

Consequently if $b$ is the minimum assignment value with forbidden diagonal, $m_B=\min B(T)$, $M_B=\max B(T)$ and $u=M_B-m_B$, then

$$
0\le g:=m_B-b\le u.
$$

Indeed, for a minimum assignment the constructed $Q$ has $B(Q)=B(H_1)+B(H_2)-b\ge m_B+g$. It is available to the algorithm even though $m_B$ need not be known.

## Splicing positively reduced arcs

Take optimal integral directed assignment dual potentials $p_i,z_j$ with $r_{ij}=B_{ij}-p_i-z_j\ge0$ for $i\ne j$. On every oriented Hamiltonian cycle $P$, the sum of reduced costs is $B(P)-b$. At most $B(P)-b$ directed arcs on $P$ have positive reduced cost. To make another cycle $U$ have $B$-score at least $B(P)$, it suffices to install each of those arcs, preserving their chosen directions.

If not all arcs are prescribed, they form disjoint directed paths. Install each path in order from its start. For a missing arc $x\to y$, relocate the single vertex $y$ to immediately after $x$ in the current oriented tour. This changes at most three arcs, including the adjacent reverse-order case. Vertex $y$ has no previously prescribed incident arc, and $x$ has no previously prescribed outgoing arc. All earlier installed arcs are retained. If all arcs are prescribed, use $P$ itself, modifying at most $n$ edges, and in this case $n\le B(P)-b$. Since $C$ is binary, the splice loses at most $3(B(P)-b)$ units of $C$ compared with $U$.

Take as $P$ the better, in $B$, of $Q$ and the [binary differential four-fifths algorithm](../4-5-two-values/algorithm_binary.md). Put $t=B(P)-m_B$. Then $t\ge(4/5)u$, and the derangement certificate gives $g\le t$. Thus splicing with this $P$ sacrifices at most $3(t+g)\le6t$ units of $C$. For the analytical lower bound on the true minimum, apply the same construction to the binary complement of $B$, using an *optimal* tour on that complement. This tour has complement range gain $u$, and complement assignment gap at most $u$. Splicing it with a minimizer of $C$ fixes the minimum score of $B$ and costs at most $6u$ units of $C$.

## Differential arithmetic

Shift scores by $m_B+s\min C$ and write $v=s(\max C-\min C)$. The shifted extrema $h,l$ satisfy $h\le u+v$ and $l\le6su$. Return the better of $P$ and its splice installed on a binary four-fifths solution for $C$. Its shifted score $A$ satisfies

$$
A\ge (4/5)u,\qquad
A\ge(1-6s)t+(4/5)v\ge(4/5)(1-6s)u+(4/5)v.
$$

Set $r=4/5-6s$ and take the second lower bound with coefficient $5r/4$ and the first with the remaining coefficient. This gives
$$
A\ge(4/5-6sr)u+rv=r(u+v)+(1-r)6su\ge rh+(1-r)l.
$$

For three prices, subtract the common price, divide by the larger gap and take the two threshold indicators in decreasing gap order. The algorithm does not use $m_B,M_B$ or $g$. It uses two binary four-fifths calls, one assignment computation and a polynomial number of cycle exchanges. The same reasoning holds throughout $0<s\le 2/15$, where its ratio remains nonnegative, although stronger guarantees are available outside the stated regime.

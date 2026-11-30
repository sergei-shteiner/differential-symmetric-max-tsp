# How much would have to change to cross 99%?

Let a reduction have shortest reward m, YES maximum at least Y, and NO maximum at most Z. A deterministic differential algorithm of ratio a returns at least aY+(1−a)m on the YES instances. A threshold test succeeds when this exceeds Z. Thus the quantity to improve is the separation divided by the attainable reward range. Adding a constant to every edge changes neither quantity. The result below concerns the existing tour construction and this way of making the decision.

## The original parity construction

For example, consider the two incompatible equations $x\oplus y\oplus z=0$ and $x\oplus y\oplus z=1$. If each occurrence of $x$ gets its own value, the route can encode $x=0$ in the first equation and $x=1$ in the second, with $y=z=0$ throughout. Both checks would succeed. A consistency graph must charge enough for such disagreements. Simply chaining copies together lets one or two broken equalities flip a long group of occurrences.

Write E for the number of source XOR equations and d for the fixed occurrence count. Let a consistency wheel contain d contacts and c checkers, with density ρ=1+c/d. The hybrid uses 3E/d wheels. The number of binary equations per wheel is d+3c/2, so that m₂/E=(9ρ−3)/2. The symmetric tour construction has

$$N=8m_2+27E+9E/d+1=(36ρ+15+9/d)E+1.$$

YES instances have a tour of binary reward N−o(E). On NO instances the upper limit supplied by the decoder is N−E/2+o(E), in the limit of vanishing source error. Here the error fraction is chosen first and the occurrence count then fixed for each strict hardness margin. The limiting ceiling for density ρ is

$$R(ρ)=1-\frac{1}{2(36ρ+15)}.$$

With the previous ρ=19/3 this gives 485/486. A ceiling strictly below 99/100 would require a leading coefficient strictly below 50 in N/E, or a larger gap for the same coefficient. With the unmodified eight-city gadget, even the hypothetical value ρ=1 gives N/E≥51 and R≥101/102. [Published symmetric gadget, Theorem 6(i)](https://arxiv.org/pdf/1201.5821) · [Regular XOR source and vertex count, Appendix A](https://arxiv.org/html/2611.09421#A1)

Two facts make the scale meaningful on these particular instances. First, a random Boolean assignment violates E/2 original equations in expectation. Some assignment therefore violates at most E/2, and all consistency equations can be satisfied by copying it. The encoding then gives a tour of reward at least N−E/2 even on a NO instance. Second, the original graph of unit-reward edges has O(N) edges: each gadget has bounded size and the construction adds a bounded number of connections per occurrence or equation. A uniform undirected Hamiltonian cycle uses each particular edge with probability 2/(N−1). The minimum reward is consequently O(1). The upper bound N on the YES maximum, the lower bound on NO maxima and the small minimum together prevent separation by a larger differential gap merely by sharpening the two trivial reward bounds on the same instances.

## A cut bound for every arrangement of contacts and every checker matching

Consider any circle with d contacts, c checkers and a perfect matching of its checkers. Assume that every cut has at least as many crossing edges as there are contacts on its smaller contact side. Take an even q with 2≤q≤d and partition the circle into q successive nonempty blocks, each containing at least L=⌊d/q⌋ contacts. The intervening checker strings can be put on either side of their block boundaries. Pick exactly q/2 blocks uniformly to form a cut. Both sides contain at least qL/2 contacts.

Edges of the circle inside a block never cross. There are q interblock circle edges. For each of these and each of the c/2 matching edges, the probability of crossing is at most q/[2(q−1)]: for different endpoint blocks the probability is exactly that number, while a loop of the quotient contributes zero. Averaging the amplifier inequality and canceling q/2 proves

$$ (q-1)\lfloor d/q\rfloor \le q+c/2.$$

For fixed even q, divide by d and take a lower limit along any family with d tending to infinity. This gives liminf c/d≥2(1−1/q). Taking arbitrarily large even q yields **liminf ρ≥3**. This argument uses no spacing or randomness hypothesis on how the wheel itself was made. The [Lean averaging proof](Frame.lean) works for an arbitrary quotient multigraph, including loops and repeated edges.

Consequently the limiting ceiling obtained by optimizing just the density in the present large-occurrence proof cannot be below **245/246 ≈ 99.59350%**. For a fixed finite d, the displayed finite inequality applies instead. This is a constraint on the construction; it supplies no algorithmic guarantee for TSP.

A weaker requirement on the wheel has a corresponding cost. Suppose every cut separates at least λ times the number of contacts on the smaller contact side, with 0≤λ≤1. The same block argument gives liminf c/d≥2λ. If a hybrid assignment violates B equalities and A original equations, rounding the minority copies for each variable changes at most B/λ original equations for λ>0. Source soundness therefore gives A+B≥λ(E/2−o(E)). With this decoder the limiting gap is λ/2 per equation, while the city coefficient is at least 51+72λ≥123λ. The resulting formula still has floor 245/246. The case λ=0 yields no separation.

## The consistency bottleneck extends beyond wheels

Let any undirected equality graph have d occurrence vertices of degree at most two, called contacts, and c other vertices of degree at most three, called checkers. Suppose every cut has at least λ times the number of contacts on its smaller contact side in crossing equality edges, for fixed 0<λ≤1. For every integer L≥1 the following inequality holds:

$$
\frac c2 \ \ge\ \lambda\bigl(d-\sqrt{(2L-1)d}\bigr)-\frac dL-1.
$$

Indeed, all contacts lie in one connected component, since otherwise a union of whole components would violate the cut requirement. Work just in that component. The degree sum bounds the total number of edges by d+3c'/2 when the component has c'≤c checkers. A spanning tree thus leaves at most c'/2+1 non-tree edges.

Root this tree at a leaf. Every vertex has at most two children. Working upwards, keep a connected unfinished block at a vertex until the blocks arriving from its children and the vertex itself contain at least L contacts. At that point close the block. Each closed block has between L and 2L−1 contacts, because each child contributed at most L−1 and a single vertex adds at most one. The only possible remaining block, at the root, has fewer than L contacts. This partitions the tree into at most d/L+1 connected blocks. Thus at most d/L tree edges join different blocks.

Give each block an independent uniform sign. Write wᵢ for its contact count and S=Σᵢwᵢσᵢ for the signed contact imbalance. The smaller side has (d−|S|)/2 contacts. Independence gives E[S²]=Σᵢwᵢ²≤(2L−1)d, so E|S|≤√((2L−1)d). Each edge between distinct blocks crosses with probability 1/2. Therefore the expected cut size is at most (d/L+c'/2+1)/2. Apply the cut requirement and rearrange. Zero-contact dangling subtrees have no effect on the inequalities.

Taking L=⌈d^(1/3)⌉ gives **liminf c/d≥2λ** even for arbitrary subcubic equality graphs. The same proof applied before substituting the degree bound shows that the connected component has at least λd−O(d^(2/3)) non-tree edges. The spanning tree has d+c'−1 edges, and the checker bound applies to c' itself. Thus the component has at least (1+3λ)d−O(d^(2/3)) equality edges. With three occurrences per original equation this requires at least 12 equality tests per original equation asymptotically at λ=1. Paying eight cities per equality and 27 per original equation then costs at least 123 cities per equation, even if the network uses vertices of lower degree. This count applies to redesigns retaining that consistency requirement and those costs. The tour construction itself has been proved for the specified circle topology.

[SparseConsistency.lean](SparseConsistency.lean) checks the finite independent-sign second moment, the bound on mean absolute imbalance for capped block sizes, and the edge-budget inequalities. The tree partition and the passage to a large-occurrence family are the arguments above.

## Jointly shrinking the four-port parity gadget and the wheel

In this architecture there are m₂+3E four-port parity gadgets and an additional 3E+9E/d+1 vertices. If each gadget used k distinct cities, contributed k cities to a binary YES tour, and preserved the same one-per-violation gap, the leading coefficient of the new count would be

$$C(k,ρ)=k(9ρ+3)/2+3.$$

For k≥4 and limiting ρ≥3 this is at least 63. Even an ideal four-city implementation on an ideal density-three wheel would give at best **125/126 ≈ 99.20635%** in this calculation. At ρ=19/3 the budget for a sub-99% result would be k<47/30. A reduction charging different weights for losses, sharing cities between gadgets, or encoding the original equations differently escapes this calculation. It does not bound arbitrary ternary reductions.

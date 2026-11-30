# A repeated-coordinate predicate for binary and three-price tours

The [shorter consistency circles](short_circle.md) give a stronger bound for the same predicate.

For any fixed $\alpha>1193221/1198080=0.995944344284188\ldots$, a deterministic polynomial-time differential $\alpha$-approximation of symmetric binary Max-TSP implies $P=NP$. The three-price embeddings apply at every fixed strict margin as in the [original construction](vector_cycle.md).

The new hard predicate is the binary simplex code on the fifteen nonzero vectors of $\mathbb F_2^4$. A codeword evaluates a linear functional on all fifteen vectors. Any two distinct nonzero coordinates are linearly independent and receive each of the four bit pairs equally often. Thus [Chan's hard additive source](https://eccc.weizmann.ac.il/report/2012/110/download/) applies. Use its completeness and uniform signed-word soundness, finite-accuracy unweighting and codeword sign balancing as in the [cycle-space proof](vector_cycle.md).

The base graph has fifteen vertices per part and 45 edges, with exactly three edges carrying each nonzero field label. Its explicit edge list is in the [Lean certificate](vector_label.lean). The labels at each vertex form a triple summing to zero. In one signed CSP block, build an edge contact for every one of the 45 edges, reading the block's coordinate of that edge's label. Different edge contacts carrying the same label read the same local signed source variable and must be included separately in the associated consistency graph. Satisfying codewords give an even edge set because every linear functional preserves the zero sum at each vertex.

As in the [bipartite-cover construction](vector_lift.md), lift each block to $D$ sheets with large girth, charge $N=26\cdot45Dm$ cities for $m$ blocks and use the two signal ends of every contact. A satisfying block lifts to an even edge set with at most $45D/g$ cycles. All source-independent completeness losses can be made arbitrarily small as a fraction of $N$.

For every fifteen-bit base word $a$, its odd vertices $T(a)$ are calculated from the labelled base edges. The certificate provides $I(a)\subseteq T(a)$ independent in the base graph. Its $D|I(a)|$ lifted vertices are initially odd. Each local deviation from the global bit at one edge changes parity at no more than one of these vertices. After paying for rounded circle disagreements and remaining odd hubs, the [independent-set charging lemma](vector_damage.lean) yields $2l\ge D\sum_j |I(a_j)|$ for every tour with $l$ missed unit rewards.

Across all 32768 fifteen-bit words the certified sum of $|I(a)|$ is 310976. Therefore

$$\frac{\mathbb E|I(a)|}{45}=\frac{4859}{23040},\qquad
1-\frac{\mathbb E|I(a)|}{52\cdot45}=\frac{1193221}{1198080}.$$

The [Lean file](vector_label.lean) checks pairwise independence, the zero syndromes of all sixteen codewords, cubicity, containment and independence of all [witnesses](vector_label_data.tsv), the sum over every source word, and the stated ratio. The [Python verifier](vector_label_certificate.py) independently constructs the witnesses by augmenting paths and verifies the sum; adding `--emit` regenerates the witness table. Source hardness, the consistency construction and the high-girth assembly still use the linked written proofs.

There is a limit to this entire labelled-base calculation. Fix a perfect matching of a cubic bipartite base. For uniform source bits every vertex syndrome is linear and hence either constant zero or balanced. The two syndromes on a matched edge are either equal nonconstant forms, independent nonconstant forms, or at least one is constantly zero. In every case the probability that at least one endpoint is odd is at most $3/4$. At most one of them can lie in an independent set, whence $\mathbb E |I|\le3|V|/8=|E|/4$. At 26 cities per edge the resulting numerical ceiling is at least $207/208\approx99.5192\%$. This is a bound on this proof method.

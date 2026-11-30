# A differential hardness ceiling of 1566361/1572864

Assume $P\ne NP$. For symmetric Max-TSP, no deterministic polynomial-time algorithm achieves any fixed differential ratio strictly greater than $1566361/1572864$ (99.586550395%). The reduction works for binary weights, exactly three weights, and the three-price metric palette $\{2,3,4\}$. This improves the previous project ceiling of $4699111/4718592$ by $7/1179648$, or about 0.0005934 percentage points. Whether the new endpoint is achievable and whether 99% can be excluded remain open. [Previous reduction](../4699111-4718592-parity-graph/rewired.md)

## One finite change to the reduction

The [edge list](parity_edges.txt) contains 45 rows. Each row names a left vertex and a right vertex, both numbered 0 through 14, and an input label from 1 through 15. Every vertex sees three distinct labels with bitwise XOR zero. Each label occurs exactly three times. If the labels are evaluated by any linear functional on four-bit vectors, the selected edges have even degree at every vertex. The sixteen such words form the same balanced pairwise independent simplex code used in the original reduction. A search over labellings found the listed graph. All of the bounds below can be reproduced directly from its 45 rows. [Source hardness theorem](https://eccc.weizmann.ac.il/report/2012/110/) · [Signed source, error bounds and selector construction](../4699111-4718592-parity-graph/vector_cycle.md)

For a fifteen-bit word $a$, select the edges whose label has value one. Let $T(a)$ be their odd-degree vertices, and let $s(a)$ be the maximum size of an independent subset of $T(a)$. Here is a direct way to count it. For each subset $U$ of the odd vertices on the left, take all odd vertices on the right outside the neighbourhood of $U$. Maximize the resulting size over $U$. Every independent set is contained in one of these candidates. Independent enumeration by bipartite matching gives the same sum. There are 2,048 distinct sets $T(a)$ and

$$
\sum_{a\in\{0,1\}^{15}}s(a)=312144,\qquad
\mathbb E_{a\text{ uniform}} s(a)=\frac{19509}{2048}.
$$

## Why the estimate applies to every tour

Fix the number $h$ of sheets per block and write $b$ for the number of signed constraints. Use a high-girth cover of the listed graph for each constraint. The consistency construction uses $1152hb$ cities. An independent set of odd vertices in the base pulls back to an independent set of $h$ times its size. Given any tour missing $L$ unit rewards, round the observed ports of every selector and take a single majority assignment to the source variables. Each selected hub that stays odd consumes a port discrepancy at that hub. Each selected hub that changes parity uses a changed contact. Independence ensures that the same contact can affect at most one selected hub. The consistency circles pay for those changes. The port discrepancies total at most $2L$ over all selectors. Thus the decoded words $a_j$ obey

$$
2L\ \ge\ h\sum_{j=1}^b s(a_j).
$$

The lift need not give the same rounded bit on different sheets. Only the final majority assignment is common to them. In YES, a satisfying codeword lifts to an even subgraph. Opening the resulting cycles costs at most $45hb/g$ for girth $g$, plus one per variable and at most $45h$ per failed block. Consequently the YES maximum is at least $(1152-\xi)hb$ for arbitrarily small fixed $\xi>0$ by choosing the construction parameters. These properties of the selector, covers and consistency circles apply to the listed graph by the degree, label and codeword checks above. [All-tour decoding](../4699111-4718592-parity-graph/vector_decoder.lean) · [Cover construction](../4699111-4718592-parity-graph/vector_lift.md) · [Consistency circles and finite parameters](../4699111-4718592-parity-graph/short_circle.md)

In NO the words of every assignment are within a chosen total variation distance $\eta$ of uniform. Since $0\le s(a)\le15$ (a perfect matching covers the two parts), any tour has reward at most

$$
\left(1152-\frac{19509}{4096}+\frac{15\eta}{2}\right)hb.
$$

For a differential $\alpha$ algorithm, nonnegative weights give reward at least $\alpha(1152-\xi)hb$ in YES. The limiting condition for strict separation is therefore

$$
\alpha>1-\frac{19509}{4096\cdot1152}=\frac{1566361}{1572864}.
$$

At a fixed strict margin set $\eta$ and $\xi$ small enough that $\alpha\xi+15\eta/2 < 1152\alpha-(1152-19509/4096)$. The fixed-size gadgets then give a polynomial-time decision algorithm for the NP-hard source. Doubling binary rewards and putting a middle reward on one former zero edge adds at most one to the doubled NO bound. Arbitrarily large inputs absorb that constant. Adding two to every edge preserves every differential value and gives the metric palette. [Exactly three prices and other prescribed palettes](../485-486-three-price-embedding/hardness.md)

## Reproduction and formalization

From the repository root run the following with Python 3.10+ and Lean 4.14.0 on the command path.

```sh
python3 -B upper-bound/1566361-1572864-parity-graph/verify_graph.py
```

The [Python checker](verify_graph.py) uses both a bipartite matching calculation and independent subset enumeration. The [Lean certificate](parity_graph.lean) reads the graph, constructs its own witnesses, checks their containment, independence and size bound, sums the scores over all 32,768 words, and proves the finite NO arithmetic and comparison of ceilings. The graph is its only new data file. The full implication from a polynomial-time TSP algorithm to $P=NP$ also uses the written PCP, cover and consistency arguments linked above.

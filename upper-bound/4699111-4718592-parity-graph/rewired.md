# A three-price hardness ceiling of 4699111/4718592

For every fixed $\alpha>4699111/4718592$ (about 99.587143792%), a deterministic polynomial-time differential $\alpha$-approximation for symmetric Max-TSP with exactly three weights $0,1,2$ would imply $P=NP$. The assertion holds also for the metric palette $2,3,4$.

Use the [shorter consistency circles and the all-tour decoder](short_circle.md) with the new [45-edge labelled graph](rewired_edges.txt). Each line gives a left vertex, a right vertex, and the input label in $\{1,\dots,15\}$. Each side has 15 vertices. Every vertex meets three labels whose four-bit xor vanishes, and every label occurs on three edges. Thus every word of the binary simplex code on the fifteen nonzero vectors of $\mathbb F_2^4$ has even degree at every selected hub. The code is pairwise independent. [Source hardness, Chan, Theorem 1.1](https://eccc.weizmann.ac.il/report/2012/110/download/)

There are $1152hm$ cities for $m$ source blocks with $h$ covering sheets apiece. The previous completeness construction applies unchanged: every satisfying block lifts to disjoint long cycles, and the variable cycles, shortfall from failed source blocks and cost of joining components can together be made an arbitrarily small fraction of the reward. On any tour with $L$ missed rewards, round the selectors and then take a majority in every source-variable consistency graph. For the resulting signed words $a_j$ and **any** independent subsets $I_j$ of their odd vertices the same charging gives

$$2L\ \ge\ h\sum_{j=1}^m |I_j|.$$

Indeed the inverse images of the pins are independent, so one changed contact can affect at most one of them. Every remaining odd hub requires its own discrepancy, and the consistency discrepancies pay for the changes. This quantifier permits choosing the pins after seeing the single decoded assignment. [Formal decoder](vector_decoder.lean)

The [witness table](rewired_witnesses.tsv) gives independent sets with total size **311696 over all 32768 input words**. The mean is $19481/2048$. For a NO source whose signed-word distribution is within $\eta$ of uniform in total variation, losses average at least $19481/2048-15\eta$ pinned vertices per block. Thus

$$W_{\rm NO}\le (1152-19481/4096+15\eta/2)hm.$$

The minimum tour value is nonnegative. In YES the approximation algorithm therefore earns at least $\alpha(1152-o(1))hm$, with the constant error made small for the fixed strict margin. Separating the two cases yields $1-19481/(4096\cdot1152)=4699111/4718592$. Doubling the binary rewards and giving one zero edge weight one perturbs the NO bound by at most one. Adding two to every edge then gives the metric palette and preserves the differential guarantee.

The [Python verifier](rewired.py) computes a matching and an independent set for each of the 2048 attainable syndromes. A second implementation enumerates left subsets to count independent sets and obtains the same total across all words. The [Lean certificate](rewired.lean) verifies the graph dimensions, the honest codewords, the independence of every stored witness, the sum over all words, and the finite NO inequality with source error. The graph was found by searching possible assignments of labels and their endpoints. The proof and verifier use only its explicit edge list.

## A limitation of cubic tests with repeated input labels

Suppose a cubic bipartite test graph with $n$ vertices in each part has three distinct input labels at each vertex, and its claimed honest words satisfy all vertex parities and support a balanced pairwise independent distribution. Input labels may repeat on different edges. For a uniformly random assignment of the logical input bits, any independent subset $I$ of the odd vertices satisfies

$$\mathbb E|I|\le 11n/16,\qquad \mathbb E|I|/|E|\le11/48.$$

Write $f_u$ for the three-coordinate parity at vertex $u$. Distinct triples defining such parities intersect in at most one label: otherwise subtracting their two zero parity equations on the honest words would force equality of two distinct input bits, contradicting pairwise independence.

Fix a perfect matching, which exists by cubic bipartite regularity. At most one vertex per matched pair can be selected. Let $b$ be the number of matched pairs with identical parity forms. A pair with distinct forms has an odd endpoint with probability $3/4$; a pair with identical forms has one with probability $1/2$. This bounds the expected number of available pairs by $3n/4-b/4$.

At least $2n-4b$ nonmatching edges have both endpoints in matched pairs with distinct forms, since deleting the $b$ exceptional pairs removes at most four nonmatching incidences per pair. For each such edge $uv$, consider the pattern in which $u,v$ are odd and their two mates are even. No required odd form equals a required even form. Equality along a matched edge was excluded. If the vertices on the same side, say $u$ and the mate of $v$, had equal forms, that triple and the distinct triple of $v$ would contain the labels of two edges at $v$. These two labels are distinct. This contradicts the intersection bound.

The prescribed pattern is consistent. Any linear relation among the four forms uses an even number of entries since every form has odd Hamming weight. A relation that contradicts this particular pattern must use exactly one of the two required odd entries and exactly one required even entry, and would equate their forms. Thus the probability of this pattern under independent uniform inputs is at least $1/16$. Whenever it occurs, the two available matched pairs cannot both contribute a vertex to $I$. Such conflicting nonmatching edges have degree at most two on the set of matched pairs: at a conflicting pair only its single odd endpoint can be involved. Therefore each omitted available pair covers at most two conflicts. Subtracting the expected number of conflicts divided by two gives

$$\mathbb E |I|\le 3n/4-b/4-\max(0,2n-4b)/32\le 11n/16.$$

At the present cost per edge this counting argument can exclude only ratios at or above $1-(11/48)/(256/5)=12233/12288$, about 99.5524%. Changing the labelled graph alone cannot establish the target below 99%.

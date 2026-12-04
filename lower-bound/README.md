# Differential approximation guarantees

| Full input class | Published differential benchmark | Strongest guarantee in the manuscript |
| --- | --- | --- |
| Two distinct rational weights | $3/4$ | $5/6$ (about 83.33%), including the endpoint. [Proof](5-6-two-values/README.md) |
| Exactly three distinct rational weights, with arbitrary spacing | $3/4$ | $4/5-\varepsilon$ for every fixed rational $0<\varepsilon<4/5$. [Proof](4-5-minus-epsilon-all-values/README.md) |
| Arbitrary symmetric rational weights | $3/4$ | $4/5-\varepsilon$ for every fixed rational $0<\varepsilon<4/5$. [Proof](4-5-minus-epsilon-all-values/README.md) |

**What Lean proves on unrestricted weights.** The self-contained algorithm attains $751/1000$ on every signed symmetric rational instance. Lean checks the tour, the differential inequality, the exact first halting time reported by the interpreter, and a polynomial bound on that time. [Operational verification](4-5-minus-epsilon-all-values/OperationalVerification.md) Lean also verifies two reductions on this input class. Given an ordinary polynomial-time $7/9$ algorithm on nonnegative weights, one obtains every fixed positive rational target below $7/9$. Given an ordinary polynomial-time $4/5$ algorithm, one obtains every fixed positive rational target below $4/5$. Each premise includes the quality and cost of the supplied ordinary program. The four-fifths paper's exchange construction has two documented gaps. [Unconditional $751/1000$ theorem](4-5-minus-epsilon-all-values/Differential751Verified.lean) · [Both conditional reductions](4-5-minus-epsilon-all-values/DifferentialEndpointReductions.lean) · [Exchange witnesses and scope](4-5-minus-epsilon-all-values/FourFifthsExchangeAudit.md) · [Rebuild the proof](4-5-minus-epsilon-all-values/README.md#verification)

For a complete undirected graph, let $m$ and $M$ be the weights of the shortest and longest Hamiltonian tours. A differential guarantee $r$ means that the algorithm returns a tour of weight at least $m+r(M-m)$. If all tours have equal weight, every tour meets the guarantee. The published $3/4$ baseline for two weights is due to Monnot, Paschos and Toulouse. A positive affine change maps any pair of weights to their palette $1,2$. Amano and Makino give $3/4$ for unrestricted symmetric weights, which also covers exactly three weights. [Definition in Lean](support/DifferentialTSP.lean) · [Monnot, Paschos and Toulouse](https://www.sciencedirect.com/science/article/abs/pii/S0377221702002229) · [Amano and Makino](https://arxiv.org/abs/2012.14079)

## Two weights, from $3/4$ to $4/5$

Normalize the weights to zero and one. Repeatedly add a high-weight edge between nonadjacent vertices whose degrees in the high-weight graph sum to at least the number of cities. Each addition can be reversed by exchanging two tour edges while preserving or increasing the returned weight. The closed graph has the same maximum tour weight $M$. Its minimum tour weight $m'$ and its minimum directed assignment cost $b$ satisfy $b\le m'\le b+1$. [Closure proof](4-5-two-values/algorithm_binary.md) · [Graph construction in Lean](4-5-two-values/algorithm_ore.lean)

Subtracting the symmetrized assignment potentials takes $b$ off every tour and leaves nonnegative half-integral edge weights. Whenever the residual optimum is positive, one or two of its edges carry at least one unit of weight. The algorithm enumerates these edges and their attachments, contracts them and applies the ordinary $4/5$ Max-TSP algorithm to each candidate. Restoring the edges recovers enough to guarantee $(4M+m)/5$ in the original instance. This improves the binary differential ratio by exactly $1/20$, or five percentage points. [Proof and verification scope](4-5-two-values/algorithm_binary.md) · [Dudycz et al., ordinary Max-TSP](https://arxiv.org/abs/1512.09236) · [Finite checks](4-5-two-values/algorithm_binary_check.py)

## Three weights and unrestricted weights, from $3/4$ to every fixed ratio below $7/9$

After subtracting assignment potentials, a minimum directed assignment uses only zero edges. Write $m,M$ for the resulting tour extrema and $\mu$ for the average tour weight. Paths extracted from the zero-cost assignment give $m\le(n-1)\mu/[2(n-2)]$. This makes the average weight of a joining edge useful when constructing a long tour. [Assignment normalization](7-9-minus-epsilon-all-values/assignment_center.lean) · [Mean-weight inequality](7-9-minus-epsilon-all-values/min_derangement_audit.md)

The algorithm returns the heavier of two tours. The ordinary Max-TSP algorithm gives the first tour weight at least $4M/5$. For the second tour, a weighted triangle-free 2-matching approximation scheme supplies a nearly optimal set of cycles and paths. The algorithm completes it to a cycle cover, cuts the cycles, and rejoins the paths. Deterministic choices preserve the weight proved by averaging. The second tour weighs at least $3M/4+m/2$ up to an explicit error controlled by the matching accuracy and the number of cities. [Matching algorithm of Bosch-Calvo et al.](https://arxiv.org/abs/2603.09144) · [Cutting and joining proof](7-9-minus-epsilon-all-values/approx_patching.md) · [Deterministic construction](7-9-minus-epsilon-all-values/approx_threshold_derandom.md)

Taking the weighted average of the two bounds with coefficients $5/9$ and $4/9$ gives $(7M+2m)/9$ up to that error. For each fixed $\varepsilon$, the algorithm chooses its precision and solves instances below a fixed size exactly. Its guaranteed ratio exceeds the previous $3/4$ by $1/36-\varepsilon$ whenever $0<\varepsilon<1/36$. For example, 77% is attained on both full classes under the stated algorithmic premises. The subsequent $32/41$ manuscript also reaches the $7/9$ endpoint under its premises. These are historical constructions. The later Lean reduction below $7/9$ uses an ordinary $7/9$ algorithm directly through the capped-centering argument. [Original finite parameters](7-9-minus-epsilon-all-values/README.md) · [Original formalization scope](7-9-minus-epsilon-all-values/FORMALIZATION.md) · [Lean reduction via capped centering](4-5-minus-epsilon-all-values/DifferentialEndpointReductions.lean)

## Three weights and unrestricted weights, from $7/9$ to every fixed ratio below $32/41$

A capped fractional simple 2-factor replaces the earlier minimum assignment. Its extreme points permit a zero-weight path forest with controlled endpoint degrees. The resulting estimate for the shortest centered tour strengthens the previous mixing argument. This raises the limiting guarantee by $1/369$, to about 78.04878%. [Proof and verification](32-41-minus-epsilon-all-values/README.md)

## Three weights and unrestricted weights, from $32/41$ to every fixed ratio below $4/5$

With a smaller edge cap, the zero-weight support carries a symmetric stochastic matrix with uniformly small entries. Matchings between random layers give a zero-weight path forest with few exposed endpoints at each pair of cities in expectation. Thus a short tour has negligible centered weight. A second use of the cap bounds the degree of the edges to avoid when recovering the long tour. This transfers the ordinary $4/5$ approximation to every fixed differential ratio below $4/5$, with deterministic running time polynomial for each fixed target. The limiting threshold rises by $4/205$ from its immediate predecessor $32/41$, or about 1.95 percentage points. [Proof, endpoint example and verification](4-5-minus-epsilon-all-values/README.md)

## Three weights and unrestricted weights, a sharper finite-size guarantee

For one deterministic polynomial-time algorithm on $n$ cities, the deficit from $4/5$ decreases from the preceding $O(n^{-1/6})$ to $8/(5\sqrt n)+O(1/n)$. A short tour is bounded by the total price incident to the endpoints of a zero-weight path forest. Rotating these endpoints controls their cost even when the underlying support is regular only in fractional edge weights. Greedy joining also reduces the number of costly repairs to the long tour. A second construction attains the endpoint on all rational weights in $2^{O(\sqrt n\log n)}$ times a polynomial in the input length. [The finite formula, subexponential result and verification](4-5-inverse-square-root-all-values/README.md) · [Rotation arguments of Christoph et al.](https://arxiv.org/html/2507.20500v1)

## A sharper coefficient at the same square-root rate

Comparing the ordinary output to a deterministic tour of at least the mean clipped weight improves the coefficient of $1/\sqrt n$ from $8/5$ to $16/(5\sqrt5)$. A third candidate from the triangle-free 2-matching scheme lowers the leading coefficient to 0.721 or less at fixed precision $1/1000$. At a million vertices the improved lower bound is 79.9276%, rounded down. [Formula and verification](4-5-mean-tour-all-values/README.md)

## Two weights, from $4/5$ to $5/6$

A bipartite minimum cover identifies a clique of high-price edges whose size controls the minimum tour weight. A weighted approximation on the rest of the graph and a second algorithm that inserts the clique into a binary core tour give complementary guarantees. The new ratio is attained on every binary input. [Manuscript and verification](5-6-two-values/README.md)

## Two results on restricted three-price input classes

- If the larger adjacent gap is at least $2779/5$ times the smaller, a splice of two binary solutions guarantees at least $4/5$ for every arrangement of the three prices. [Spacing and exact ratios](4-5-three-values-separated-prices/README.md)
- For a clique component of the minimum-price graph containing at least half of the cities up to a fixed deficit, the ratio reaches $6/7$ when the lower price gap is at least the upper one. A two-edge exchange reduces the relevant signed problem to an ordinary binary tour. [Theorem, extension and checks](6-7-three-values-large-minimum-clique/README.md)

## Exact four fifths on a separated cut, with unrestricted price values

A threshold separating within-part from crossing prices gives an exact $4/5$ algorithm when the two part sizes differ by a fixed constant or less. A parity test and a dynamic program recognize this condition. The proof also handles a supplied additive potential at each vertex and certain unbalanced cuts. With three prices the same transfer gives $6/7$ for any gap sizes if all high edges cross and all low edges stay within parts. [Theorem, construction and verification](4-5-all-values-separated-cut/README.md)

## Exact four fifths from positive edge weights after LP centering

A capped degree-two linear program supplies a vertex price at each city. Subtract those prices and keep the positive part of each centered edge. For a fixed integer $J\ge32$, put $d=\lfloor n/J\rfloor$. On large instances the algorithm attains $4/5$ if a maximum-cardinality simple 2-matching of positive edges has at most $n-(4d+2)$ edges. A second test compares positive prices to sums of nonnegative vertex charges and bounds the approximation errors with a polynomial-size LP. An accepted infinite family has unbounded positive price spread and growing negative cliques after centering. The proof includes the finite size cutoff and specifies how the choice of optimal dual prices affects acceptance. [Tests, exact endpoint and verification](4-5-all-values-positive-incidence-costs/README.md)

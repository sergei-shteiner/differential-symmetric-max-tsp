# A binary ceiling of 14520871599/14581760000

For symmetric differential Max-TSP with two distinct rational weights, a deterministic polynomial-time guarantee strictly above $14520871599/14581760000$ implies $P=NP$. The ceiling falls from 99.58487085% to **99.58243449%**. An exactly three-price embedding gives the same ceiling on the equally spaced metric palette $\{2,3,4\}$. [Previous binary record](../2159-2168-consistency-circles/README.md) · [Three-price embedding](../485-486-three-price-embedding/hardness.md)

## The parity test and its source

There are 14 left hubs and 14 right hubs. Each row of the edge list specifies a left hub, a right hub and one of the 15 nonzero vectors of $\mathbb F_2^4$, written as an integer. Each hub meets three distinct labels with XOR zero. A signed source word gives one bit per label. Mark the hubs meeting an odd number of selected edges as $T(w)$ and choose an independent subset $I(w)$ of these hubs. [Edge list](parity_edges.txt) · [Lean definitions and certificate](graph_certificate.lean)

The 16 simplex codewords evaluate a linear functional on all 15 vectors. Each codeword leaves every hub even, and a uniformly chosen codeword gives two independent uniform bits at every pair of distinct labels. Chan's reduction for this pairwise-independent subgroup gives a signed constraint system. In YES an assignment satisfies at least a $1-\epsilon$ fraction of blocks. In NO the signed 15-bit words of **each assignment** are within chosen total variation $\eta$ of uniform. The latter follows from the nontrivial character bounds in the proof of Theorem 1.1. At fixed accuracy Appendix D bounds the number of constraints per variable and the largest-to-smallest positive weight ratio. Replacing weight $w_i$ by $\lfloor K w_i/w_{\min}\rfloor$ copies, for a large fixed integer $K$, costs at most $1/K$ in total variation. Indeed, the discarded mass is at most $1/K$ of the original total and normalizing the retained mass realizes this bound by coupling. Choose the source errors and $K$ before fixing $\epsilon,\eta$ for the tour reduction. [Chan, proof of Theorem 1.1 and Appendix D](https://eccc.weizmann.ac.il/report/2012/110/download/) · [Source construction](../4699111-4718592-parity-graph/vector_label.md)

The 42 edge labels have unequal multiplicities. Make one signed block for each of the 16 offsets from the simplex code. Every used coordinate then takes each sign eight times. A coordinate used on several graph edges contributes that many separate contacts on **both** sign lists. Adding a codeword preserves the syndrome, membership in the code, and the uniform reference distribution. The degree bound grows by only a fixed factor. This justifies using a smaller graph without a regularity assumption on label counts.

On uniform words the two statistics are

| Statistic | Sum on all 32,768 words | Mean per block | Mean per contact |
| --- | ---: | ---: | ---: |
| Independent odd hubs $\lvert I(w)\rvert$ | 292,256 | $9133/1024$ | $9133/43008$ |
| All odd hubs $\lvert T(w)\rvert$ | 458,752 | $14$ | $1/3$ |

Lean constructs and validates an independent subset for every word by enumerating its left subsets. Python computes maximum matchings on the 2,048 distinct induced bipartite graphs and constructs equal-sized vertex covers. Both calculations give the displayed sum. A larger witness on some word would not invalidate a lower bound on the number of pins. [Independent Python calculation](verify_record.py)

## An arbitrary Hamiltonian tour

Fix a large girth $g$ and use an $h$-sheet cover of the base graph with girth at least $g$. One construction partitions the cubic bipartite edges into three perfect matchings by Hall's theorem. Lift each matching by one of three involutions acting freely along the corresponding edges of a finite cubic Cayley graph of the prescribed girth. A short cycle in the cover would give a short reduced identity word. A global assignment fixes the same bit on all sheets of each base edge. Each edge has one contact, and its two signal ports belong to opposite endpoint hubs. We put a positive triangle on the three signal ports of each hub. All devices are eight-city selectors. The remaining positive connections form the two signed consistency circles of each source variable. [Cover construction](../4699111-4718592-parity-graph/vector_lift.md) · [Physical edges and wiring](../4699111-4718592-parity-graph/vector_cycle.md#one-selector-per-input-occurrence)

The binary circle has $61/28$ checker devices per contact and cut expansion $\lambda=20001/20000$. The constructive certificate below proves existence for all sufficiently large contact counts divisible by 28. Uniformly repeating the block list makes all counts admissible and large enough. The finite list of required circle templates can be found by enumerating checker permutations and testing cuts. At each fixed accuracy and girth the source degrees are bounded, so this enumeration takes constant time relative to the input size. With $m$ repeated blocks, the number of cities is exactly $Hhm$, with $H=8\cdot42(1+61/28)=1068$. [Circle proof](circles.md) · [Exact expansion certificate](expansion_certificate.txt)

Take any single Hamiltonian tour of binary reward $Hhm-L$. Round each device to one of its two port profiles. If $U$ local hubs are odd and $J$ circle connections disagree, then $U+J\le 2L$. Each odd hub needs a distinct signal discrepancy because the tour uses each positive edge between its sockets at both ends. Each disagreeing circle edge needs a distinct rail discrepancy. Every device's total discrepancy is covered by its share of the missing degree in the tour. [Local selector inequality](../7163-7188-paired-contacts/transfer_rails.md)

Complement second-circle labels and take a majority among the contacts of each source variable. Let $c$ be the number of sites changed by that assignment. Expansion gives $\lambda c\le J$. Write $P$ and $O$ for the totals of the lifted $I(w)$ and $T(w)$ across the words of this **same** assignment. Each changed contact can affect at most one independent pin and at most two hubs. Hence $P\le U+c$ and $O\le U+2c$. Writing $\delta=1/20000$ gives

$$ (1-\delta)P+\delta O\le U+(1+\delta)c\le U+J\le2L. $$

Let $S=(1-\delta)9133/1024+14\delta$. The score in a base block is in $[0,28]$. NO soundness implies every tour earns at most $(H-S/2+14\eta)hm$. In YES use the ports corresponding to a witnessing assignment. The variable paths make one cycle per variable. In a satisfied block the idle edges form an even subgraph of the cubic cover, so its cycles require at most $42h/g$ breaks. In a failed block at most $42h$ idle paths need joining. Breaking each remaining cycle once and joining all paths into a tour costs at most $v+42hm/g+42h\epsilon m$ unit rewards, where $v$ counts variables. For any fixed $\xi>0$ choose the girth, source tolerance and uniform repetition so the YES tour earns at least $(H-\xi)hm$.

All rewards are nonnegative. A differential $\alpha$-algorithm in YES therefore earns at least $\alpha(H-\xi)hm$. For any fixed $\alpha>1-S/(2H)$ choose the errors with $\alpha\xi+14\eta<H[\alpha-(1-S/(2H))]$. Its output then strictly separates the two cases. Substituting the exact means yields the claimed fraction. [Moment bounds in Lean](moment_transfer.lean) · [Computed ceiling](binary_arithmetic.lean)

## Reproduction

From this directory, with Python 3.10+ and Lean 4.14.0 on the command path, run

~~~sh
python3 -B verify_record.py
~~~

The runner checks the edge list, both uniform moments, 517 rectangles in the expansion certificate, and the Lean graph, decoding and arithmetic modules. The largest certified endpoint exponent is at most $-1035746099/10^{15}$. The proof of existence from the transfer matrices, the high-girth assembly, and the PCP input are written arguments. The full complexity theorem has partial Lean coverage.

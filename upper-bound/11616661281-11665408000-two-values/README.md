# A binary ceiling of 11616661281/11665408000

If $P\ne NP$, no deterministic polynomial-time algorithm guarantees a fixed differential ratio strictly above **$11616661281/11665408000$ (99.58212590%)** on all symmetric Max-TSP instances with two weights. The previous binary ceiling was 99.58243449%. The same upper bound holds on the equally spaced metric palette $2,3,4$. [Embedding](../485-486-three-price-embedding/hardness.md)

## The 84-edge graph

Take two copies of the 42-edge cubic bipartite graph, adding 14 to both endpoint indices in the second. Relabel its nonzero vectors in $\mathbb F_2^4$ by the linear bijection sending $1,2,4,8$ to $15,5,13,6$. For each row, exchange the right endpoints of the two edges of the specified label incident to the two listed left vertices. All indices start at zero. These exchanges preserve every hub's three incident labels. [Original graph](../14520871599-14581760000-two-values/parity_edges.txt) · [Resulting graph](parity_edges.txt)

| Label | Left vertices |
| ---: | --- |
| 9 | 5, 19 |
| 11 | 13, 17 |
| 12 | 3, 27 |
| 13 | 13, 17 |
| 14 | 9, 23 |

A signed word assigns one bit to each label. A hub is odd when its three incident bits have odd sum. Write $I(w)$ for a stored independent subset of odd hubs and $T(w)$ for all odd hubs. Each satisfying simplex word evaluates one linear functional on all labels. It leaves every hub even because the labels at that hub sum to zero.

| Statistic | Sum over 32,768 words | Mean per block |
| --- | ---: | ---: |
| Independent odd hubs $\lvert I(w)\rvert$ | 584,944 | $36559/2048$ |
| All odd hubs $\lvert T(w)\rvert$ | 917,504 | $28$ |

The two copies before the exchanges give $2\cdot292256=584512$ independent pins. Rewiring gains 432 at the same contact count. A maximum matching on the odd-induced bipartite graph independently checks each witness size. [Witnesses](pin_witnesses.txt) · [Lean certificate](glued_graph.lean)

## Reduction for an arbitrary tour

Use Chan's pairwise-independent simplex subgroup on the same 15 coordinates. In YES a witnessing assignment makes all but an $\epsilon$ fraction of blocks honest. In NO every assignment's signed words are within total variation $\eta$ of uniform. Offset by all 16 simplex codewords, round weights to bounded multiplicities and repeat uniformly as in the preceding binary proof. Offsets preserve syndromes and balance signs for each used coordinate. The source has bounded occurrence at each fixed accuracy and the proof permits different label multiplicities. [Source and normalization](../14520871599-14581760000-two-values/README.md#the-parity-test-and-its-source)

Lift the graph to $h$ sheets with girth at least $g$. Use a triangle at each lifted hub and an eight-city selector at each lifted edge. Wire the consistency circles with $61/28$ checkers per contact and expansion $1+\delta$, where $\delta=1/20000$. There are $H=8\cdot84(1+61/28)=2136$ cities per block per sheet. The girth, tolerances and admissible circle template sizes are fixed before the input size varies. The template search has constant cost at that accuracy. [Construction](../14520871599-14581760000-two-values/README.md#an-arbitrary-hamiltonian-tour) · [Circle bound](../14520871599-14581760000-two-values/circles.md)

Fix any Hamiltonian tour of reward $W$ on $b$ blocks. Rounding its local edges gives $U$ odd hubs and $J$ disagreeing circle wires with $U+J\le2(Hhb-W)$. The majority assignment changes $c$ contacts, with $(1+\delta)c\le J$. Count its lifted independent pins $P$ and odd hubs $O$ for this same assignment. A change affects at most one independent pin and two hubs. Thus $P\le U+c$, $O\le U+2c$ and $(1-\delta)P+\delta O\le2(Hhb-W)$. The score per base word lies between 0 and 56. Setting $S=(1-\delta)36559/2048+28\delta$, the NO promise gives $W\le(H-S/2+28\eta)hb$ for every tour. [Selector rounding](../7163-7188-paired-contacts/transfer_rails.md) · [General moment inequality](../14520871599-14581760000-two-values/moment_transfer.lean)

In YES the honest variable paths give one cycle per variable. In each satisfied block the idle lifted edges form even-degree components and yield at most $84h/g$ cycles. Each failed block costs at most $84h$ in assembling the paths. With $v$ variables the total loss is at most $v+84hb/g+84h\epsilon b$. Choosing girth, tolerance and repetition gives a tour of reward at least $(H-\xi)hb$ for any fixed $\xi>0$. [Tour assembly](../4699111-4718592-parity-graph/vector_cycle.md)

Since all tour rewards are nonnegative, a differential $\alpha$-algorithm returns at least $\alpha(H-\xi)hb$ in YES. For fixed $\alpha>1-S/(2H)$ choose $\alpha\xi+28\eta<\alpha H-H+S/2$. The output strictly separates the two NP-hard promise cases in polynomial time. Substitution gives the stated ceiling. Equality at the endpoint remains open. [Exact fraction in Lean](glued_binary.lean)

From the repository root run the combined check in binary mode. It verifies the finite graph, circle bounds and transitive Lean axioms for that run. [Verifier](../362447675-364019712-three-values/verify_record.py)

~~~sh
python3 -B upper-bound/362447675-364019712-three-values/verify_record.py --binary-only
~~~

# A binary ceiling of 8494602451/8530329600

If $P\ne NP$, symmetric Max-TSP with two distinct rational weights admits no deterministic polynomial-time algorithm with a fixed differential guarantee strictly above **$8494602451/8530329600$ (99.58117505%)**. The preceding ceiling was 99.58119787%. The decrease is $649/2843443200$ in the ratio, or approximately 0.00002282 percentage points. The same ceiling transfers to the three equally spaced metric weights $2,3,4$. [Previous binary ceiling](../4247302199-4265164800-two-values/README.md) · [Metric transfer](../485-486-three-price-embedding/hardness.md)

## A 252-contact parity test

Take two copies of the earlier connected 126-edge bipartite graph in its stored order. In the second copy add 42 to the left and right vertex indices. Relabel the fifteen nonzero binary columns by the linear bijection mapping the four basis labels $(1,2,4,8)$ to $(8,12,13,6)$. Exchange the right endpoints of edge 58 of the first copy and edge 99 of the second, using zero-based indexing within each copy. The two labels agree. The resulting graph is connected and cubic, with 84 left and 84 right hubs. The three distinct labels at each hub still have XOR zero. All fifteen labels occur and translating a source block by the sixteen honest offsets balances the signs of every label. [Original graph](../130686684449-131235840000-two-values/parity_edges.txt) · [New graph](parity_edges.txt)

For a signed word, a hub is odd if its three incident bits have odd parity. Select a maximum independent set of odd hubs as pins. The 32,768 words yield 2,048 equally likely odd-hub masks. The two disjoint copies have 109,828 pins summed over one representative of each mask in the combined graph. The switch increases this total by six to **109,834**. Both copies have the same expected value because relabelling permutes the uniformly distributed words. The full-word pin count is 1,757,344 and the full-word odd-hub count is 2,752,512. Per contact their means are $p=54917/258048$ and $1/3$. The improvement in $p$ is $1/86016$. The independent witnessing set is given for every mask, and the runner independently recomputes optimal cardinalities using a bipartite matching and a dual vertex cover. [Witnesses](pin_witnesses.txt) · [Graph certificate](cross_graph.lean)

## From pin counts to a tour bound

Use the signed simplex source, high-girth covers and binary selectors of the earlier construction, with the preceding circle parameters $s=61/28$ checkers per contact and $\lambda=651/650$ terminal expansion. The honest reward per block per sheet is $H=8\cdot252(1+s)=6408$. For a tour of reward $W$ on $b$ blocks and $h$ sheets, the decoded local modes have $U$ odd hubs and $J$ rail disagreements, with $U+J\le2(Hhb-W)$. Rounding a variable to its majority changes a total of $c$ contact bits with $\lambda c\le J$. An independent set of base pins lifts to an independent set, so $hP\le U+c$ and $hO\le U+2c$ for the pin and odd counts after rounding. Weighting these inequalities by $649/650$ and $1/650$ bounds the weighted sum by $2(Hhb-W)$. [Binary construction](../3915717511-3932160000-two-values/README.md) · [Expansion certificate](../4247302199-4265164800-two-values/README.md)

The source NO promise puts the signed-word distribution within total variation distance $\eta$ of uniform for every assignment. Thus the weighted mean per contact in NO approaches $S=(649p+1/3)/650$ from below as $\eta\to0$. In YES the tour assembly attains a reward per contact arbitrarily close to $8(1+s)$. All rewards are nonnegative. A differential algorithm with any fixed guarantee strictly above the limiting NO/YES quotient distinguishes the promises when the source and assembly errors are sufficiently small. The quotient is

$$1-\frac{(649/650)(54917/258048)+(1/650)(1/3)}{16(1+61/28)}
=\frac{8494602451}{8530329600}.$$

## Reproduction and proof scope

From the repository root run the following with Python 3.10+ and Lean 4.14.0. The environment variable `LEAN` can select the compiler executable.

```sh
python3 -B upper-bound/8494602451-8530329600-two-values/verify_binary.py
```

The runner verifies the coordinate permutation, exact switch, connectedness, witness table, circle certificate and ceiling. The Lean kernel computes the pin and odd totals in base $2^{23}$ and checks that no word contains more than 84 selected hubs. The semantic proofs unpack the 32,768 words and prove that each selected set consists of odd, pairwise nonadjacent hubs. The arithmetic theorem derives the NO bound from physical, source, expansion and pin-damage inequalities. The signed-source hardness theorem, existence of suitable consistency graphs, gluing and YES tour assembly use written proofs. [Packed kernel certificate](cross_kernel.lean) · [Word-level statement](CrossWordWitness.lean) · [Conditional NO theorem](cross_binary.lean) · [Verification runner](verify_binary.py)

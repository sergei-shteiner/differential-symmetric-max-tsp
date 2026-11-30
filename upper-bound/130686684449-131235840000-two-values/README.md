# A binary ceiling of 130686684449/131235840000

If $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with two rational edge prices guarantees a fixed differential ratio strictly greater than **$130686684449/131235840000$ (99.58155063%)**. The preceding ceiling was 99.58165730%. The decrease is approximately 0.00010667 percentage points. The binary reduction also transfers to the exactly three, evenly spaced metric prices $2,3,4$. [Previous binary ceiling](../21781137407-21872640000-two-values/README.md) · [Metric transfer](../485-486-three-price-embedding/hardness.md)

## The graph and the gain

Start with two copies of the previous 63-edge component in its stored edge order. Add 21 to both endpoint indices in the second copy and reverse the four binary digits of each coordinate label in it. This linear permutation of $\mathbb F_2^4$ preserves all honest simplex words as a set. Exchange the right endpoint of edge 44 in the first copy with that of edge 42 in the second copy, indexing each copy from zero. The two edges have the same label. The resulting graph is connected, with 42 vertices on each side and 126 edges. Every vertex still sees three distinct labels with XOR zero. All 15 labels occur and the 16 honest offsets balance the two signs of each label. [126-edge graph](parity_edges.txt)

Given a 15-bit signed word, mark the hubs with odd incident parity. A pin set is an independent subset of the marked hubs. The two disjoint copies give 54,900 pins summed over 2,048 equally likely syndromes. The switch increases the sum to **54,914**. Each syndrome occurs for sixteen of the 32,768 words. The full pin sum is therefore 878,624 and the marked hub sum is 1,376,256. The mean number of pins per contact increases by $1/18432$ to $27457/129024$. A maximum bipartite matching on the subgraph induced by the marked hubs verifies each witness size. [Independent pin witnesses](pin_witnesses.txt) · [Finite graph certificate](merged_graph.lean)

## Transfer to binary tours

Use the signed simplex source, high-girth covers, eight-city selectors and binary consistency circles of the preceding construction. With checker density $61/28$ the honest budget per block per sheet is $H=8\cdot126(1+61/28)=3204$. For any tour of reward $W$ across $b$ blocks and $h$ sheets, let $U$ count odd hubs before majority rounding and $J$ count disagreeing rails. The local selectors give $U+J\le2(Hhb-W)$. The circle expansion gives $(1+\delta)c\le J$ for the number $c$ of contacts changed, where $\delta=1/20000$. If $P$ and $O$ count pinned and odd base hubs after rounding, each lifted pin set is independent. A changed contact can affect at most one pin and at most two odd hubs. Thus $hP\le U+c$ and $hO\le U+2c$. Combining these inequalities gives $h((1-\delta)P+\delta O)\le2(Hhb-W)$. [Physical reduction and source](../3915717511-3932160000-two-values/README.md)

Under a uniform signed word, the weighted mean per block is $S=(1-\delta)(27457/1024)+42\delta$. In NO every assignment's empirical word distribution has total variation distance at most $\eta$ from uniform. The weighted statistic is in $[0,84]$, so every tour earns at most $(H-S/2+42\eta)hb$. In YES, for any fixed $\xi>0$, the template and source parameters can be chosen so that some tour earns at least $(H-\xi)hb$. The rewards are nonnegative. A differential $\alpha$-algorithm on a YES instance therefore earns at least $\alpha(H-\xi)hb$. For each fixed $\alpha>1-S/(2H)$, choose $\xi,\eta$ small enough to separate this value from the NO bound. The limiting endpoint is

$$1-\frac{(19999/20000)(27457/1024)+42/20000}{2\cdot3204}
=\frac{130686684449}{131235840000}.$$

The endpoint is strictly smaller than its predecessor by $139993/131235840000$. [Finite-error transfer and arithmetic](merged_binary.lean)

## Reproduction and scope

From the repository root, run the following with Python 3.10+ and Lean 4.14.0. The `LEAN` environment variable may point to the compiler.

```sh
python3 -B upper-bound/130686684449-131235840000-two-values/verify_binary.py
```

The runner reconstructs the two copies and their switch, checks connectivity, verifies every witness by bipartite matching and a dual vertex cover, checks the circle certificate and compiles the Lean files. The finite certificate packs 32,768 input words into one integer per hub, with one digit per word in base $2^{22}$. [Packed certificate](merged_kernel.lean) · [Verification runner](verify_binary.py)

Lean proves the finite statement in the original graph definitions. For every one of the 32,768 words the decoded mask satisfies `validPins`: all selected hubs are odd, adjacent hubs cannot both be selected, and the mask contains at most 42 hubs. Summing ordinary mask cardinalities gives exactly 878,624 pins. Summing the original `oddCount` gives exactly 1,376,256 odd hubs. The proof identifies the bit for each input coordinate and converts the packed integer sums into sums over words. The existential statement uses the decoded masks directly. The older enumeration through the hash table serves as an independent check. [Word-by-word witness theorem](WordWitness.lean) · [Coordinate bits and parity](WordStripes.lean) · [Cardinalities and the per-word cap](WordMass.lean)

The verifier checks the transitive axiom dependencies of the witness theorem, the numerical ceiling and the conditional NO bound. In the complete binary build, 16 of 104 named public theorems depend on native evaluation. None uses `sorryAx`. Instantiating the signed-source hardness theorem, constructing the covers and consistency circles, and assembling the YES Hamiltonian tour use written proofs.

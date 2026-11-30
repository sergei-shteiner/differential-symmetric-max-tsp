# A binary ceiling of 52274218043/52494336000

A deterministic polynomial-time differential approximation for symmetric Max-TSP with two edge weights and any fixed ratio strictly greater than **52274218043/52494336000 (99.58068246258%)** would imply $P=NP$. The decrease from the previous binary ceiling is 0.00005507832 percentage points. The same bound transfers to the equally spaced metric palette $2,3,4$. [Previous binary ceiling](../13068561739-13123584000-two-values/README.md) · [Metric embedding](../485-486-three-price-embedding/hardness.md)

## What changes in the reduction

Each edge of a labelled bipartite graph represents one contact and each vertex a parity check. For a signed 15-bit word, a check is odd when an odd number of its incident labels carry a one. If a set of odd checks is independent, a change to one contact can affect at most one member of the set. We seek a graph with a large expected number of these independently chargeable checks per contact.

Take two copies of the previous 504-contact graph. In the second copy, relabel the binary basis $1,2,4,8$ by $5,10,1,2$ and extend by XOR. Exchange the right endpoints of edge 494 in the first copy and edge 456 in the second, counting from zero. The resulting connected graph increases the sum of maximum independent odd sets from 439,432 to 439,441 over 2,048 syndromes. Fourteen further exchanges between equally labelled edges increase the sum to **439,490**. Every vertex retains three distinct labels with XOR zero, so every honest simplex word satisfies every check. The seven record-breaking initial splices and the fourteen subsequent steps have independently reproducible pin totals and exact hardness ratios. [Chronological table](HISTORY.md) · [Edge list](parity_edges.txt) · [Witnesses by syndrome](pin_witnesses.txt)

The graph has 336 vertices per part and 1,008 edges. Write $P$ for the number of selected independent odd checks and $O$ for the total number of odd checks. Each syndrome has sixteen preimages among the 32,768 words. Summation over all words gives 7,031,840 for $P$ and 11,010,048 for $O$. Their means per contact are $p=219745/1032192$ and $1/3$, respectively.

## From any tour to the binary ceiling

The checker network has density $61/28$ and terminal expansion at least $1003/1000$. On $h$ sheets, let $U$ be the number of local odd checks before majority rounding, $J$ the number of rail disagreements and $c$ the number of changed contacts. Counting over the rounded source blocks gives $hP\le U+c$ and $hO\le U+2c$. Expansion supplies $1003c\le1000J$. Summing the two damage bounds with coefficients 997 and 3 gives $h(997P+3O)\le1000(U+J)$. For every tour, the local device inequalities charge $U+J$ to at most twice its loss from the honest reference. The reference per contact is $8(1+61/28)$. [Physical reduction](../3915717511-3932160000-two-values/README.md) · [Expansion](../13068573703-13123584000-two-values/README.md)

A NO source has the two uniform means above up to its signed-word error. A nearly satisfying YES assignment constructs a tour approaching the honest reference. For every fixed ratio strictly above the following quotient, choose the source and assembly parameters at sufficiently small fixed error. A differential algorithm then distinguishes the two sources because the minimum tour reward is nonnegative. [Signed source and error bounds](../1048942039-1053609984-three-values/README.md)

$$1-\frac{(997/1000)(219745/1032192)+(3/1000)(1/3)}{16(1+61/28)}
=\frac{52274218043}{52494336000}.$$

## Verification

Run `python3 -B verify_record.py` with Lean 4.14.0 on `PATH`, or select it with `LEAN`. The `--graph-only` option rebuilds the 21 record graphs, checks connectivity and labels, reconfirms the maximum matching and equal-size vertex cover on each syndrome, and checks the final witnesses. The full command also replays the binary expansion certificate and builds the Lean modules. [Runner](verify_record.py) · [Intermediate graph reconstruction](history.py)

The Lean kernel constructs actual parity columns for the final graph, verifies all selected checks are odd and independent for each word, and checks their cardinalities, both total moments, and the final finite-error arithmetic. The packed proof uses 25 bits per word so the maximal column total $672\cdot32768$ fits below $2^{25}-1$. The source hardness, existence of consistency templates, decoding of physical tours and YES assembly also rely on the written construction. [Kernel certificate](cross_kernel.lean) · [Wordwise theorem](CrossWordWitness.lean) · [Binary specialization](switched_binary.lean)

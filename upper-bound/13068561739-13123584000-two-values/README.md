# A binary ceiling of 13068561739/13123584000

If $P≠NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with two edge weights can guarantee any fixed differential ratio strictly above **13068561739/13123584000 (99.58073754090%)**. The previous binary ceiling was 99.58078692147%. The decrease is 12961/26247168000 in ratio, or 0.00004938057 percentage points. The existing embedding transfers this bound to the three equally spaced metric weights $2,3,4$. [Previous binary result](../2904126271-2916352000-two-values/README.md) · [Metric embedding](../485-486-three-price-embedding/hardness.md)

## A connected block with 504 contacts

Start with two copies of the [previous 252-contact graph](../2904126271-2916352000-two-values/parity_edges.txt). The second copy relabels the four binary basis coordinates 1, 2, 4 and 8 to 10, 15, 12 and 4, respectively, and extends the map by XOR. Shift both its vertex indices by 84. Swap the right ends of edge 11 of the first copy and edge 199 of the second, counting both from zero. These edges have the same transformed label. In the concatenation of the two edge lists, then switch the right endpoints of these equally labelled pairs, in order: $(392,166)$, $(372,115)$, $(358,83)$, $(248,38)$, $(252,209)$, $(382,157)$, $(420,175)$, $(455,199)$, $(502,45)$. The resulting graph is bipartite, simple, cubic and connected with 168 hubs per part. Each hub has three distinct labels with XOR zero. Each edge represents one physical contact. [Edge list](parity_edges.txt)

For a 15-bit signed word, let $O$ count its odd hubs and $P$ count the largest independent set of those hubs. The 32,768 words induce 2,048 syndromes with multiplicity sixteen each. The two disjoint copies before the splice have pin sum $2·109845=219690$ when each syndrome is counted once. The graph in this record has sum **219716**. Its uniform word totals are 3,515,456 pins and 5,505,024 odd hubs. Thus the mean per contact is $p=7847/36864$ for pins and $1/3$ for odd hubs. The verifier derives the graph, enumerates all words, checks the displayed pin set for each syndrome, and independently certifies optimal cardinality via a matching and vertex cover of equal size in the induced bipartite graph. [Witnesses](pin_witnesses.txt) · [Verifier](verify_record.py)

## Every-tour reduction

Use the prior binary circles with checker density $61/28$ and terminal expansion $1003/1000$. Across blocks, let $U$ count odd hubs in the physical instance before rounding, $J$ count disagreeing rails, $c$ count changed contacts, and $h$ denote the number of sheets. A changed contact can damage at most one independent pin or two odd hubs, giving $hP≤U+c$ and $hO≤U+2c$ for the rounded assignments. Since $1003c≤1000J$, it follows that $h(997P+3O)≤1000(U+J)$. The physical budget bounds $U+J$ by twice the loss from the honest-tour baseline. The signed NO assignment has the uniform means up to the source error. The honest YES reward per contact approaches $8(1+61/28)$. [Binary physical construction](../3915717511-3932160000-two-values/README.md) · [Circle expansion](../13068573703-13123584000-two-values/README.md) · [Signed-source reduction](../1048942039-1053609984-three-values/README.md)

The limiting NO/YES quotient is
$$
1-\frac{(997/1000)(7847/36864)+(3/1000)(1/3)}{16(1+61/28)}=13068561739/13123584000.
$$
Every fixed larger ratio leaves room for both asymptotic errors. All tour rewards are nonnegative, so a differential guarantee also bounds the output below by the same fraction of the YES maximum. [Finite-error specialization](switched_binary.lean)

## Reproduction and proof scope

Run `python3 -B verify_record.py` from this directory using Python 3.10+ and Lean 4.14.0 on PATH or in the `LEAN` environment variable. The `--graph-only` switch checks the graph, individual witnesses and matching optima. The full command also replays the period-61 circle certificate, builds the graph and every-word results, checks the conditional NO inequality, and audits their axioms. The packed proof uses 24-bit lanes, one lane per word. Even the upper bound of $336·32768$ on an unrestricted sum of column bits fits below $2^{24}-1$. The ninth-bit check starts each word with 343 and verifies its pin total is at most 168. Lean proves every selected hub is odd, no selected pair is adjacent, and the declared per-word cardinalities sum to the two stated moments. The extraction of the source gap and the YES tour construction use the linked mathematical proofs. [Packed moments](cross_kernel.lean) · [Wordwise semantics](CrossWordWitness.lean)

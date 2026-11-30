# From synchronized input sockets to a min-cost circulation

One input occurrence of the eight-city selector can supply **two matching terminals**. A stronger finite inequality makes it possible to use the actual degree at each terminal. This permits arbitrary edges between the signal sockets in a block, beyond the odd-vertex checks on disconnected triangles.

## A loss bound for every tour

Let $d_i\in\{0,1,2\}$ count all exterior positive incidences of a selector at port $i$, and let $z$ be its deficit, the sum over its eight cities of two minus their used positive degree. For the two profiles $p=(1,1,0,0),(0,0,1,1)$,

$$\min_p \sum_{i=0}^3 |d_i-p_i|\le z.$$

The [Lean proof](paired_flow.lean) enumerates all 512 internal edge subsets and 81 exterior vectors, discarding incompatibilities and internal cycles. A global Hamiltonian tour on more than eight cities cannot contain a cycle wholly inside one selector. [Independent Python check](paired_flow.py)

Each block on $k$ Boolean inputs has ports $A_i,B_i$ for each coordinate. The signal pair is predicted present when the contact is idle. Put an edge between $A_i$ and $B_j$ for each arc $ij$ of a fixed directed graph $D$. Loops here mean edges between distinct ports. The remaining two ports belong to the [unit consistency circles](short_circle.md). Round every selector to its nearer profile. Rail inconsistencies use distinct port discrepancies. For a rounded signal prediction at the block, let $r_v$ be its desired port multiplicity, zero or one. From the actual selected signal edges remove any edge at a vertex with degree greater than $r_v$. Each removal reduces the absolute error at that vertex by one and increases it at the other by at most one. The remaining edges form a matching supported entirely on the predicted ports. The sum of original absolute errors thus pays for every predicted terminal missed by this matching.

For an unlifted block with rounded active set $S_b$, this cost is at least $2(|S_b|-\nu_D(S_b))$, where $\nu_D(S)$ is the largest matching from $\{A_i:i\in S\}$ to $\{B_i:i\in S\}$. After variable-majority decoding the circle inconsistencies pay one unit for every occurrence disagreeing with its global value. Consequently the robust loss at a global block word $a$ is

$$G_D(a)=\min_{b\in\{0,1\}^k}\big[d_H(a,b)+2(|S_b|-\nu_D(S_b))\big].$$

## Exact optimization and preservation by arbitrary covers

Make an input arc $i_{\rm in}\to i_{\rm out}$ of capacity one with cost $1-2a_i$, an arc $i_{\rm out}\to j_{\rm in}$ of cost zero for every $ij$ of $D$, and a common root $o$. Give $o\to i_{\rm in}$ and $i_{\rm out}\to o$ cost one. All capacities can be one. Then $G_D(a)$ equals $|S_a|$ plus the minimum circulation cost. In an integral circulation the used input arcs are precisely the chosen $b$. Its zero-cost arcs are a matching on the active ports. Each unmatched end uses a root arc. Conversely every such $b$ and matching give a circulation of exactly that cost. The fractional and integral optima agree: the node–arc incidence matrix is totally unimodular, and supplies and capacity bounds are integers.

Replace each input by $h$ copies and each directed arc by a perfect matching of its two sets of copies. Each pair of ports on a single physical contact still represents one input copy. For *every* input word $a$, constant on the copies of each index, the lifted robust loss is **exactly $hG_D(a)$**. Repeating an optimal base circulation gives the upper bound. Conversely aggregate any lifted circulation and divide every flow by $h$. This is a feasible fractional base circulation of the appropriate scaled cost; cost integrality of the optimum gives the lower bound (in fact integrality of an optimal solution is what is used). In particular a tour may round to different bits in different sheets.

Completeness has a simple cyclic lift. For every base arc $ij$, draw the arc from $(i,s)$ to $(j,s+1\bmod h)$. For any honest accepted word, lift a perfect matching of its active base indices. Together with the active contact paths this forms cycles. Tracing a cycle consistently from an out-port to an in-port increases the sheet by one at each test edge. Thus every component contains at least $h$ active contacts and at most $k$ components occur per block, independently of $h$. In a failed block leave at most $hk$ idle contact paths unjoined. The variable circles can be opened and all paths joined as in the [existing reduction](vector_cycle.md). This proves the completeness and soundness estimates at growing sheet count without any expansion assumption on $D$.

If a balanced pairwise independent linear code $C$ consists of accepted words, use the [signed hard source of Chan](https://eccc.weizmann.ac.il/report/2012/110/download/) and sign-balance by its codewords. The translated copies remain accepted in YES; in NO each translated word distribution stays within the original total-variation error of uniform. At $128/5$ cities per occurrence the resulting differential hardness ceiling is

$$1-\frac{\mathbb E_{a\ {
m uniform}}G_D(a)}{(256/5)k}.$$

For example, take three indices with both arcs on every pair of different indices. This is a six-cycle on its six terminal vertices. Every even word is accepted. A singleton misses both terminals, and changing one bit repairs it at cost one. All other words already support a cycle cover of their active indices. The eight robust losses have sum three, yielding the explicit ceiling $2043/2048$. Counting only oddness of the **whole** six-cycle gives zero on every input since active terminals always arrive in pairs. The example verifies a distinction between the two decoders. The [shorter-circle labelled result](short_circle.md) has a stronger numerical ceiling.

Run `python3 -B upper-bound/4699111-4718592-parity-graph/paired_flow.py` to compare the circulation calculation with independent matching and word enumeration on every directed graph with three named indices, including loops. The script checks 4,096 graph/word pairs and tests the scaling identity on six finite covers. The proof above establishes the identity for any sheet count.

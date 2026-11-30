# A binary ceiling of 21781137407/21872640000 from one connected component

Assuming $P\ne NP$, symmetric Max-TSP with two rational edge prices has no deterministic polynomial-time algorithm with a fixed differential guarantee strictly above **21781137407/21872640000 (99.58165730%)**. The previous ceiling was 99.58180302%. The improvement comes from using the best connected component of the earlier parity test on its own. [Previous 336-edge construction](../696997416973-699924480000-two-values/README.md)

## The component and its two statistics

Take the component containing left vertex 56 of the 336-edge graph, with the original zero-based indexing. Number its left and right vertices separately in increasing order of their original labels. It has 21 vertices on each side and 63 contacts. Every vertex has three distinct incident labels whose XOR is zero. All 15 simplex coordinates occur, with multiplicities 4,4,4,4,2,4,7,4,7,2,4,4,4,7,2. For each label the 16 honest simplex offsets take each sign eight times, so the balanced signs required by the physical construction survive extraction. The graph is connected. [Edge list](parity_edges.txt)

For each 15-bit input word, mark the vertices whose three incident bits sum to one modulo two. A pin is a marked vertex chosen in an independent set of marked vertices. Both the maximum number of pins and the total marked count add across the connected components, while the physical budget scales with the edge count. The 168-, 105- and 63-edge components of the preceding test have respective expected pin counts **per edge** of 12197/57344, 2177/10240 and **1525/7168**. The last value exceeds the old whole-graph value by 17/229376. The verifier recomputes the components of the six archived parity edge lists and checks the three earlier explicit tests: the complete bipartite test on six vertices, the ten-vertex cycle-space test, and the first 45-edge simplex test stored in code. The 168-edge ancestor already contains a 63-edge component with the same density.

All 32,768 signed words give 2,048 distinct marked-vertex masks, each occurring 16 times. Their sum of optimum pin counts is 439,200, and their sum of marked counts is 688,128. The corresponding means per word are $p=13725/1024$ and $o=21$. For every mask a supplied witness gives an independent subset of that size. Bipartite maximum matching verifies optimality independently of the stored witnesses. [Pin witnesses](pin_witnesses.txt) · [Graph and full-word enumeration](component_graph.lean)

## From the two moments to a hardness ceiling

Use the existing signed Chan simplex source, high-girth covering construction and binary consistency circles with checker density $61/28$ and expansion $1+\delta$, where $\delta=1/20000$. Their per-sheet, per-block honest reward is $H=8\cdot63(1+61/28)=1602$. The numbers of actual contacts and checker positions are integral after the usual source repetitions. A selected independent set of marked base vertices lifts to an independent set in every cover. [Source and binary tour reduction](../3915717511-3932160000-two-values/README.md)

For any tour of reward $W$ on $b$ blocks and $h$ sheets, let $U$ be the number of odd signal hubs before rounding, $J$ the number of rail disagreements and $c$ the number of contact bits changed in majority rounding. The existing estimates give $U+J\le2(Hhb-W)$ and $(1+\delta)c\le J$. If the rounded assignment has $P$ pins and $O$ odd vertices across the base blocks, then $hP\le U+c$ and $hO\le U+2c$. Consequently $h((1-\delta)P+\delta O)\le2(Hhb-W)$.

In the NO case the signed words of every assignment are within total variation $\eta$ of uniform. Their weighted mean is therefore at least $S-42\eta$, for $S=(1-\delta)p+\delta o$. Every NO tour earns at most $(H-S/2+21\eta)hb$. In YES the inherited construction with a coherent assignment earns at least $(H-\xi)hb$ for any prescribed fixed $\xi>0$ after choosing the source accuracy, number of repetitions and lifting girth. For any fixed $\alpha>1-S/(2H)$, choose $\xi,\eta$ sufficiently small to separate these thresholds. The minimum tour reward is nonnegative, so an algorithm meeting the differential guarantee $\alpha$ earns at least $\alpha$ times the YES maximum. Substitution gives

$$1-\frac{(19999/20000)(13725/1024)+21/20000}{2\cdot1602}
=\frac{21781137407}{21872640000}.$$

The assertion concerns strict improvements over the stated endpoint. [Finite-error arithmetic](component_binary.lean)

## Verification

Run from the repository root with Python 3.10+ and Lean 4.14.0. Set the environment variable `LEAN` to select an executable.

```sh
python3 -B upper-bound/21781137407-21872640000-two-values/verify_binary.py
```

The runner extracts the graph, compares archived components, checks the witnesses over all words by matching, verifies the expansion arithmetic and builds the Lean files. The full-word Lean enumeration retains the earlier native decision procedure. A separate kernel computation checks the 2,048 representative witnesses, both counts and the column identities for the remaining four coordinate directions. For each fixed choice of those four bits, their columns translate the eleven free bits bijectively, so all sixteen choices have the same count sums. The bridge from the source promise and the assembly of physical tours remain written proofs. [Representative certificate](component_kernel.lean) · [Verification runner](verify_binary.py)

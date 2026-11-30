# A three-price ceiling of 362447675/364019712

Assuming $P\ne NP$, no deterministic polynomial-time algorithm guarantees a differential ratio strictly above **$362447675/364019712$ (99.56814509%)** on all exactly three-weight instances of symmetric Max-TSP. The construction uses $0,80,129$ and also bounds the unrestricted class. Adding 129 to each edge gives the metric palette $129,209,258$ with the same differential ratios. The previous three-price ceiling was 99.56846403%. The status of 99% remains open. [Previous record](../90612209-91004928-three-values/README.md)

## The gap for arbitrary tours

Use the 84-edge cubic bipartite graph with Chan's 15-bit signed source. All 16 satisfying simplex words leave every hub even. The uniform mean of the certified independent odd hubs is $p=36559/2048$ per word, with at most 28 on any word. Use the signed-source balancing, high-girth lift and deterministic choice of templates described in the binary construction. [Graph, source and witnesses](../11616661281-11665408000-two-values/README.md)

Use period-seven circles with expansion $129/80$ and $7/2$ checker devices per contact. In normalized units the positive rewards are $2r$ and $2$, with $r=80/129$. Multiplying by $129/2$ gives the integer palette. Each honest contact earns $12+4r$ and each checker earns $16r$. The per-block per-sheet budget is $H=84(12+60r)=177744/43$. [Circle expansion](../90612209-91004928-three-values/README.md) · [Selector weights](../1621736621-1628741632-three-values/README.md#paying-for-consistency-with-the-middle-price)

Consider any Hamiltonian tour of reward $W$ on $b$ blocks and $h$ sheets. Rounding its actual edges inside each selector gives $U$ odd hubs and $J$ disagreeing circle wires with $Hhb-W\ge U+rJ$. Rounding to a single majority assignment changes $c\le rJ$ contacts. Its number $P$ of lifted independent pins satisfies $P\le U+c$, since a changed edge touches at most one independent pin. The NO promise applies to this assignment. Total variation error $\eta$ gives $P\ge(p-28\eta)hb$. Consequently every NO tour satisfies

$$W\le (H-p+28\eta)hb.$$

In YES the witnessing assignment specifies the local paths. Break one edge per variable cycle and per cycle of idle contacts in a satisfied block. Each satisfied block gives at most $84h/g$ such cycles at girth $g$. Each failed block has at most $84h$ idle contacts. Connecting the resulting paths costs at most $2v+168hb/g+168h\epsilon b$ overall, with $v$ variables and at most $\epsilon b$ failed blocks. For any fixed $\xi>0$ suitable girth, source accuracy and repetition give a tour of weight at least $(H-\xi)hb$. All three edge prices occur. [Completeness and all-tour rounding](../1621736621-1628741632-three-values/README.md#paying-for-consistency-with-the-middle-price)

For fixed $\alpha>1-p/H$ choose $\xi,\eta>0$ such that $\alpha\xi+28\eta < \alpha H-H+p$. The minimum tour reward is nonnegative, so a differential $\alpha$-algorithm in YES returns strictly more than the NO bound. The resulting polynomial-time distinction contradicts $P\ne NP$. The threshold is

$$1-\frac{36559/2048}{177744/43}=\frac{362447675}{364019712}.$$

This lowers the ceiling by about 0.00031894 percentage points. The same two-circle cost and independent-pin proof have a methodological limit of $119/120$ even across other cubic bipartite parity graphs, so crossing 99% requires a stronger argument. [Limit of this method](../90612209-91004928-three-values/README.md#why-changing-these-circles-alone-cannot-reach-99) · [Lean arithmetic](glued_ternary.lean)

## Reproduction and proof scope

From the repository root, use Python 3.10+ and Lean 4.14.0. The runner takes the Lean executable from the `LEAN` environment variable or looks up `lean` on the command path.

~~~sh
python3 -B upper-bound/362447675-364019712-three-values/verify_record.py
~~~

The verifier checks all 32,768 signed words, 2,048 independent-set witnesses, both threshold fractions and 5,412 circle-certificate endpoints. It compiles the Lean modules in a temporary directory and checks the transitive axioms of every explicitly declared public theorem in those modules. Lean's kernel checks the graph structure and simplex words. Finite pin and selector computations use native evaluation. The Lean theorem `no_case` derives the finite NO inequality from explicit source, rounding, expansion and physical loss hypotheses. The source hardness, probabilistic circle existence, tour assembly and final complexity implication have written proofs. [Combined verifier](verify_record.py) · [Graph certificate](../11616661281-11665408000-two-values/glued_graph.lean) · [Conditional NO inequality](glued_ternary.lean)

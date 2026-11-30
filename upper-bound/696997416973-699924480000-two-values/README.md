# A binary ceiling of 696997416973/699924480000

Assuming $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with two weights guarantees a fixed differential ratio strictly above **$696997416973/699924480000$ (99.58180302%)**. The previous ceiling was $3915717511/3932160000$ (99.58184588%). The decrease is exactly $19999/46661632000$ in the ratio, about $0.00004286$ percentage points. Equality at the new endpoint remains open.

## Constructing the 336-edge parity graph

Take two copies of the [168-edge graph](../3915717511-3932160000-two-values/README.md) in its stored edge order. In the second copy add 56 to all left and right vertex indices and relabel by the linear map of $\mathbb F_2^4$ with basis images $(6,13,10,5)$ in integer bit notation. Concatenate the lists. In this order, exchange the right endpoints at zero-based edge indices $(83,210)$, $(217,14)$ and $(295,47)$. Both edges in every exchange have the same label. Consequently the 112 hubs on either side retain three distinct incident labels with zero XOR. All 16 honest simplex words have no odd hubs. [Edge list](parity_edges.txt) · [Verification of the construction](verify_binary.py)

For a signed word, a hub is odd if the sum of the bits on its three incident edges is odd. A pin set is an independent subset of the odd hubs. The sum of the largest pin set sizes over all 32,768 words increases from $2\cdot1170672=2341344$ for the disjoint copies to **2,341,584** after the exchanges. The per-word means are therefore $p=146349/2048$ independent odd hubs and $o=112$ odd hubs in total. The graph supplies **$6969/32768$ pins per contact** on average. Each of the 2,048 distinct odd-hub masks has multiplicity 16. The certificate gives an independent set for each mask. Maximum matching in the induced bipartite graph verifies the optimum size independently. [Pin witnesses](pin_witnesses.txt) · [Lean graph and moment certificate](doubled_graph.lean)

## From the moments to the hardness gap

Use the [binary circle and source reduction](../3915717511-3932160000-two-values/README.md#cost-of-an-arbitrary-tour) with checker density $61/28$, expansion $1+\delta$ for $\delta=1/20000$, and the new graph. The honest reward per block and sheet is $H=8\cdot336(1+61/28)=8544$. On $b$ blocks and $h$ sheets, let $U$ count odd signal hubs before majority rounding, $J$ count rail disagreements, and $c$ count changed contacts. Every tour of reward $W$ satisfies $U+J\le2(Hhb-W)$ and $(1+\delta)c\le J$. If the rounded source assignment has $P$ independent odd hubs and $O$ odd hubs over the $b$ blocks, then $hP\le U+c$ and $hO\le U+2c$. Multiplying these last bounds by $1-\delta$ and $\delta$ gives

$$h((1-\delta)P+\delta O)\le2(Hhb-W).$$

In the NO case the signed-word distribution is within total variation $\eta$ of uniform. The per-word statistic is bounded by 224, so $W\le(H-S/2+112\eta)hb$ for $S=(1-\delta)p+\delta o$. In YES the honest construction loses at most $v+336hb/g+336h\epsilon b$ for $v$ source variables, lift girth $g$ and failed-block fraction $\epsilon$. The source tolerance, repetitions and girth can be fixed to make this loss at most $\xi hb$ for any fixed $\xi>0$. For each fixed $\alpha>1-S/(2H)$, choose $\eta,\xi$ small enough that $\alpha(H-\xi)>H-S/2+112\eta$. Nonnegative rewards then make the tour returned by a differential $\alpha$-algorithm distinguish the NP-hard promise. Substituting the two exact means gives

$$1-\frac{(19999/20000)(146349/2048)+112/20000}{2\cdot8544}
   =\frac{696997416973}{699924480000}.$$

## Reproduction and proof scope

Run from the repository root using Python 3.10+ and Lean 4.14.0. The environment variable `LEAN` can specify the executable.

~~~sh
python3 -B upper-bound/696997416973-699924480000-two-values/verify_binary.py
~~~

The verifier rebuilds the graph from its predecessor, checks every pin witness independently, verifies the existing binary circle certificate and compiles the Lean modules. The Lean graph-structure proof uses kernel reduction. The finite witness and moment calculations use native evaluation; the runner audits their transitive axiom dependencies. The source hardness, existence and selection of the circle templates, high-girth YES assembly and concluding complexity implication retain their written proofs. [Conditional NO inequality and exact threshold](doubled_binary.lean)

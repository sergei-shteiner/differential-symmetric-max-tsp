# A 63-contact parity test for the three-price ceiling

If $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP on the fixed prices $0,101,163$ has a differential guarantee strictly greater than **$11175373/11225088$ (99.55710815%)**. This improves the previous ceiling by $2771/1796014080$ in the ratio, or approximately 0.00015429 percentage points. Adding 163 to every price gives the metric palette $163,264,326$ and preserves the guarantee on every tour. The general question at 99% remains open.

## The change in the reduction

Use a single connected component of the earlier parity graph. It has 63 contacts (edges), 21 hubs on each side, and all 15 signed coordinate labels. Each hub has three distinct labels with XOR zero. Every honest simplex word therefore activates an even number of its edges at each hub. A pin is an odd hub in an independent set of odd hubs. Over the 32,768 equally likely words the sum of the certified pin counts is 439,200. The mean per contact increases from $6969/32768$ to

$$p=\frac{439200}{32768\cdot63}=\frac{1525}{7168}.$$

Each lifted copy of an independent pin set is still independent. A flipped contact can affect at most one of its pins. The graph is small enough to check the pin witnesses directly for every word. [Component, word statistics and binary reduction](../21781137407-21872640000-two-values/README.md) · [Previous mixed-contact construction](../85145831-85524480-mixed-ports-three-values/README.md)

## Soundness for every Hamiltonian tour

Use the signed simplex constraint source. For a fixed source accuracy, the NO promise holds simultaneously for every assignment: the empirical signed words are within the chosen total-variation error of uniform. Taking all 16 simplex offsets balances the signs of each coordinate and preserves every hub parity. Repeated occurrences of the same coordinate become separate contact devices. The source and its deterministic weight conversion are detailed in the [signed-source reduction](../14520871599-14581760000-two-values/README.md).

Measure rewards in doubled integer units. Let $b$ count signed blocks including offsets, and let $h$ count sheets including the orientation double cover. There are $M=63hb$ contacts and $7M/2$ checkers. The normalized budget is

$$H=63\big(9\cdot163+63\cdot101\big)hb=493290hb.$$

For an arbitrary tour of reward $W$, round each device using its used exterior incidences. Let $U$ be the number of odd signal hubs in these rounded modes, and $J$ the number of rails whose endpoints disagree. The mixed-contact and all-rail local inequalities, summed over the devices, give $163U+101J\le H-W$. This step allows every internal linear forest and both possible used incidences at a signal port. [Summed physical inequality](../85145831-85524480-mixed-ports-three-values/wiring_budget.lean)

Round each variable to its majority contact mode. If $C$ contacts change, the two-circle expansion gives $163C\le101J$. Let $P$ be the total number of certified pins for the resulting assignment across the $b$ base blocks. Each of the $hP$ lifted pins was already odd or touches a changed contact. Independence gives $hP\le U+C$. Consequently $163hP\le H-W$. In NO the uniform-word bound gives $32768P\ge439200b-e$, where $e/b$ can be made arbitrarily small at a fixed source accuracy because the pin statistic is bounded by 42. Hence

$$32768W\le16092537120hb+163he.$$

## Completeness and separation

The odd number of edges in the selected component requires care in the orientation step. Take two sheets, crossing exactly one non-tree edge between them. The lift is connected, has 126 edges, and admits an orientation with even indegree everywhere. Invert one signal end per contact at the head. Alternately invert rail edges on each circle, whose length is a multiple of eight. These operations preserve hub parity and equality along a rail. Independent pin sets in the base lift with their multiplicities. [Orientation and gluing proof](../85145831-85524480-mixed-ports-three-values/README.md#changing-the-port-interpretation)

In YES a coherent assignment leaves at most $42h\epsilon b$ odd signal hubs if at most an $\epsilon$ fraction of the blocks fail. In normalized units with signal half-price one, an unpaired signal costs one and opening a cycle costs at most two. For girth parameter $g$ and allowable fraction $\delta$ of checkers on short checker-only cycles, the inherited construction bounds the number of opened cycles by $\delta Q+(Q+M)/g$, where $Q=7M/2$. The fixed-size templates and deterministic gluing work for this graph because it is cubic and the 16 offsets balance every sign class. After fixing sufficiently large $g$ and sufficiently small $\delta,\epsilon$, the YES loss is smaller than any prescribed fixed fraction of $hb$. [Completeness and deterministic template selection](../85145831-85524480-mixed-ports-three-values/README.md#completeness-and-the-ceiling)

All prices are nonnegative, so in YES a differential $\alpha$-algorithm earns at least $\alpha$ times the optimum. The limiting NO threshold divided by the limiting YES reward is

$$1-\frac{1525/7168}{9+63(101/163)}
=\frac{11175373}{11225088}.$$

For any fixed $\alpha$ strictly above this value, choose the source and assembly errors below the resulting separation, before receiving the input. Comparing the returned tour's actual reward with the known NO threshold would then decide the NP-hard promise problem in deterministic polynomial time. Dividing doubled edge rewards by two yields the asserted palette. All three prices occur.

## Reproduction and proof scope

Run `python3 -B verify_record.py` with Lean 4.14.0 on the command path or pointed to by `LEAN`. The verifier checks all 32,768 words by matching and circle expansion at 21,616 rational endpoints. It enumerates all 5,303 feasible mixed-contact states and verifies both the parity and absolute-degree inequalities. On a 72,576-city instance with both sheets and all 16 sign offsets it scores four coherent assignments and decodes 21 edited or arbitrary tours. [Runner](verify_record.py) · [Mixed-contact inequalities](../85145831-85524480-mixed-ports-three-values/contact_core.lean)

Lean proves the numerical ceiling and the NO inequality from the physical device and incidence lists, the source pin count inequality, the pin damage inequality, and expansion. The full-word moment theorem uses `Lean.ofReduceBool`. A separate kernel proof checks the 2,048 representative witnesses, their moment sums, and the four column identities. The argument that the sixteen translations cover all words is in the binary record. Identifying the required data in every physical tour, applying the signed-source theorem, constructing the templates, and assembling the YES tour use written proofs. [Conditional NO theorem](component_mixed.lean) · [Representative certificate](../21781137407-21872640000-two-values/component_kernel.lean) · [Translation argument](../21781137407-21872640000-two-values/README.md#verification)

With Lean 4.14.0, `#print axioms` reports 94 public theorems in this runner. Of these, 28 depend on `Lean.ofReduceBool` and none on `sorryAx`. The stronger local lemma `MixedContact.absolute_degree_account` charges the absolute difference between actual and predicted exterior degrees for every feasible state and every pair of integer half-prices $0\le R\le D$. Its only axiom dependencies are `propext` and `Quot.sound`. The ceiling above uses the parity version of the local lemma. [Local proofs](../85145831-85524480-mixed-ports-three-values/contact_core.lean) · [Axiom checks](../362447675-364019712-three-values/verify_record.py)

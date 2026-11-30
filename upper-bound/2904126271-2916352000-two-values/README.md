# A binary ceiling of 2904126271/2916352000

If $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with two edge weights can guarantee a fixed differential ratio strictly above **$2904126271/2916352000$ (99.58078692147%)**. The previous binary ceiling was 99.58082870502%. The improvement is $10967/26247168000$ in ratio, about 0.00004178 percentage points. The existing embedding transfers the ceiling to the three equally spaced metric weights $2,3,4$. [Previous binary ceiling](../13068573703-13123584000-two-values/README.md) · [Metric embedding](../485-486-three-price-embedding/hardness.md)

## Three switches at the same contact count

Start from the connected 252-edge bipartite graph with 84 hubs on each side. In order, exchange the right endpoints of pairs of edges $(229,61)$, $(193,5)$ and $(246,37)$, counting lines of the old edge list from zero. The two edges in each pair carry the same coordinate, so every hub retains its three labels and every signed word induces its former set of odd hubs. The new adjacencies change which odd hubs can be selected simultaneously. Direct checks verify simplicity, cubic degrees, connectivity and all fifteen coordinate labels. [Original graph](../8494602451-8530329600-two-values/parity_edges.txt) · [Switched graph](parity_edges.txt)

For each signed word let $O$ count its odd hubs and $P$ be the maximum size of an independent set of odd hubs. In this bipartite graph, a maximum matching and an equal-size vertex cover of the odd-induced graph certify $P=O-|M|$. The 32,768 words induce 2,048 syndromes, each occurring sixteen times. Summed once per syndrome, $P$ increases from 109,834 to **109,845**. Over all words the pin total is **1,757,520** and the odd-hub total is 2,752,512. The mean per contact is therefore $p=12205/57344$ for the pins and $1/3$ for the odd hubs. The witness table gives an independent odd set for every syndrome. The runner computes the optimum again from the edges and verifies the table against the result. [Independent-set witnesses](pin_witnesses.txt) · [Verification code](verify_record.py)

## Tour inequality

Use the binary consistency circles with checker density $61/28$ per contact and terminal expansion $1003/1000$. For any tour let $U$ denote odd hubs before majority rounding, $J$ disagreeing rails, and $c$ the number of changed contacts. In a block with $h$ sheets, the sheet copies of the selected base pins form an independent set. A changed contact can damage at most one pin and at most two odd hubs, giving $hP\le U+c$ and $hO\le U+2c$, summed over the blocks. The circle certificate gives $1003c\le1000J$. Multiplying the damage inequalities by 997 and 3 gives the total bound $h(997P+3O)\le1000(U+J)$. The physical charge is $U+J\le2(\text{honest budget}-\text{tour reward})$. [Circle certificate](../13068573703-13123584000-two-values/README.md) · [Physical construction and soundness](../3915717511-3932160000-two-values/README.md)

The mean pin count bounds the rounded NO assignment up to the signed source's total-variation error. The honest YES reward per contact approaches $8(1+61/28)$. These inequalities give the limiting NO/YES quotient

$$
1-\frac{(997/1000)(12205/57344)+(3/1000)(1/3)}{16(1+61/28)}
=\frac{2904126271}{2916352000}.
$$

Every fixed ratio strictly above this value leaves a positive margin for the source and YES assembly errors. [Signed reduction](../1048942039-1053609984-three-values/README.md) · [Finite-error binary inequality](switched_binary.lean)

## Reproduction and proof scope

Run `python3 -B verify_record.py` from this directory, with Lean 4.14.0 on the path or its executable in `LEAN`. Use `--graph-only` for the graph, witnesses, and exact matching checks. The full runner replays the period-61 certificate and compiles the word-level pin semantics and the conditional tour bound in a fresh build directory. The kernel checks the pin and odd totals, individual validity, per-word cap, strict comparison and finite-error NO inequality. The transfer from the original hard language, asymptotic existence of the consistency templates, and YES tour assembly use the written proofs. [Kernel certificate](cross_kernel.lean) · [Word-wise pin theorem](CrossWordWitness.lean)

# A three-price hardness ceiling of 424919617/426811392

A deterministic polynomial-time differential approximation for symmetric Max-TSP with fixed prices $0,96,155$ and a guarantee strictly greater than **$424919617/426811392$ (99.55676557949%)** would imply $P=NP$. The same ceiling applies to all rational weights. Adding 155 to every edge gives metric prices $155,251,310$ with the same differential scores. The previous ceiling was $1912139129/1920651264$; the exact decrease is $1705/3841302528$. [Previous three-price record](../1912139129-1920651264-three-values/README.md)

## The change in the reduction

The new labelled bipartite graph still has 84 hubs on each side and 252 contacts. Three switches exchange the right endpoints of pairs of edges carrying the same label. The independent odd sets now contain 109,845 pins in total over 2,048 syndromes, 11 more than previously. Each syndrome appears on 16 of the 32,768 words, giving total pin mass 1,757,520. The mean per contact is $12205/57344$. The graph, individual word witnesses and their Lean proofs are shared with the binary record. [Graph and witnesses](../2904126271-2916352000-two-values/README.md)

Use the existing period-seven circle construction with terminal expansion $155/96$, signal half-price $D=155$ and rail half-price $R=96$ in the doubled accounting convention. Each contact costs $9D+7R$ in the honest solutions and each checker costs $16R$. There are 252 contacts and 882 checkers per block per sheet, for a budget $H=252(9D+63R)=1,875,636$. The checker count, budget, sheet construction and expansion certificate apply unchanged to the switched graph. [Expansion and finite certificate](../1912139129-1920651264-three-values/README.md) · [Local selector and wiring estimates](../85145831-85524480-mixed-ports-three-values/README.md)

For each tour with $U$ odd local predictions and $J$ rail disagreements, the physical loss is at least $155U+96J$. Majority rounding changes $c$ contacts with $155c\le96J$. Each change affects at most one independent odd pin of the rounded word. The signed NO promise transfers the mean pin count to all rounded assignments up to its source error. On YES inputs the canonical assignment gives tours approaching the full budget. On NO inputs the limiting fraction of the full budget is at most

$$1-\frac{155\cdot1757520}{32768\cdot1875636}=\frac{424919617}{426811392}.$$

Every fixed guarantee strictly above this value gives a positive separating margin. The source and assembly errors can be fixed small enough before the reduction runs. The sparse positive-edge graph also allows a zero-price tour on large instances. [Deterministic reduction and error handling](../1048942039-1053609984-three-values/README.md)

## Verification

Run `python3 -B verify_record.py` in this directory with Lean 4.14.0 on `PATH` or its executable in `LEAN`. The runner checks the archived $155/96$ certificate at its original path, the new graph and pin totals, the local selector observations, and physical tours built from the new graph at these actual prices. It rebuilds the graph and semantic word certificates together with the parametric tour theorem and its new specialization in a fresh Lean environment. Use `--circles-only` to run just the shared circle checks. [Runner](verify_record.py) · [Lean every-tour threshold and strict improvement](switched_ternary.lean)

The combinatorial source-hardness theorem, template existence, physical YES assembly and polynomial-time implication use their written proofs. The Lean every-tour bound takes the finite source, majority-damage and expansion inequalities as hypotheses.

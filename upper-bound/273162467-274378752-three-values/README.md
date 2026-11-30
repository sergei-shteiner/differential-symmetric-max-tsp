# A three-price hardness ceiling of 273162467/274378752

For symmetric Max-TSP with edge prices $0,96,155$, a deterministic polynomial-time differential approximation guarantee strictly greater than **$273162467/274378752$ (99.55671312333%)** would imply $P=NP$. This lowers the previous ceiling $424919617/426811392$ by $2015/3841302528$. The hardness extends to unrestricted rational weights. Adding 155 to each edge gives metric prices $155,251,310$ and preserves every differential score. [Previous ceiling](../424919617-426811392-three-values/README.md)

## Graph and prices

This block has 168 hubs on each side and 504 labelled contacts. The graph is obtained from two copies of the previous 252-contact graph by relabelling one copy, joining the copies by an exchange and applying further label-preserving exchanges. Over the 2,048 syndromes the certified independent sets contain 219,716 odd pins in total. Two copies of the old certificate would have 219,690. Every syndrome has sixteen preimages among the 32,768 words, so the new total pin mass is 3,515,456 and the mean per contact is $7847/36864$. The binary record includes the full graph, the per-syndrome witnesses, deterministic reconstruction of the switches, and the Lean proof about the selected sets on every word. [Graph and witnesses](../13068561739-13123584000-two-values/README.md)

With signal half-price $D=155$ and rail half-price $R=96$ in the doubled accounting convention, one contact contributes $9D+7R$ to the honest tour budget and one checker contributes $16R$. Each sheet has 504 contacts and 1,764 checkers per block. The budget of one block in one sheet is

$$H=504(9D+63R)=3,751,272.$$

The period-seven wiring has terminal expansion at least $155/96$. Consequently the majority correction changes a number $c$ of contacts satisfying $155c\le96J$ when $J$ rail disagreements were observed. A change can affect at most one independent odd pin of the rounded word. The physical charging inequality gives a loss of at least $155U+96J$ for $U$ odd local predictions. On NO instances the source averaging bound charges the pin mass of rounded words, with the signed source error; on YES instances the coherent construction approaches the full budget. Together these give the limiting ceiling

$$1-\frac{155\cdot3,515,456}{32,768\cdot3,751,272}
 = \frac{273162467}{274378752}.$$

For any fixed ratio strictly above this value the numerical separation is positive. One can choose the source and assembly errors sufficiently small before running the reduction. On sufficiently large instances the sparse positive graph admits a zero-price tour. [Period-seven expansion certificate](../1912139129-1920651264-three-values/README.md) · [Physical charging argument](../85145831-85524480-mixed-ports-three-values/README.md) · [Deterministic source and error bounds](../1048942039-1053609984-three-values/README.md)

## Verification

Run `python3 -B verify_record.py` with Lean 4.14.0 on `PATH` or set `LEAN` to its executable. The runner rechecks the period-seven certificate, the actual 504-edge list and pin totals, local selector states, and 25 physical tours on 290,304 cities at the three stated prices. It builds the graph and semantic pin certificates, the 504-contact inventory and every-tour inequality, and the specialized fraction in a fresh Lean environment. Use `--circles-only` for the shared expansion certificate alone. [Runner](verify_record.py) · [504-contact inventory and every-tour inequality](paired_mixed_504.lean) · [Specialized threshold](lifted_ternary.lean)

The Lean every-tour statement assumes the signed source, inventory, majority-damage and expansion inequalities about its observation. Source hardness, existence of the expansion templates, physical extraction of observations, YES tour assembly and the polynomial-time implication use the written proofs.

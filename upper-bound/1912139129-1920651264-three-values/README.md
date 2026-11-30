# A three-price hardness ceiling of 1912139129/1920651264

If $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with fixed edge weights $0,96,155$ can guarantee a differential ratio strictly above **$1912139129/1920651264$ (99.55680996548%)**. It follows that the same ceiling holds for the whole three-weight class and for unrestricted symmetric rational weights. Adding 155 to every edge gives metric prices $155,251,310$. The decrease from the previous record $5761273697/5786919936$ is $384419/2734733021184$ in differential ratio. [Previous record](../5761273697-5786919936-three-values/README.md)

## A stronger expansion at period seven

The zero-checker matching has success probabilities that decrease as its pool of partners shrinks. The [exact three-prefix bound](../5761273697-5786919936-three-values/prefix.md) expresses these probabilities using rational factors and certified natural logarithms. For terminal expansion $155/96$ the base cover requires finer subdivision. The compact certificate makes 13,560 midpoint splits on the 18,547 starting boxes and supplies 23 partitions of the marked crossing fraction. It uses 21 different seven-entry transfer parameter vectors at 5,557 addresses. Each price vector must meet the transfer inequalities on the entire box where it is used. The checker verifies every address and both endpoints of each relevant interval. [Splits and marked-crossing partitions](marker_155_96.txt) · [Parameter dictionary](prices_155_96.txt)

The 32,107 final boxes give 128,428 endpoint pairs. On 26,092 boxes the checker evaluates the extra prefix correction. The largest certified upper bound on the exponent is $-488065/10^{15}$. The separate counting estimate covers all smaller cuts below $10^{-7}$. Strict negativity of the large-cut exponent and the small-cut estimate prove terminal expansion $155/96$ for sufficiently large admissible circles. These templates can be found by finite search for any fixed approximation margin. [Exact prefix calculations](../5761273697-5786919936-three-values/exposure.py) · [Box verification](../135731273-136335360-three-values/verify_marked.py)

## Why the ceiling applies to every tour

With signal half-price $D=155$ and rail half-price $R=96$, the honest budget per block per sheet is $H=252(9D+63R)=1875636$. Decode any Hamiltonian tour into its local modes. If it has $U$ odd signal predictions and $J$ rail disagreements, the physical selector inequalities charge at least $155U+96J$ against its honest budget. Majority rounding changes $c$ contacts with $155c\le96J$ by the new expansion. Each changed contact can damage at most one independent odd hub of the rounded word. The 252-contact graph certifies independent odd sets of total size 1,757,344 on 32,768 words. The signed NO promise transfers this mean to every global rounded assignment up to the prescribed source error. This gives the limiting ratio

$$1-\frac{155\cdot1757344}{32768\cdot1875636}=\frac{1912139129}{1920651264}.$$

Every fixed guarantee strictly above this ratio has a positive separating margin. The source and YES assembly errors fit inside it by choosing fixed parameters before constructing the instance. [Physical incidence accounting](../85145831-85524480-mixed-ports-three-values/README.md) · [Deterministic reduction](../1048942039-1053609984-three-values/README.md) · [Per-word pin witnesses](../8494602451-8530329600-two-values/CrossWordWitness.lean)

## Reproduction

Run `python3 -B verify_record.py` with Lean 4.14.0 on the path or with its executable named by `LEAN`. Use `--circles-only` for the finite-population tests and the complete circle certificate. The full runner checks the signed words, all 5,303 mixed-contact observations, and 25 physical tours on 145,152 cities. Lean verifies the finite pin mass, word-wise witnesses, conditional NO inequality, price specialization and strict comparison. The source hardness, existence of templates, physical YES assembly and final complexity implication use the written proofs. [Runner](verify_record.py) · [Lean specialization](marked_bound.lean)

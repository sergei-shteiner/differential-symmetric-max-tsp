# A three-price hardness ceiling of 357782255/359374848

If $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP on the fixed prices $0,485,783$ can guarantee a differential ratio strictly above **$357782255/359374848$ (99.55684349952%)**. This implies the same ceiling for exactly three or unrestricted rational weights. Adding 783 to all edges gives the metric palette $783,1268,1566$. Compared with $3047400877/3060965376$, the decrease in the ratio is exactly $54917/456739762176$, or approximately **0.00001202370 percentage points**. [Previous record](../3047400877-3060965376-three-values/README.md)

## Refining the crossing-count estimate

The construction uses the same 252-contact parity graph. The quantitative change is in the two consistency circles. Previously their certified terminal expansion was $247/153$. The new certificate gives $783/485$. To verify the stronger expansion, take the base cover of 18,547 boxes and make 268 additional midpoint splits. On each final box where the ordinary crossing estimate does not suffice, use one of the following two partitions of the fraction $|C|/N$ of zero checkers with two raw crossings, exactly one ordinary. Each entry gives the upper endpoint of a successive bin and its extraction tilt. [Proof for bin weights and sampling without replacement](../135731273-136335360-three-values/marked-zeros.md)

| Partition | Bin 1 | Bin 2 | Bin 3 | Bin 4 | Bin 5 |
| --- | --- | --- | --- | --- | --- |
| Default | $(87/100000,11/20)$ | $(23/20000,3/4)$ | $(33/25000,17/20)$ | $(3/2000,19/20)$ | $(1,1)$ |
| Second | $(87/100000,13/20)$ | $(1/1000,13/20)$ | $(23/20000,3/4)$ | $(33/25000,19/20)$ | $(1,1)$ |

Both partitions use the finite-population tilts $1/250$ and $4/25$. The 24 listed boxes use the second partition. Every box admits a strictly negative exponent. Over all 18,815 certified boxes the largest outward-rounded bound is $-9861822/10^{15}$. The checker also verifies the small-cut interval below $10^{-7}$. These bounds give the stated expansion for sufficiently large admissible circle sizes by the preceding counting argument. [Complete split and partition certificate](marker_783_485.txt) · [Transfer verifier](../135731273-136335360-three-values/verify_marked.py)

## Bound on every tour

With signal half-price $D=783$ and rail half-price $R=485$, the honest budget per block per sheet is $H=252(9D+63R)=9475704$. For each physical tour, the local selector inequalities charge $DU+RJ$ against this budget, where $U$ is the number of odd predicted hubs and $J$ the number of rail disagreements. Majority rounding changes $c$ contacts with $Dc\le RJ$ by expansion. Each changed contact can damage at most one independent odd hub of the rounded assignment. For a uniform signed word, the certified independent sets sum to 1,757,344 hubs over 32,768 words. The signed NO promise transfers this mean to any rounded assignment up to the prescribed source error. These facts give the limiting NO-to-YES ratio

$$1-\frac{783\cdot1757344}{32768\cdot9475704}=\frac{357782255}{359374848}.$$

For each strictly larger proposed guarantee, the source error and YES cycle-opening loss can be chosen inside the strict separating margin. At fixed accuracy the templates are found by finite enumeration, so the resulting reduction is deterministic polynomial time. [Physical construction and YES assembly](../85145831-85524480-mixed-ports-three-values/README.md) · [Per-word witnesses](../8494602451-8530329600-two-values/CrossWordWitness.lean)

## Reproduction

Run `python3 -B verify_record.py` with Lean 4.14.0 on the path or with the `LEAN` environment variable set. `--circles-only` checks the marking identities, the finite matching counts and the expansion cover. The complete run also independently checks all 32,768 words, all 5,303 mixed contact observations and 25 physical tours on 145,152 cities. The universal tour claim uses the incidence inequalities and the reduction above. Lean checks the finite pin mass and witnesses, the price specialization, the conditional NO inequality and the strict comparison. The source theorem, template existence and Hamiltonian assembly use written proofs. [Runner](verify_record.py) · [Lean specialization](marked_bound.lean)

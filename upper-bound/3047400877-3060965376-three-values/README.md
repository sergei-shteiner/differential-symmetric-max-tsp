# A three-price hardness ceiling of 3047400877/3060965376

Under $P\ne NP$, symmetric Max-TSP on the fixed edge weights $0,153,247$ admits no deterministic polynomial-time differential guarantee strictly above **$3047400877/3060965376$ (99.55685552322%)**. This ceiling applies to all algorithms covering the three-weight class and to those covering arbitrary symmetric rational weights. A uniform shift by 247 gives metric weights $247,400,494$. The preceding ceiling was $1394220875/1400426496$. The decrease is $54917/263680303104$ in the ratio, about 0.0000208271 percentage points. [Previous ceiling](../1394220875-1400426496-three-values/README.md)

## Five ranges in the zero-checker bijection

In the first consistency circle let $C$ be the set of zero checkers with two raw crossings, exactly one ordinary. Let $N$ count all its zero checkers. Their matching partners on the second circle face three nested restrictions according to whether they see a raw double, an ordinary single or a marked single. In a range $\alpha\le |C|/N\le\beta$, an ordinary single must avoid an additional fraction at least $\alpha$ of the first-circle zeros. Weighting each occurrence of $C$ in the first transfer matrix by $\psi\le1$ bounds its restricted count after multiplication by $\psi^{-\beta N}$.

| Lower endpoint $\alpha$ | Upper endpoint $\beta$ | Tilt $\psi$ |
| ---: | ---: | ---: |
| 0 | $87/100000$ | $13/20$ |
| $87/100000$ | $1/1000$ | $3/4$ |
| $1/1000$ | $23/20000$ | $17/20$ |
| $23/20000$ | $33/25000$ | $19/20$ |
| $33/25000$ | 1 | 1 |

Every bin also uses finite-population tilts $t_D=1/250$ and $t_A=4/25$. After each successful draw the remaining population decreases while the next forbidden set stays untouched. Summing the resulting bounds on the log success probabilities gives the quadratic depletion estimate. The two tilts bound its two squares by affine functions of the observed counts. The verifier combines this estimate with both bin endpoints in the same transfer. [Nested-set and depletion proofs](../135731273-136335360-three-values/marked-zeros.md) · [Five-bin rule and all seven extra splits](marker_247_153.txt)

The original 18,547 boxes receive seven midpoint bisections below leaves 3302 and 3312. Both children of each split inherit their parent's numerical parameters. The exact calculation covers all 18,554 resulting boxes and all five bins on the 13,269 boxes where it evaluates the additional rule. The other boxes already pass the ordinary cut bound. Across the 74,216 distinct endpoint pairs the exponent is at most $-1956072/10^{15}$. For smaller positive cuts $x<10^{-7}$, the verifier checks the original small-cut inequality separately with slope $494/601$. The strict bounds give terminal expansion $247/153$ at sufficiently large admissible circle sizes. [Base certificate](../283815437-285078528-three-values/circle_witnesses.txt) · [Exact marked transfer](../135731273-136335360-three-values/verify_marked.py)

## Every-tour reduction

At half-prices $D=247,R=153$ the honest block budget is $H=252(9D+63R)=2989224$ in doubled-reward units. Majority rounding changes $c$ contacts and the expansion pays $Dc\le RJ$ from the rail disagreements $J$. Every tour with odd signal count $U$ already pays $DU+RJ$ against its honest budget. A changed contact can damage at most one independent odd pin of the rounded source assignment. The signed-word average supplies 1,757,344 pins over 32,768 words per block. The resulting ceiling is

$$1-\frac{247\cdot1757344}{32768H}=\frac{3047400877}{3060965376}.$$

The source error and YES tour assembly loss can be made arbitrarily small for each proposed fixed ratio above this value. The deterministic reduction uses finite consistency templates at each fixed tolerance. [Physical wiring, YES and NO](../1048942039-1053609984-three-values/README.md) · [Lean specialization and local crossing implications](marked_bound.lean)

## Reproduction

Run `python3 -B verify_record.py` with Python 3.10+ and Lean 4.14.0, or add `--circles-only` for the circle bounds. Set `LEAN` to select the compiler. The runner independently enumerates the 128 seven-bit words for 12 transfer traces and all zero-checker bijections in 4,877 type-count cases of size at most five. It also checks the circle cover, graph, all signed words, physical wiring at the stated prices, the Lean specialization and transitive axiom dependencies. The source hardness, template existence, Hamiltonian assembly, and complexity implication use the written proofs. [Runner](verify_record.py)

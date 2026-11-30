# A three-price hardness ceiling of 135731273/136335360

If $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with edge prices $0,184,297$ guarantees a fixed differential ratio strictly above **$135731273/136335360$ (99.55691098772908%)**. The implication extends to the three-weight and unrestricted rational-weight classes. Adding 297 to every edge gives metric prices $297,481,594$ and preserves the differential ratio. Relative to the preceding ceiling of $24408386541127/24517013520384$, the decrease is $1180550749/5551352347115520$, about 0.0000212660 percentage points. [Previous ceiling](../24408386541127-24517013520384-three-values/README.md)

## Counting zeros with a marked crossing

On the first period-seven checker circle, count the zeros incident to two colour changes with exactly one change across an unmarked gap. A zero of the second circle with exactly one incident colour change, occurring across an unmarked gap, must avoid these first-circle zeros under the checker bijection. Split by whether their fraction among all zeros is at most $1/2000$ or at least $1/2000$. In the first range their count is extracted using tilt $3/10$. In the second range their known density gives a stronger bound on the probability of avoiding them. [Proof for both ranges](marked-zeros.md) · [Rational rule](marker_297_184.txt)

The verifier reuses every split and numerical vector of the $92/57$ certificate at the new terminal expansion $297/184$. It evaluates the additional rule in 10,497 of the 18,547 final boxes. On all 74,188 distinct endpoint pairs the exponent is at most $-1214259/10^{15}$. For $x<10^{-7}$ the separate small-cut bound holds, with log upper bound below $-0.77230$. Together the bounds give terminal expansion $297/184$ for sufficiently large admissible circles. [Inherited table](../283815437-285078528-three-values/circle_witnesses.txt) · [Exact verifier](verify_marked.py)

## Tour bound and verification

With signal and rail half-prices $D=297$, $R=184$, the honest budget for the 252-contact block is $H=252(9D+63R)=3594780$. The signed-source pin moment and the every-tour accounting give

$$1-\frac{297\cdot1757344}{32768H}
=\frac{117271819872}{117793751040}
=\frac{135731273}{136335360}.$$

The generic reduction permits arbitrarily small source and YES assembly errors for each fixed ratio strictly above this value. The Lean specialization proves the finite NO inequality and the improvement over the previous ratio. The circle existence, source reduction and YES assembly use written proofs. [Generic reduction](../1048942039-1053609984-three-values/README.md) · [Lean specialization](marked_bound.lean)

## Reproduction

Run `python3 -B verify_record.py` with Python 3.10+ and Lean 4.14.0. The runner checks the circle cover, all 32,768 signed words, physical wiring at prices $0,184,297$ on 145,152 cities and the Lean dependencies in a fresh directory. Set `LEAN` to choose a compiler or use `--circles-only` for the circle verification. [Runner](verify_record.py)

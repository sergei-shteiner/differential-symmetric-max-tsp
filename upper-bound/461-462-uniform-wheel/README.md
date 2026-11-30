# How far can the upper bound for three-price differential Max-TSP move?

The [next improvement](../7163-7188-paired-contacts/README.md) uses separate devices for contacts and consistency checks.

The present reduction excludes any fixed deterministic polynomial-time differential guarantee strictly above **461/462 ≈ 99.78355%**, assuming P≠NP. The [previous project ceiling](../485-486-three-price-embedding/wheel19.md) was 485/486 ≈ 99.79424%. The statement includes symmetric metric instances with prices 1, 2, 3. The three-price transfer allows each price to occur on a positive fraction of the edges. [Proof of 461/462](direct_wheel6.md) · [Three-price reduction](../485-486-three-price-embedding/hardness.md)

The differential guarantee measures the fraction of the interval from the shortest tour to the longest that an algorithm attains. The question here concerns an upper bound on the guarantee achievable on all inputs. These results supply no new algorithm attaining either ceiling.

## Where 50 comes from

For E source XOR equations the YES and NO scores differ by approximately E/2, in units of one missed rewarded edge. Each tour uses N edges. On this particular binary construction the shortest tour earns O(1), and a YES tour earns N−o(E) as the source error tends to zero. To make a loss of E/2 exceed one percent of the range, the limiting city count per equation must drop below 50. The leading count per equation was 243 for the earlier wheel, then 234 for the 73/12 wheel, and is now 231 for the uniform wheel. The unit counts an average over the whole graph.

An original XOR check already takes 27 cities. Even a fictitious consistency circle with no checker vertices would add three equality tests per original equation, at eight cities per test. That gives 51 before any robust consistency checking. A spanning-tree cut argument raises the asymptotic minimum to 123 for every network of unit equality tests with the same degree limits and consistency requirement. Even if each four-port gadget could be reduced to four cities at the same unit penalty, the corresponding floor in the wheel construction would be 63. [Counting argument and assumptions](frame.md) · [Lean wheel cut bound](Frame.lean) · [Lean block-discrepancy estimate](SparseConsistency.lean)

Six cities can in fact perform one local task previously done by eight. That compression retains an internal reward of seven, so the gap as a fraction of the attainable score range gains nothing. An exact finite calculation gives a lower bound of seven for the entire specified class of local replacements. [Gadget and proof](gadget_budget.md)

The more general target is **reward gap / score range > 1/100**. The conjunctive pair of two XOR tests has a source gap tending to 3/4. It would permit a budget strictly below 75 per pair if a single tour gadget and decoder realized a unit penalty per failed pair at that budget. Charging the six occurrences for the old consistency tests alone costs at least 192 cities per pair in the asymptotic calculation. Constructing a suitably cheaper encoding remains open here. [Paired source predicates](pair_predicate.md) · [Lean product count and budget calculation](GapBudget.lean)

## Verification

* For the [uniform wheel of density six](direct_wheel6.md), the [exact rational checker](direct_wheel6.py) verifies 231 transfer bounds and 462 entropy endpoint signs. The largest certified upper bound rounds upwards to −0.000014. The proof requires choosing a canonical violating cut and restricting the internal checker matching.
* The [73/12 wheel proof](wheel73.md) derives the admissible cuts and the matching probabilities. The [rational checker](wheel73.py) verifies 159 transfer bounds, 318 entropy endpoint bounds and coverage for every case. Its largest upper bound, rounded upwards to six decimals, is −0.000014.
* For the intermediate 31/5 wheel, [Lean](Wheel31.lean) checks its matrix and entropy certificate. Extending its matching restriction to every checker transition yields a six-contact period of density 37/6. The earlier transfer proof applies with period length 31, 6 contacts, and crossing penalty γ=1−p(1−p)/(R(1−R)) on both ordinary and marked crossing steps. Here p is the lower endpoint for b/m and R is the upper endpoint for s/m≤1/2. This gives [473/474 by exact rational checks](all_boundaries.py). [Matching endpoint proof](wheel73.md#the-canonical-cut-and-forbidden-matching-endpoints)
* [Lean](direct_endpoints.lean) proves the flip and endpoint lemmas directly on subdivided cycles and checker matchings. [GapBudget.lean](GapBudget.lean) checks the final strict margins and the finite YES/NO comparison. The uniform-wheel probability estimate and the composition with the external complexity reductions have a written proof. There is no end-to-end Lean theorem of NP-hardness here.

From the repository root, run the following with Lean 4.14.0 and a built Mathlib 4.14.0 checkout. The wheel checks use Python's standard library.

```sh
python3 -B upper-bound/461-462-uniform-wheel/direct_wheel6.py
python3 -B upper-bound/461-462-uniform-wheel/wheel73.py
python3 -B upper-bound/461-462-uniform-wheel/wheel73_local.py
python3 -B upper-bound/461-462-uniform-wheel/all_boundaries.py
python3 -B upper-bound/461-462-uniform-wheel/wheel31.py
python3 -B upper-bound/485-486-three-price-embedding/check.py /path/to/mathlib --result-dir upper-bound/461-462-uniform-wheel
```

The external hardness and tour conversion are stated in [Liu, Spalding-Jamieson and Zheng, Appendix A](https://arxiv.org/html/2611.09421#A1) and [Karpinski and Schmied, Theorem 6(i)](https://arxiv.org/pdf/1201.5821).

# A 75.1% differential tour guarantee by local exchanges

For a complete undirected graph with arbitrary rational edge weights, let $m$ and $M$ be the weights of its shortest and longest Hamiltonian tours. An explicit deterministic program returns a tour of weight at least

$$m + \frac{751}{1000}(M-m).$$

Lean proves that one finite program emits this tour using at most $K(L+1)^d$ elementary pointer instructions, where $L$ is the length of the serialized input word. The same constants and code work for any number of distinct weights, including negative values and ties. The proof constructs its own factor solver and centering routine. [End-to-end theorem](Primitive751FirstHalt.lean) · [Instruction model](PrimitiveVerification.md) · [A valid encoding for every rational instance](OrdinaryRationalSerialization.lean)

Amano and Makino prove a differential guarantee of $3/4$ for symmetric TSP. The guarantee here exceeds that published value by **0.1 percentage points**. The separate route in this repository to every guarantee below $4/5$ invokes the published ordinary four-fifths result. The 75.1% proof uses its own factor solver and tour construction. [Amano and Makino, Theoretical Computer Science (2025)](https://doi.org/10.1016/j.tcs.2025.115435) · [Ordinary guarantee used here](OrdinaryFallbackApproximate.lean)

## Why local exchanges suffice

1. The five-choice tour construction uses three edge sets. A degree-two factor covers the cities by cycles. Two degree-one factors are perfect matchings, one valued only on edges running between those cycles. With a cutoff of 100 for exhaustive ordering within short cycles, the tour construction tolerates an additive error of one ten-thousandth of the best tour weight in each of the three factor problems. This retains an ordinary guarantee of $7511/10000$. For the cycle cover, the proof compares all improved orderings of long cycles at once. This charges its optimization error once across the whole cover. [Error calculation](OrdinaryFallbackApproximate.lean)
2. To approximate a factor, round the nonnegative edge prices to integers at most $10^6 n$ and start with the empty edge set. Throughout the search each vertex has degree at most its requested degree. A move inserts at most $q$ edges and deletes at most $q+1$, where $q=10^6$ is fixed. Each accepted move increases the integer objective. Bounded tuples of edges enumerate the moves. [Local search](OrdinaryFactorLocalSearch.lean) · [Rounding](OrdinaryMatchingRounding.lean)
3. If no such move improves the partial factor $A$, any full factor $F$ satisfies $q\,w(F)\le(q+1)\,w(A)$ for the rounded prices. The proof cancels common edges, pairs incidences at each vertex, and assigns zero price to unused capacity. Sliding windows of alternating edges give feasible moves. Summing their inequalities counts each side with the required multiplicity, including when a window wraps around a short cycle. [Window inequalities](OrdinaryFactorWindows.lean) · [Comparison with every full factor](OrdinaryFactorPortComparison.lean)
4. On an even number of cities a partial matching can be completed without loss. A partial degree-two factor can be completed with at least $(n-3)/(n-2)$ of its weight for $n\ge4$. These bounds pay for rounding and completion within the error budget. The odd-order reduction and the signed-weight transfer then give $751/1000$ differentially. Each call on the large branch computes its factor by local search. [Factor completion](OrdinaryFactorCompletion.lean) · [Executable factor solver](OrdinaryLargeFactorWork.lean) · [Ordinary ratio and signed transfer](OrdinaryFiniteOracle.lean)

## Time bound and practical size

The input lists every ordered pair of cities once. Each entry contains both city keys and the canonical signed binary fraction for its weight. Entries may appear in any order. The source accounting uses a payload size equal to the sum of numerator and denominator bit lengths plus two units per entry. The final theorem measures $L$ in symbols of the external four-symbol word, including its keys and delimiters. [Keyed representation](OrdinaryRationalExactWork.lean) · [Relation between payload and tape length](PrimitiveInputLoad.lean)

The source program accounts for price arithmetic, city and edge comparisons, list construction and searches of stored tables. The large branch pays for generating the permutation tables for short cycles. A clocked interpreter computes the same itinerary and returns its exact first halting time in source transitions. The instruction-level proof implements each source transition with finite pointer code, reads the external input, and prints the output. [Source charge and transition count](OperationalVerification.md) · [Primitive proof](PrimitiveVerification.md) · [Permutation table construction](OrdinaryTemplateSetup.lean)

| Stage | Source routines covered by the reported charge |
| --- | --- |
| Rational input and centering | Clear denominators, run the scaling algorithm, and materialize both signed and nonnegative residual prices. [Centering](CenterRationalProgram.lean) · [Residual tables](CenterResidualGrids.lean) |
| Even number of cities | Compute three factors, decode the cycles, build the internal and exterior candidates, and choose a valid tour. [Even solver](OrdinaryLargeEven.lean) · [Exterior construction](OrdinaryExteriorBitWork.lean) |
| Odd number of cities | Construct the contracted price matrix for each of the ordered triples, compute its even tour, expand both orientations, and choose a tour on the original cities. [Odd solver](OrdinaryLargeParity.lean) |
| Final repair | Repair the tour using signed prices and check the permutation. [Signed repair](OrdinaryRepairBitWork.lean) · [Agreement on the city set](OrdinaryRepairLocality.lean) |

The branch that enumerates tours is practical only for very small instances. Its cutoff is approximately $2.353\times10^{53}$ cities, obtained by substituting $d=10^7$ and $s=35d$ into $s(128s^5+12)$. Every realistic instance therefore enters this branch. Its worst-case contribution to the polynomial bound is a fixed, enormous constant. The large branch also has a fixed exchange radius of $10^6$. The interest of this implementation is the approximation guarantee. [Cutoff](TourAlgorithm.lean) · [Exact branch](OrdinaryRationalExactWork.lean)

## Reproduce the proof

From the repository root, use Lean 4.14.0 and a built mathlib checkout at revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`.

```sh
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --target primitive --mathlib /path/to/mathlib4
```

The checker rebuilds the transitive local imports at trust level zero and checks each local theorem's axioms against `propext`, `Classical.choice` and `Quot.sound`. Use `--target all` for the source, operational and reduction suites as well. The source tests compare the public entry point with permutation enumeration on small signed examples, check factor completions, and compare the exterior tour construction with its reference implementation. [Source accounting theorem](Differential751Verified.lean) · [Operational interpreter](Operational751Verified.lean) · [Executable source tests](tests/Differential751Verified.lean)

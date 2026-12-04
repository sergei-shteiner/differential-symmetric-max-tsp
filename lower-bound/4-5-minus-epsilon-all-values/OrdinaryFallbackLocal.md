# A 75.1% differential tour guarantee by local exchanges

For a complete undirected graph with arbitrary rational edge weights, let $m$ and $M$ be the weights of its shortest and longest Hamiltonian tours. An explicit deterministic program returns a tour of weight at least

$$m + \frac{751}{1000}(M-m).$$

The program also returns a charge computed alongside the tour. Lean proves that there are constants $A$ and $k$ such that this count is at most $A(L+1)^k$ on the same run that returns the tour. Here $L$ is the binary rational payload defined below. The theorem covers any number of distinct weights, including negative values and ties. It has no matching-oracle or ordinary Max-TSP hypothesis. [Final theorem and executable entry point](Differential751Verified.lean) · [A valid encoding for every rational instance](OrdinaryRationalSerialization.lean)

Amano and Makino prove a differential guarantee of $3/4$ for symmetric TSP. The guarantee here exceeds that published value by **0.1 percentage points**. The separate route in this repository to every guarantee below $4/5$ invokes the published ordinary four-fifths result. The 75.1% proof uses its own factor solver and tour construction. [Amano and Makino, Theoretical Computer Science (2025)](https://doi.org/10.1016/j.tcs.2025.115435) · [Ordinary guarantee used here](OrdinaryFallbackApproximate.lean)

## Why local exchanges suffice

1. The five-choice tour construction uses three edge sets. A degree-two factor covers the cities by cycles. Two degree-one factors are perfect matchings, one valued only on edges running between those cycles. With a cutoff of 100 for exhaustive ordering within short cycles, the tour construction tolerates an additive error of one ten-thousandth of the best tour weight in each of the three factor problems. This retains an ordinary guarantee of $7511/10000$. For the cycle cover, the proof compares all improved orderings of long cycles at once. This charges its optimization error once across the whole cover. [Error calculation](OrdinaryFallbackApproximate.lean)
2. To approximate a factor, round the nonnegative edge prices to integers at most $10^6 n$ and start with the empty edge set. Throughout the search each vertex has degree at most its requested degree. A move inserts at most $q$ edges and deletes at most $q+1$, where $q=10^6$ is fixed. Each accepted move increases the integer objective. Bounded tuples of edges enumerate the moves. [Local search](OrdinaryFactorLocalSearch.lean) · [Rounding](OrdinaryMatchingRounding.lean)
3. If no such move improves the partial factor $A$, any full factor $F$ satisfies $q\,w(F)\le(q+1)\,w(A)$ for the rounded prices. The proof cancels common edges, pairs incidences at each vertex, and assigns zero price to unused capacity. Sliding windows of alternating edges give feasible moves. Summing their inequalities counts each side with the required multiplicity, including when a window wraps around a short cycle. [Window inequalities](OrdinaryFactorWindows.lean) · [Comparison with every full factor](OrdinaryFactorPortComparison.lean)
4. On an even number of cities a partial matching can be completed without loss. A partial degree-two factor can be completed with at least $(n-3)/(n-2)$ of its weight for $n\ge4$. These bounds pay for rounding and completion within the error budget. The odd-order reduction and the signed-weight transfer then give $751/1000$ differentially. Each call on the large branch computes its factor by local search. [Factor completion](OrdinaryFactorCompletion.lean) · [Executable factor solver](OrdinaryLargeFactorWork.lean) · [Ordinary ratio and signed transfer](OrdinaryFiniteOracle.lean)

## Time bound and practical size

The input lists every ordered pair of cities once, with a binary sign, numerator and positive denominator for its rational price. The entries may appear in any order. The formal size $L$ sums the lengths of the numerators and denominators plus two units per entry. A complete instance has $n^2$ entries, so the bound in $L$ also gives a polynomial in the full keyed input length. [Encoding](OrdinaryRationalExactWork.lean) · [Input-size and polynomial bound](Differential751Polynomial.lean)

The cost model charges bit-list arithmetic on prices, city and edge comparisons, list construction and traversal, and searches of stored tables. The centering algorithm uses city records with cached binary labels. Its setup charge includes generating those labels. The local search uses an explicit word-operation bound, a bound on the width of those words, and a tariff covering a full table scan. Generation of the permutation tables for short cycles is included. The source theorem bounds the reported charge. The clocked interpreter computes the same itinerary and returns its exact first halting time, which has a uniform polynomial bound for every city count. [Operational verification and counterexample](OperationalVerification.md) · [Search tariff](OrdinaryLargeFactorPolynomial.lean) · [Permutation table construction](OrdinaryTemplateSetup.lean) · [Whole-program composition](Differential751Program.lean)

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
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --mathlib /path/to/mathlib4
```

The checker rebuilds the transitive local imports in a fresh directory at trust level zero. It verifies the axiom dependencies of every local theorem against `propext`, `Classical.choice` and `Quot.sound`. The top-level theorem is `Differential751Verified.verified`. Its corollary `every_instance` uses the canonical serialization. The same command runs three executable tests. They compare the public entry point with permutation enumeration on small signed examples, check factor completions, and compare the exterior tour construction with its reference implementation. [End-to-end test](tests/Differential751Verified.lean)

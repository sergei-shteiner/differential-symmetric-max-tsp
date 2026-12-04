# The 75.1% source interpreter and its clock

For a complete undirected instance with an arbitrary signed rational weight on every edge, write $m$ and $M$ for the minimum and maximum tour weights. The verified deterministic algorithm returns a Hamiltonian tour $T$ satisfying

$$
w(T)\;\ge\;m+\frac{751}{1000}(M-m).
$$

The inequality also covers $M=m$. For example, when the two optima are 10 and 110, the guaranteed tour weight is at least 85.1. The endpoint includes every city count. The source interpreter's clock measures its transitions. A further theorem bounds the elementary instructions that read a serialized instance and emit the same tour. [Source interpreter](Operational751Verified.lean) · [Primitive running-time proof](PrimitiveVerification.md)

## What is counted

`Operational751Verified.run` takes the serialized city-pair list. Its specification also takes the rational instance, a proof that this list represents it, and symmetry. Those arguments justify correctness and termination. The executable interpreter follows the transition rules until the machine halts. Its two outputs are the tour and a unary integer $t$.

The theorem `end_to_end` says that the itinerary is exactly the one returned by the earlier source program, that it satisfies the displayed quality inequality, and that there exist **one coefficient and one degree**, independent of the rational weights and the city count, such that

$$
t\le K(L+1)^e.
$$

Here $L$ is the sum of the numerator and denominator bit lengths plus two units per input cell. Applying the independent transition function exactly $t$ times reaches the halt state containing $(T,t)$. Every earlier state is running. The proof of termination is erased from the interpreter. It supplies neither a route nor an iteration count to the code that runs. [Joint theorem and public entry point](Operational751Verified.lean) · [Clock](OperationalClock.lean) · [Interpreter](OperationalClockRun.lean)

The source machine uses immutable lists, explicit continuation stacks, signed binary price words and unary city indices. Following list tails, reading a matrix cell, comparing words and building an input-dependent list take explicit transitions. The clock performs one unary successor per transition, including the final halt instruction. For each of the public start, advance and output functions, Lean verifies a fixed program over pair allocation, field projections, nil tests and environment reads. This gives a polynomial instruction bound for a program that agrees with the source on every valid input. The verified model has immutable constructor cells. Native Lean allocation, garbage collection and compiler optimizations have their own costs. [Source dispatcher](Operational751Dispatch.lean) · [Agreement for the complete dispatcher](Primitive751Verified.lean) · [Primitive instruction semantics](PrimitivePointerCost.lean)

A one-step wrapper illustrates the distinction. Its finish function runs the entire interpreter and returns the tour. The wrapper genuinely halts on its first transition even if that transition does unbounded work. An independent audit constructed this wrapper and found that the IR check at commit `d003ca1` accepted it. The audit separately inspected the published start and step functions and found no path from either to the interpreter loop. The regression test now checks these roots separately from the outer run and rejects the one-transition wrapper for entering the interpreter.

## From a serialized instance to the returned tour

| Stage | What the proof checks |
| --- | --- |
| Small input | The cutoff comparison, denominator clearing, all permutation candidates, signed tour scores with the closing edge, and the production tie-break. The exact-branch machine alone uses at most ten times the old charge. [Exact branch](OperationalExact751.lean) |
| Centering | Construction of the keyed signed chart and the initial feasible factor, every scaling level and residual-cycle cancellation, recovery of the potentials, and the full mass matrix. The signed and clipped weight tables are then materialized. [Rational centering](OperationalRationalCenter.lean) · [Optimizer](OperationalCenterProgram.lean) · [Residual tables](OperationalResidualTables.lean) |
| Factors for the even solver | Rounding the binary weights, scoring local changes, checking degrees, searching candidates, and completing a matching or a 2-factor. The output list of edges, including its order, agrees with the source routine. [Matrix to completed factor](OperationalFactorCompleted.lean) |
| Tour construction | Three factor calls, cycle decoding, conditional-expectation assignment, joining and opening paths, tour scoring, and permutation validation. The short-row template table is built from an empty state inside the even call. [Even solver](OperationalUniformEven.lean) · [Exterior candidate](OperationalExteriorProgram.lean) · [Template generation](OperationalTemplates.lean) |
| Odd orders and signed repair | Enumeration of all ordered triples, the contracted matrices and even tours, both orientations of the expansion, the winning tour, and the guarded repair on the signed matrix. [Odd solver](OperationalOddParity.lean) · [Repair](OperationalRepairMachine.lean) |

The cutoff is approximately $2.35\times 10^{53}$ cities. The exact branch exhaustively explores tours below it. The fixed template table in the other branch includes $99!$ permutations of positions. Both features matter for interpreting the polynomial guarantee as an asymptotic result. [Cutoff](Differential751Program.lean) · [Template witness](OperationalCounterWitness.lean)

The previous native build could start constructing the fixed permutation table during module initialization, even for an exact-branch input. Two local compiler settings now defer this work until the even branch is called. The formal machine starts each template construction from an empty state and charges its full cost. [Native source change](OrdinaryLargeEven.lean) · [Template execution proof](OperationalTemplates.lean)

## How the old charge relates to elapsed steps

The earlier public function returns a tour and an accounting value $C$. Its original theorem proves a polynomial upper bound on $C$. There is also a polynomial upper bound on elapsed transitions **in terms of $C$ itself**. For uniform constants $A,e$, the exact first halting time satisfies

$$
t\le A(4C+1)^e+11C+1.
$$

For at least two cities, the denominator-clearing calculation pays enough to bound $L\le4C$. A separate exact-branch argument handles zero and one city, including the case of one very long denominator. [Relation to the old charge](Operational751SourceCharge.lean) · [Input-size bound](OperationalChargeSize.lean) · [Original theorem](Differential751Verified.lean)

A stronger constant-factor interpretation of $C$ can fail if the instrumented evaluator writes each intermediate accounting integer to a fresh binary word. Take three cities with every price equal to $2^h$. The source charge grows at most linearly in $h$. The traced denominator-clearing evaluator makes intermediate writes whose total bit length exceeds any fixed multiple of $C$ on this family. The counted subtotal is itself at most the square of the denominator-clearing charge on every input. This is a separate representation convention from the unary execution clock. [Counterexample](OperationalCounterBits.lean) · [Writes inside the evaluator](OperationalCounterLedger.lean)

## Reproduction

Use Lean 4.14.0 and a built Mathlib checkout at revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`. From the repository root run

```sh
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --target operational --mathlib /path/to/mathlib4
```

The command starts with an empty directory for local compiled modules. It asks the kernel to check the proofs, audits the transitive axioms of every local theorem and exercises the machines on concrete inputs. The interpreter test independently counts transitions, checks the first halt, compares with the old itinerary and scores it against exhaustive rational optima. Small centering and exterior tests run the large-branch components directly. [Verification script](verify_751.py) · [Interpreter test](tests/Operational751Verified.lean) · [Centering test](tests/OperationalCenterProgram.lean) · [Exterior test](tests/OperationalExteriorProgram.lean)

A separate regression check inspects the Lean 4.14 compiler’s intermediate representation of the public interpreter. It follows named calls and closures from the entry points, checks that the principal algorithm stages are reachable and reports any unreviewed loop or primitive call. An operand check examines where the arguments to arithmetic primitives come from along the initialization and transition paths. Both checks run against the pinned compiler. [Runtime graph check](tests/OperationalRuntimeIR.lean) · [Arithmetic operand check](tests/OperationalArithmeticIR.lean)

The 4 December 2026 audit of the earlier operational theorem covered 418 local modules and the transitive axiom dependencies of 10,650 local theorems. All seven operational test programs passed at that revision. Its compiler graph check visited 436 declarations and 764 call edges. The import closure of that operational theorem contained 411 local modules and 69,642 lines of Lean, including comments and blank lines and excluding Mathlib and tests. The `primitive` target rebuilds the subsequent instruction proof. [Primitive verification guide](PrimitiveVerification.md)

# The 75.1% theorem in elementary instructions

For every complete symmetric instance with rational weights, one fixed program prints a permutation of the cities. Its cyclic weight is at least $m+(751/1000)(M-m)$, where $m$ and $M$ are the minimum and maximum tour weights. Let $L$ be the length of the serialized input word. Lean proves that the program first halts after $t\le K(L+1)^d$ elementary interpreter transitions and that a clock started at zero reads exactly $t$ at that halt. The program and the constants $K,d$ are fixed before the input is given. The assertion includes negative prices, tied optima and all city counts. [First-halt theorem](Primitive751FirstHalt.lean) · [Statement in full](PrimitiveFirstPhysical.lean)

## What goes in and what comes out

The input gives the dimension and one keyed entry for every ordered pair of cities. All entries use canonical signed binary fractions and may appear in any order. The four input symbols denote an empty constructor, a join, and the two binary digits. The program receives only the encoded list of these symbols. The mathematical weights, the symmetry proof and the proof that the entries represent the weights occur in the specification. Every rational instance has such a serialization. [Input predicate](OrdinaryRationalExactWork.lean) · [Existence of a serialization](OrdinaryRationalSerialization.lean) · [Word format and parser](PrimitiveInputLoad.lean)

The returned bit string encodes the list of city numbers. A zero denotes an empty tree and a one precedes the encodings of the two children of a pair. This determines the tour uniquely. The printer follows the heap references, emits the tag for each occurrence and reverses the collected bits into output order. For a permutation of $n$ cities the expanded output has at most $(2n+2)n+1$ bits, including the unary city labels. [Output traversal and bound](PrimitiveOutput.lean) · [Unique decoding](PrimitivePrintCodec.lean)

For the canonical serialization, `Primitive751FirstHalt.every_instance` bounds the same first halting time in two ways. It is polynomial in the wire length and in the original binary rational payload. The wire contains at most $30(P+1)^2$ symbols for payload size $P$. The encoding of a word of $L$ input symbols occupies at most $12L+1$ tree nodes even without sharing, and a word of $b$ output bits occupies at most $4b+1$. Equality of the complete output values implies equality of the tours. [Canonical all-instance theorem](Primitive751FirstHalt.lean) · [Faithfulness and sizes of both tape encodings](PrimitiveTapeRepresentation.lean)

## Why the clock measures work

1. **The source transition has a finite implementation.** Lean proves that a single expression implements the actual public transition on every state at every city count. This includes the cutoff, exact enumeration, rational centering, the even and odd factor routines, and signed repair. Initialization and the stopping test have their own certificates. [Public transition and linked program](Primitive751Verified.lean) · [Centering](PrimitiveCenterVerified.lean) · [Ordinary solver](PrimitiveOrdinaryProgram.lean)
2. **The program pays for input and output.** A scanner reads the input symbols and allocates cells. The evaluator represents its heap as a list, fetches numbered cells by traversal and allocates cells explicitly. The solver's stop test triggers readback of the tour. The bound includes all three stages. [Input scanner](PrimitiveInputTape.lean) · [Heap instructions](PrimitiveHeap.lean) · [Printing the computed tour](PrimitiveRunPrint.lean)
3. **The interpreter has a closed instruction set.** Its expressions can fetch an environment entry, produce nil, allocate a pair of existing references, project either field, and branch on nil. Environment lookup charges for each traversed entry. The execution rules determine a unique output and instruction cost $c$ for any terminating run. A separate deterministic interpreter executes these rules with an explicit continuation stack. Lean proves its first halting time satisfies $t\le 3c+1$, every earlier state is running, and its counter increments once per successful transition. [Elementary cost rules](PrimitivePointerCost.lean) · [Whole-program cost bound](PrimitiveCostedTour.lean) · [Determinism](PrimitiveDeterminism.lean) · [Counted interpreter](PrimitiveFirstPhysical.lean)

This is an asymptotic existence and correctness theorem for a program in an immutable constructor-pointer model. A constructor operation accesses fields through references and allocates a fixed-size cell. Native Lean's compiler, allocator, garbage collector and hardware timings are outside the model. The source interpreter's own transition counter measures a different quantity. For practical scale, the source algorithm enumerates tours below a fixed cutoff of approximately $2.35\times10^{53}$ cities. [Source counter](OperationalVerification.md) · [Algorithm and constants](OrdinaryFallbackLocal.md)

## Reproduction

From the repository root, use Lean 4.14.0 and a built Mathlib checkout at revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`. The first command checks the primitive proof. The second runs the combined verification, including the source and operational suites and the conditional reductions.

```sh
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --target primitive --mathlib /path/to/mathlib4
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --target all --mathlib /path/to/mathlib4
```

The verifier rebuilds local modules in a fresh directory with `--trust=0`. It audits transitive axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`. The kernel checks the proof terms produced by the source translation tactics. [Verification script](verify_751.py) · [Source certificates](PrimitiveSourceCompose.lean)

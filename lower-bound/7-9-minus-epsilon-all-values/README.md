# Differential approximation for symmetric Max-TSP

Let \(L(T)\) be the sum of the edge weights of a Hamiltonian cycle in a complete undirected graph with arbitrary rational weights. Let \(L_{\min}\) and \(L_{\max}\) be its least and greatest possible tour values. The constructive result is that for each fixed rational \(0<\varepsilon<7/9\), a deterministic polynomial-time algorithm returns a tour satisfying

\[
 L(T)\ \ge\ L_{\min}+(7/9-\varepsilon)(L_{\max}-L_{\min}).
\]

This includes guarantees of 76%, 77% and 77.7% for instances with exactly three weight values and for general instances. The proof gives every fixed ratio strictly below \(7/9\). For two values the [earlier dedicated algorithm](../4-5-two-values/algorithm_binary.md) gives 80%.

A second proof obtains this same differential guarantee directly from the ordinary $7/9$ algorithm of Paluch, Mucha and Mądry. Lean verifies the reduction, including tour quality and polynomial cost on arbitrary signed rational input, assuming the ordinary implementation supplies its stated quality and cost. This route is independent of the ordinary $4/5$ exchange proof used in step 2 below. [Costed Lean reduction](../4-5-minus-epsilon-all-values/DifferentialEndpointReductions.lean) · [Ordinary 7/9 paper](https://doi.org/10.1007/978-3-642-03685-9_23)

## Construction and finite error

1. Solve a minimum directed assignment with forbidden diagonal and symmetrize its optimal dual potentials. Subtract the two endpoint potentials from each edge. This preserves tour differences, makes the residual weights nonnegative, and leaves a zero-cost derangement. In residual weights write \(m,M\) for the extreme tour values and \(\mu\) for the mean. The [zero-cost forest argument](min_derangement_audit.md) proves \(m\le (n-1)\mu/[2(n-2)]\). In particular for \(n\ge 4\), \(\mu\ge 2m-2M/(n-1)\), since \(m\le M\).
2. Compute an ordinary maximum-TSP approximation of weight \(A_1\ge4M/5\) on these nonnegative residual weights. [Dudycz, Marcinkowski, Paluch and Rybicki](https://arxiv.org/abs/1512.09236)
3. Obtain a triangle-free simple 2-matching by a PTAS with fixed error \(\eta\). The maximum tour is feasible. Complete this matching to a spanning cycle cover \(S\) of girth at least four. If the loose paths occupy one to three vertices, open a cheapest edge of the existing cycles to accommodate the paths. There are at least \(n-3\) such edges. Thus \(w(S)\ge (1-\eta)(1-1/(n-3))M\). [Matching PTAS, Theorem 1](https://arxiv.org/html/2603.09144v1) · [Cover completion](complete_cover.py)
4. On each cover cycle mark a quarter of the edges in expectation and join the resulting paths. The retained weight has expectation \(3w(S)/4\). Two vertices far apart on the cover contribute a connector with probability at least \(1/[2(n+12)]\). Only a bounded-degree graph of near pairs is excluded. The resulting deterministic tour has value \(A_2\ge 3w(S)/4+\mu/4-123M/[4(n+12)]\) for \(n\ge21\). All conditional expectations have polynomial bit complexity. [Cutting and joining proof](approx_patching.md) · [Deterministic construction](approx_threshold_derandom.md)
5. Return the better tour. The algorithm chooses by actual tour weight and requires neither extremal tour value.

For explicit constants, the three additive errors in \(A_2\) are at most \(3[\eta+1/(n-3)]M/4\), \(123M/[4(n+12)]\), and \(M/[2(n-1)]\). Their sum is at most \(\xi M\) for \(\xi=3\eta/4+33/(n-3)\). Consequently

\[
 A_1\ge 4M/5,\qquad A_2\ge 3M/4+m/2-\xi M.
\]

Weighting these inequalities by \(5/9\) and \(4/9\) gives \(9\max(A_1,A_2)\ge7M+2m-4\xi M\). For \(n\ge21\) the first step also gives \(m\le 2M/3\), so the differential ratio is at least \(7/9-4\xi/3\). If \(M=m\), any tour satisfies the original inequality. In all other cases we may divide by \(M-m\). Set \(\eta=\varepsilon/2\) and use the construction when \(n\ge\max(21,3+\lceil88/\varepsilon\rceil)\). Solve the smaller instances exactly. That cutoff is independent of the input size for each fixed ratio, and the two published subroutines and all the remaining steps run in polynomial time above it.

For example, **77%** follows by taking \(\eta=1/400\) and using the construction for \(n\ge 10{,}000\). Then \(\xi\le3/1600+33/9997<1/180\) and \(7/9-4\xi/3>104/135>77/100\). These parameter choices establish the worst-case theorem. Exact solution below the quoted cutoff is computationally expensive.

## Verification and literature

From the repository root run `python3 -B lower-bound/7-9-minus-epsilon-all-values/verify_approx.py` with Lean 4.14.0 and Python 3.10 or later on PATH. Use `--lean-only` to rebuild the proof modules in a fresh directory and print the kernel axiom dependencies. The Python checks independently exercise completion of 2-matchings, the derangement and cut distributions, and the conditional expectations against exhaustive enumerations. The [formalization status](FORMALIZATION.md) identifies the graph theorems already checked and the precise large-input assumptions of the [route-level theorem](route_guarantee.lean).

The general differential guarantee reported by [Amano and Makino](https://doi.org/10.1016/j.tcs.2025.115435) is \(3/4\). The result above is a research manuscript. A search of the literature did not locate an earlier statement of this general differential \(7/9-\varepsilon\) guarantee.


The [hardness chronology](../../upper-bound/README.md) gives the current upper bound.

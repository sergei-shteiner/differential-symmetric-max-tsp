# What the Lean theorem proves

[RouteGuarantee.route77](route_guarantee.lean) returns a concrete ordering of the input stops. For arbitrary comparison tours \(T_l,T_h\) it derives

\[
77w(T_h)+23w(T_l)\le100w(T_{\rm out}).
\]

Taking the shortest and longest tours gives the 77% differential guarantee. The small-input branch has no additional hypotheses. For large inputs the theorem receives a function returning two tours, together with explicit inequalities for their weights, the residual mean, the matching weight and the cycle cover weight. It does not establish the existence of a polynomial-time implementation supplying all of those inputs. A statement may depend only on Lean's ordinary foundations and still take substantive mathematical hypotheses as arguments.

## Kernel-checked results

| Part | Statement in the formalization |
| --- | --- |
| Assignment normalization | Given a feasible directed assignment dual and a derangement attaining its value, the doubled symmetric residual is nonnegative on every off-diagonal edge, vanishes on every arc of that derangement, and changes every tour's doubled score by the same constant. [AssignmentCenter.zero_derangement and residual_tour](assignment_center.lean) |
| Matching completion | Given a matching represented by its disjoint paths and cycles of length at least four, the proof constructs a cover of exactly the same vertices with \((n-3)(Q-S)\le Q\). It considers every edge of the existing cycles as a place to insert the loose paths. [CoverRepair.cheap_completion](cover_repair.lean) |
| Cut probabilities | Enumeration of the possible masks proves the exact quarter marginal for each physical edge in groups of sizes 4–7. Finite products give the joint endpoint moment for distinct incident groups, its tilted first moment, and a bound on unmarked runs straddling the end of a cycle. [CutDistribution](cut_distribution.lean) |
| Reciprocal bound | On that concrete finite product sampler, the expected endpoint quantity \(q_uq_v/[2(R-1)]\) for each far pair is at least \(1/[2(n+12)]\). The proof handles the rational denominator for all supported cut counts. [CutDistribution.far_connector](cut_reciprocal.lean) |
| Near edges | On any explicitly supplied loopless edge list of maximum degree 28, greedy matching and completion to an actual tour give total weight at most 55 times maximum tour weight. [NearMatching.near_tour](near_matching.lean) |
| Joining paths | Permuting and optionally reversing disjoint paths visits precisely the original vertices. The actual cyclic walk cost is the sum of path weights and all joining edges, including the final edge. [PathSplice.hamiltonian and splice_cost](path_splice.lean) |
| Cheap forests and the residual mean | Decomposing a supplied zero derangement, forming paths on at most three vertices and joining them gives the sharp bound for the true minimum. Given a primal-dual assignment certificate and the actual average over orders, Lean derives the mean inequality in the route theorem. [Minimum-tour theorem](cheap_splice.lean) · [MeanBridge.residual_mean](mean_bridge.lean) |
| Constructing the forest | Given an actual cover of long cycles, one common cut sample produces paths on the original vertices and exactly the claimed retained weight. [CutCover](cut_cover.lean) |
| Deterministic decisions | A quadratic number of insertion variants suffices for the path order. The cut decisions use a factored lower bound on the connector score, with an explicit polynomial count of local evaluations. [Greedy path order](path_splice.lean) · [Cut objective](cut_score.lean) · [Selecting the masks](cut_derandom.lean) |
| Exact small-input branch | A finite search enumerates orders, filters by permutation, and returns a tour of maximum cost. Lean also checks the number of candidate words before filtering. [ExactBranch.maximizes and word_count](exact_branch.lean) |
| Portfolio and finite constants | The finite-size proof uses the actual city count and explicit matching, cover, joining and assignment inequalities. It implies 77% at \(n\ge10{,}000\) and proves the cofinal sequence \(7/9-1/k\) at \(n\ge1000k+3\), \(k\ge2\), with PTAS precision \(1/(2k)\). [FiniteGuarantee](finite_guarantee.lean) |

## Remaining boundary

The route theorem still takes the large-input inequalities as arguments. The remaining assembly must bind all far-pair slot labels to the actual endpoint counts on distinct paths of the selected forest and feed their combined connector reward into the route theorem together with the checked near-edge and mean estimates. The assignment subroutine must supply its primal and dual certificate. The rational input encoding and polynomial bit-time bounds for the complete implementation must be connected to the theorem.

Two independent mathematical results are used for the long tours. The ordinary \(4/5\) Max-TSP algorithm and the weighted triangle-free 2-matching PTAS have mathematical proofs in their respective papers. This repository currently imports neither theorem as a kernel-verified implementation of that algorithm. A proof relative to precisely these two algorithms would be a distinct intermediate milestone. [Ordinary Max-TSP](https://arxiv.org/abs/1512.09236) · [Weighted triangle-free 2-matching](https://arxiv.org/html/2603.09144v1)

Run `python3 -B lower-bound/7-9-minus-epsilon-all-values/verify_approx.py --lean-only` with Lean 4.14.0 on PATH to reproduce the formal checks. The checker inspects the axiom dependencies of the named theorems, including the final conditional route theorem.

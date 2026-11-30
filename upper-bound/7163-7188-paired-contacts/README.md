# Three-weight differential Max-TSP

The [later simultaneous-parity reduction](../4699111-4718592-parity-graph/README.md) gives a stronger hardness bound.

The [eight-gap reduction](transfer_split_medium.md#eight-gap-improvement) puts the ceiling at **7163/7188 (99.6521981%)**. For every fixed larger ratio, a deterministic polynomial-time algorithm on the fixed palette $\{0,1,2\}$ implies $P=NP$. Shifting all rewards by two preserves the differential ratio and gives the metric palette $\{2,3,4\}$. The strict sub-99% question remains open here.

The graph has $m$ source parity equations and reachable reward at least $120m-o(m)$ in the completeness limit. Every tour in the soundness case loses at least $(250/599-o(1))m$ from the same reference reward. The ratio of these two limiting quantities gives $1-25/7188$. The [six-city contact and checker proofs](transfer_weighted.md#graph-and-local-accounts) handle arbitrary tours. The [eight-gap consistency proof](transfer_split_medium.md#eight-gap-improvement) and the [regular signed parity source](https://link.springer.com/article/10.1007/s10878-020-00659-0) supply the complexity reduction.

The earlier proof route for $287/288$ relied on the random-matching claim in Theorem 5 of that source. A [cut of weight 11 with twelve contacts on its smaller side](direct_contracted_obstruction.md) disproves the high-probability claim for that particular distribution. The eight-gap proof uses Theorem 2 and establishes its own expansion bound. It therefore also implies the earlier numerical ceiling. An independent [two-type construction](wires_typed.md) gives $39861/40000$.

Run `python3 -B upper-bound/7163-7188-paired-contacts/verify_ceiling.py` with Python 3.10 or later and Lean 4.14.0 on PATH. It reconstructs the local Python checks, certifies the spectral and entropy bounds with rational arithmetic, checks the explicit cut, and builds six Lean modules. Lean covers the local devices, the [sum of their soundness charges](transfer_accounting.lean), [majority decoding and the final rational bound](transfer_split_medium.lean), and the concrete counterexample. The probabilistic existence argument, completeness assembly and reduction from the published source are written proofs.

The [two-circle budget calculation](two_circle_budget.md) explains a limitation of this family of proofs. Even ideal expansion leaves a ceiling of at least $101/102$ under its stated port-accounting assumptions. The [finite enumeration](forest_profiles.md) includes arbitrarily large checker devices with disconnected honest configurations.

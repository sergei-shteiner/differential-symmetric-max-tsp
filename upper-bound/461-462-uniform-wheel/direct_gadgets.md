# What four-port substitutions can certify

The eight-city parity gadget in Karpinski and Schmied's symmetric binary TSP reduction has four ports and two canonical spanning paths. One visits the gadget from its top left to its top right port. The other visits it from bottom left to bottom right. The section below checks substitutions for this gadget, holding fixed the external unit-reward edges and the preceding XOR-to-Hybrid construction. [Karpinski and Schmied, §7, Figures 45–47](https://arxiv.org/pdf/1201.5821)

## A sufficient local lifting criterion

Consider a replacement on $k$ cities. Make its two canonical paths have the same reward $b-1$, and let every exterior edge retain the original reward. If a distinguished tour uses one canonical path per gadget, its reward changes by $b-8$ per gadget. The effective budget is $b$; in an unweighted replacement $b=k$. Missing all positive external connectors permits tours of very low reward in the sparse binary construction.

It suffices for soundness to lift every internal linear forest $F$ and every compatible choice of external edges to a linear forest in the original gadget. Keep the same chosen external edges. Forbid joining two externally occupied ports unless the replacement forest already joined them. If the lifted forest on the eight vertices has $c$ components, it has $8-c$ internal unit edges, so require

$$c\le b-w(F).$$

This allows sequential substitution in a forest of rewarded edges: degrees are preserved within the upper limit of two, and each old gadget introduces only connections that were already present in the new forest. Consequently no cycle appears. A full Hamilton cycle made entirely of positive edges can first be cut once at a bounded loss; this additive constant is negligible in a linear-size gap reduction at a fixed strict margin.

For the **empty** forest in a replacement, consider one external incidence at each of the four ports. In a permissible lift the four ports belong to different components. Thus **$b\ge4$ for every replacement admitting this local certificate**, regardless of its number of vertices or nonnegative internal prices. If one further demands soundness for two external incidences at every port, all four ports must be internally isolated. Of the four nonports, the graph induced by them has only the middle horizontal edge. This stronger certificate requires $b\ge7$. The latter extra demand need not arise at all ports in a specific source instance.

The round-four wheel uses $30E$ parity gadgets, and the rest of the canonical budget contributes $3E+o(E)$. Under this interface even $b=4$ gives budget $123E+o(E)$ against a limiting gap of $E/2$. The zero-baseline analysis would then exclude ratios strictly above $245/246$, approximately 99.5935%. This is a **limitation of the lifting criterion and accounting**, not an inapproximability result at $245/246$. Reconnections across gadgets, different gap-producing constraints, and a different bound on attainable tour width lie outside the criterion. [Round-four counts and reduction](../485-486-three-price-embedding/wheel19.md)

## Exhaustive test of smaller binary gadgets

The [finite checker](direct_gadgets.py) enumerates all candidate graphs on four through seven vertices up to a sufficient relabelling and deletion of unused edges. Given two canonical spanning paths, delete every edge outside their union. Both paths survive and the number of alternative forests can only decrease, so this does not exclude a valid substitution. Fix the order of the nonports on the first path by relabelling them. Reject first any candidate with a spanning path between a top and a bottom port. The original cannot match that one-component forest for the corresponding two external edges. Test the surviving candidates against every forest profile with at most one external edge per port.

| Cities | Distinct path unions checked | Survive the path test | Satisfy the local forest criterion |
| ---: | ---: | ---: | ---: |
| 4 | 3 | 0 | 0 |
| 5 | 29 | 0 | 0 |
| 6 | 250 | 2 | 0 |
| 7 | 2,184 | 10 | 0 |

This excludes a binary substitution of at most seven cities with this proof of soundness. It leaves open a smaller gadget using facts about its neighbours in actual tours. Run `python3 -B upper-bound/461-462-uniform-wheel/direct_gadgets.py`.

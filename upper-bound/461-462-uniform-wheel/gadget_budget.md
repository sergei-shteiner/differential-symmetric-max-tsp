# The internal reward of a four-port parity gadget cannot drop below seven under local forest comparison

Take the symmetric eight-vertex parity gadget in Figure 45. Its four ports are numbered top left, top right, bottom left, bottom right as 0,1,2,3. Its two intended spanning paths have endpoint pairs 01 and 23 and both collect seven unit edges. Normalize an external good edge to one and an unspecified edge in the complete reward graph to zero. [Karpinski and Schmied, Section 7, Figure 45](https://arxiv.org/pdf/1201.5821#page=40)

An outside environment attaches at most one good edge to each port. Its relevant part consists of a matching of ports joined by paths outside the gadget, and possibly stubs at other ports. A stub is a path with only one end in the gadget. The empty environment is allowed. These 43 states occur even when no port has two external incidences. For such a state \(D\), write \(s_G(D)\) for the largest internal reward obtainable in gadget \(G\) while the inside and the specified outside together have maximum degree two and contain no cycle. Isolated cities are permitted.

**Theorem.** Suppose a replacement \(H\) has any number of vertices, arbitrary nonnegative internal edge rewards, and two spanning paths with endpoint pairs 01 and 23, both of reward \(K\). If
\[
           s_H(D)-K\ \le\ s_G(D)-7
\]
for each of the 43 outside environments, then \(K\ge7\).

The inequality expresses a particular local proof method. It lets one expand a linear forest in a modified instance back into the old gadget while retaining at least its reward after the canonical offset. The theorem applies even when the new internal weights have more than three values. It leaves open replacements that exploit correlations between adjacent gadgets, change the port semantics, use unequal rewards for the two truth values, or decode an assignment directly.

## A one-edge cut disposes of every larger gadget

Take the environment consisting of one outside path joining the endpoints of a canonical spanning path \(P\). In the original gadget, a seven-edge internal forest must be a Hamilton path. Its endpoints would have to be precisely the two externally attached ports so that their degrees remain at most two. Joining them outside then creates a cycle. Hence \(s_G(D)\le6\). In the proposed gadget, deleting any one edge \(e\) of \(P\) gives a forest compatible with this environment. Consequently
\[
                K-w(e)\le s_H(D)\le K-1.
\]
Every edge on either canonical path has weight at least one. A gadget on \(k\ge8\) vertices therefore has \(K\ge k-1\ge7\).

## Exact finite check for four through seven vertices

Fix one witnessing path \(P\) from 0 to 1 and one path \(Q\) from 2 to 3. It suffices to consider their union. Additional edges only increase the reward available in an environment. For each linear forest \(F\) in the union, compute
\[
          d(F)=7-\min_{D\text{ compatible with }F}s_G(D).
\]
Both compatibility and \(s_G\) are computed by enumerating edge subsets. The original gadget has nine edges. When gluing forests, a degree overflow occurs at a shared port whenever the two port degrees sum to more than two. A cycle occurs precisely when merging the outside connections rejoins two port vertices already connected. We need all of the inequalities
\[
        w(F)-K\le-d(F),\qquad w(P)=w(Q)=K,\qquad w_e\ge0 .
\]

For each path pair the checker obtains a rational lower-bound certificate. Write \(y_F\ge0\) for its forest multipliers and \(z_P,z_Q\) for its free multipliers. Its checks are
\[
 z_P\mathbf 1_{e\in P}+z_Q\mathbf 1_{e\in Q}\le\sum_{F\ni e}y_F,\qquad
 \sum_F y_F-z_P-z_Q\le1,\qquad
 \sum_Fd(F)y_F\ge7 .
\]
Multiply the forest inequalities by \(y_F\), use the two path equalities and \(w_e\ge0\), and obtain \(K\ge\sum_Fd(F)y_F\). The solver supplies candidate multipliers. The checker performs these validations with exact rational arithmetic for every path pair. It also verifies that the original response table is invariant under every port relabelling used for symmetry reduction.

| Cities | Pairs after naming the interior vertices by their order in the first path | Classes after reversing and swapping paths | Minimum of certified lower bounds |
|---:|---:|---:|---:|
| 4 | 4 | 2 | 8 |
| 5 | 36 | 7 | 9 |
| 6 | 288 | 46 | 7 |
| 7 | 2,400 | 324 | 7 |

Run `python3 -B upper-bound/461-462-uniform-wheel/gadget_budget.py` with SciPy installed. Combined with the one-edge argument this covers every possible order. [Rational certificate generator and verifier](gadget_budget.py)

## The six-city bound is attained

Suppress each of the two degree-two vertices on the vertical sides of Figure 45. Replace its two incident edges by a single edge of reward two between the corresponding ports. Keep the remaining five edges at reward one. This six-city gadget has canonical reward seven. In any candidate forest, expand a selected edge of reward two back to the two old edges of reward one, and insert the suppressed vertex as an isolated vertex when its edge is absent. This preserves internal reward, all external incidences and acyclicity. It proves the local inequality in every outside environment. Thus reducing the number of cities from eight to six in this way leaves the accounting for the differential ceiling exactly the same.

[The Lean lemmas](gadget_budget.lean) verify aggregation of the dual inequalities for arbitrary finite sets of rows and edges, and the lower bound obtained by deleting each canonical path edge. The topology enumeration and the rational certificates for its 379 path-pair classes are checked by Python.

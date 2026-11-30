# Balanced paired-socket matching tests of degree two

Use two sockets \(A_i,B_i\) for input coordinate \(i\). A word \(a\) retains exactly those sockets with \(a_i=1\). A fixed bipartite graph \(D\) on the two socket sets accepts if its induced graph has a perfect matching. Write
\[
 h(a)=|a|-\nu(D[a]),\qquad
 F(a)=\min_b\left(2h(b)+d_H(a,b)\right).
\]
Here \(\nu\) is maximum matching size, so \(2h\) is the total number of unmatched sockets. \(F\) allows changing one input bit for a unit cost. This note concerns the predicate and its exact loss. It does not assume that local perfect matchings already form a globally valid tour.

**Theorem.** Suppose \(D\) is simple and 2-regular, and there is a distribution on accepted words with unbiased, pairwise independent input coordinates. For a uniformly random input \(U\),
\[
                           \mathbb E F(U)\le k/8 .
\]
The constant is tight when \(3\mid k\). The honest law may be nonlinear.

Every connected component is an even bipartite cycle. It contributes to exactly one of the three cases below, with input indices disjoint across components.

* Every index has a matching edge \(A_i B_i\). All words are accepted.
* There are three input indices, and the graph contains every \(A_i B_j\) for \(i\ne j\). The rejected words are the three singletons.
* There are three input indices, exactly two of which have a matching edge \(A_i B_i\). The sole rejected word is the singleton on the index without such an edge.

To see that components do not split indices, fix any component. Every accepted word has as many selected left as right sockets in it. Subtracting the mean, the resulting integer linear combination of the centered input bits is identically zero. They are pairwise orthogonal and have positive variance under the honest law. Every coefficient is therefore zero. Each index represented in a component occurs on both sides in it.

Read the input names in order along one of these cycles, so each name occurs twice. Call adjacent copies of the same name \(u,u\) a dimer; they correspond to an edge \(A_u B_u\). For every position that is not part of a dimer, its name is distinct from those of its neighbors. The neighbor names are also distinct since they are sockets of the same side. Write \(u,x,v\) for their bits with \(x\) the middle one. Under every accepted word, \(x=1,u=v=0\) is impossible. Pairwise unbiased independence then forces \(x=u\oplus v\) almost surely: each of \((u,x)=(1,1)\) and \((v,x)=(1,1)\) has probability \(1/4\), and their union must have probability \(1/2\). This gives \(x=1\) exactly on \(u\ne v\).

With no dimer the resulting recurrence in the bits repeats with period three. Almost surely equal input bits have the same index by pairwise independence. The cycle length is even, is a multiple of three, and contains each name exactly twice. It must have length six and be the second case. With only dimers, every word can select its own \(A_i B_i\), giving the first case.

For a mixed cycle, first exclude just one dimer \(u,u\). The sequence from its second copy back to its first has period three until the return, so it must have exactly two intermediate positions, or else \(u\) reappears in the interior. Those two positions have different names and each appears only once in this component, contrary to the balance just proved. Likewise between distinct successive dimers \(u,u\) and \(v,v\) there can be at most one intervening position: when there are two or more, the third step from \(u\) must repeat its name, either as another intermediate position or as \(v\). If one position intervenes, its name has bit \(x=u\oplus v\).

Start at any such singleton gap and condition the honest word on \(u=0,v=1\), an event of probability \(1/4\). The selected run beginning with \(x=1\) must have even length in any perfect matching. All following full dimers contribute either two consecutive selected sockets or a break at a zero dimer. Thus the run must reach the next singleton and include it; otherwise it has odd length. Every intermediate dimer bit is identically one on the conditioning event. For any fourth input \(h\) distinct from \(u,v,x\), its centered sign is orthogonal to \(1,(-1)^u,(-1)^v,(-1)^{u+v}\). These four functions span the functions on \((u,v)\), so \(h\) is a fair bit even conditioned on \(u=0,v=1\). It cannot be an intervening dimer of fixed value one. Only \(v\) is available because \(x\) has no dimer and \(u=0\). The next singleton is therefore immediately after dimer \(v,v\). Write \(w,w\) for the dimer on its other side. That next singleton has value \(v\oplus w=1\) on the same conditioning event, so \(w=0\) throughout the event. By the same argument its name must be \(u\). Both singleton gaps between \(u,u\) and \(v,v\) have the bit \(u\oplus v\) and hence the same name \(x\). This is precisely the third case.

For either six-cycle all rejected words have Hamming distance one to an accepted word, and the full and zero words are accepted. Checking the three singleton words yields the two rejection lists above. Since the component inputs are disjoint, \(F\) adds over the components. Its expectation is \(3/8\) for each three-input component of the second type, \(1/8\) for the third type, and zero for the first type. For sharpness take disjoint off-diagonal triangles and uniform independent even-parity triples as the honest distribution.

## A higher-degree enumeration for the fifteen-bit simplex predicate

Index the fifteen nonzero elements of \(\mathbb F_{16}\) by powers of \(\alpha\) with \(\alpha^4=\alpha+1\). A set of shifts \(T\subseteq\mathbb Z/15\) gives a directed Cayley test with edges \(A_i B_{i+t}\) for \(t\in T\). Its candidate honest words evaluate all binary linear functionals on the fifteen field elements. Multiplication by nonzero elements acts transitively on the nonzero functionals. Checking a single nonzero word suffices by translation invariance. A shift zero would give every coordinate a matching edge to its own copy; those tests accept everything.

The [enumerator](paired_socket_cayley.cpp) covers all \(2^{14}\) choices without shift zero, including the immediate exclusions of degrees zero and one. The Frobenius map doubles every shift, and transposition negates every shift. Both operations preserve the acceptance test on the code and the distribution of \(F\). For each representative shift set of degrees two to five accepted on the code, the program computes an ordinary augmenting-path maximum matching on each induced graph, followed by the exact Hamming distance transform on the fifteen-dimensional cube. The largest sums of \(F\) across the 32,768 words are:

| Degree | Tested orbits | Accept the code | Maximum sum | Attaining shifts |
|---:|---:|---:|---:|:---|
| 2 | 15 | 1 | 61,440 | 5, 10 |
| 3 | 50 | 4 | 47,145 | 3, 6, 8 |
| 4 | 137 | 49 | 37,830 | 2, 7, 9, 12 |
| 5 | 263 | 199 | 32,505 | 1, 4, 6, 9, 11 |

For each honest shift set of degree at least six the program also tests all immediate single-shift deletions until it finds another honest set. It finds such a deletion for *every* candidate in those degrees. Adding a shift cannot increase \(h\) or \(F\), hence the best mean per input across all degrees is exactly \(61440/(32768\cdot15)=1/8\). This rules out an improvement from other Cayley shifts on this field. It leaves open asymmetric higher-degree tests and constructions in which several physical socket pairs repeat one source coordinate.

## Four signed copies with crossed socket pairings

Take all four even translations \(000,011,101,110\) of a common three-input word. Make one six-cycle of the off-diagonal type on the three sockets of each side of every translation. A physical contact may pair its left input-\(i\) socket with the right input-\(i\) socket of *another* translation as long as the two signs of \(i\) agree. For each coordinate and sign there are exactly two translations to match, independently giving two permutations. There are 12 physical contacts and \(2^6=64\) wirings. All honest even base words still give a perfect matching. Every odd base word gives three singleton hubs and one all-active hub, for a raw total of six unmatched sockets. The independent [enumerator](paired_socket_offsets.py) optimizes the 12-bit mask over all \(4096\) possibilities by Hamming transform. Across the eight base words the sum of the robust losses is **12 for each one of the 64 wirings**. Thus even allowing every compatible signed cross-wiring here, the mean stays \(12/(8\cdot12)=1/8\) per physical contact.

A weaker bound applies to repeats of distinct adjacent labels in general. If every socket and its two neighbors have different source coordinates and the underlying graph remains 2-regular, the honest-word argument forces the three-periodic label pattern along each component, with signed bits obeying the displayed even relation. In the presence of signs or repeated input names, equalities here mean equality of the actual signed bit functions. A uniform independent draw of the distinct base bits then gives each one of the eight triples with the same probability. On a component of length \(6t\), a singleton colour leaves \(2t\) unmatched sockets, and each of the other five triples admits a perfect matching. Therefore the raw expected loss is \(3t/4\), or \(1/4\) per physical contact. Taking \(b=a\) bounds the robust loss by the same number, even if paired sockets of one physical contact belong to different components.

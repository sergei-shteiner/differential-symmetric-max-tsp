# A three-weight differential ceiling of 371/372

For symmetric Max-TSP with edge rewards in the fixed set $\{0,1,2\}$, a deterministic polynomial-time differential guarantee strictly greater than $371/372$ would imply $P=NP$. Adding two to every edge gives the same conclusion for the metric palette $\{2,3,4\}$. This bound is about 99.73118%. The proof leaves the endpoint open.

## Source and graph

Take the structured Hybrid gap of Karpinski, Lampis and Schmied, Theorem 3, with ternary right-hand side **one**. With $m$ ternary equations there are $3m$ contact occurrences, $9m$ matched pairs of checkers and $21m$ circle equalities. Each matched pair satisfies an inequality when the two checkers have opposite bits. Each contact occurs on one circle and in one ternary equation. In YES, a circle-consistent complementary assignment violates at most $\epsilon m$ ternary equations. In NO, every assignment violates at least $(1/2-\epsilon)m$ equations in total. The ratio of the number $v$ of original variables to $m$ can be made arbitrarily small by repeating all source equations equally before the bi-wheel construction. For each fixed gap margin the repetition and occurrence bounds are constants. The constant-size bi-wheels can be fixed deterministically. [Source theorem and its preceding construction](https://arxiv.org/pdf/1303.6437#page=8) · [Use of repetition in its TSP gap](https://arxiv.org/pdf/1303.6437#page=16)

Make one disjoint eight-city selector for each of the $9m$ pairs and $3m$ contacts. Number its cities 0 through 7. Declare its internal edges 04, 06, 15, 17, 25, 26, 34, 37, 45 good. In a checker selector, ports 0,1 belong to its first circle site and ports 2,3 to its complementary site on the other circle. At a contact the circle uses 0,1. On each circle, add a good edge from the outgoing port of each site to the incoming port of the next. For each ternary equation, add just the three edges of the triangle joining **port 2** of its three contacts. This completes the list of good edges.

Mark every checker-selector city and all contact-selector cities except city 3. A good edge earns the number of marked endpoints; every other edge earns zero. The complete graph has $96m$ cities and $93m$ marks. All three prices occur: a missing edge earns zero, a contact edge 34 earns one, and a checker edge 04 earns two. For a tour $T$, write $D(T)$ for the total number of incidences at marked cities occupied by edges outside the good list. Counting the two slots at each marked city gives the exact identity

$$
W(T)=186m-D(T).
$$

## Completeness

Use the consistent source assignment, and call a site active when its bit is one. Each selector admits spanning paths with port pairs 01 and 23. Explicit vertex orders are 0,6,2,5,4,3,7,1 and 2,6,0,4,5,1,7,3. At each checker pair use the path on the active circle. At each active contact use path 01. The good circle edges join these paths into one cycle per original variable. At each idle contact use path 23. A satisfied ternary equation has zero or two idle contacts. If there are two, use their triangle edge to join their paths. For a failed equation there are one or three idle contacts; pair any two if possible, leaving exactly one unmatched port 2.

The resulting spanning subgraph consists of variable cycles and paths. Its path endpoints are unmarked ports 3, plus one marked port 2 per failed equation. Break one edge on each variable cycle; this frees at most two more marked endpoints per variable. Join the resulting paths in cyclic order in the complete graph. Each endpoint is used once and any added good edge can only increase reward. Consequently some Hamiltonian tour has $D(T)\le \epsilon m+2v$. All component paths have distinct endpoints and contain at least one full selector. For the asymptotic input family the cyclic joining yields a simple tour.

## Soundness for an arbitrary tour

In each selector the chosen internal good edges form a linear forest. An internal cycle would use the entire tour, which also has cities in other selectors. At each port write $a_i$ for the parity of the number of incident external good edges used by the tour. Circle ports have zero or one such edge; a triangle port may use both its triangle edges. The two legal predicted port profiles are 1100 and 0011 in the order 0,1,2,3. For a checker the Hamming distance to the closer prediction on all four bits is at most its number of missing good incidences. For a contact the distance on **only bits 0,1,2** is at most its number of missing good incidences at **only the seven marked cities**. These are the finite `selector_rounding` and `contact_rounding` theorems: they cover every internal forest and all external degrees 0,1,2. [Lean proof](transfer_rails.lean) · [Independent Python enumeration](transfer_rails.py)

Choose a minimizing prediction separately for each selector. Give the active checker in each pair bit one, its mate zero, and each contact the bit of its predicted circle pair. Every matching equation is satisfied. A failed circle equality predicts different endpoint bits for one circle edge. Its two observed endpoint bits agree, so at least one of those two distinct port positions disagrees with its prediction. Each such position belongs to one circle edge.

The three observed triangle bits have even sum: each used triangle edge contributes one at both ends. The predicted port-2 bit is one precisely at an idle contact. A failed ternary equation therefore predicts an odd sum and has at least one discrepancy at its own triangle. These ports are disjoint from the circle ports and from those of other triangles. Adding the local bounds shows that the decoded Hybrid assignment violates at most $D(T)$ equations. In NO, every tour therefore earns at most $(186-1/2+\epsilon)m$.

The [end-to-end checker](direct_triangle_check.py) builds instances on 384 and 768 cities, constructs complete tours under all eight assignments of their three source variables, and checks the same inequality on 1,280 modified or randomly ordered tours. Run `python3 -B upper-bound/7163-7188-paired-contacts/direct_triangle_check.py` to reproduce these examples.

## Strict gap

For a differential ratio $\alpha$, nonnegative rewards give $W(T)\ge \alpha M+(1-\alpha)m_{\min}\ge\alpha M$, where $M$ and $m_{\min}$ are the two tour extrema. The limiting YES lower bound per equation is $186\alpha$, and the limiting NO upper bound is $186-1/2$. Their strict separation is precisely $\alpha>371/372$. More explicitly, put $\delta=186\alpha-185.5>0$; take $(1+\alpha)\epsilon+2\alpha v/m<\delta$. Running the putative algorithm and comparing its tour weight with the NO upper bound distinguishes the NP-hard promises. The number of cities and the construction time are polynomial. The local proof is machine-checked; the construction, the global decoder and the source reduction use the arguments above.

## Binary variant

Keep all $96m$ cities. Add a clique on port 3 of **all** contact selectors, across clause and variable boundaries. Give every edge on the resulting good list reward one and all other edges zero. A tour with $k$ zero edges has at most $2k$ missing good incidences at the previously marked cities. The extra good edges attach exclusively at unmarked port 3. The local contact lemma permits external degree two there and ignores its predicted bit. The same decoder therefore violates at most $2k$ equations.

In the YES construction an endpoint at port 3 can join any other port 3 on a different path at reward one. Concatenate all paths from the completeness proof in any cyclic order. Each connector joining two port-3 endpoints earns one, and any other connector consumes at least one of the at most $2v+f$ other endpoints, where $f$ clauses fail. The resulting reward is at least $96m-2v-f$. NO implies $k\ge(1/4-\epsilon/2)m$. The limiting binary ceiling is $(96-1/4)/96=383/384$.

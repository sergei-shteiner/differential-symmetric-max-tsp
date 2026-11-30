# A three-price ceiling of 1005782429/1010257920

Assuming $P\ne NP$, no deterministic polynomial-time algorithm can guarantee a fixed differential ratio strictly above **$1005782429/1010257920$ (99.55699521%)** for symmetric Max-TSP on the three prices $0,101,163$. This also gives a ceiling for unrestricted rational weights. Adding 163 to every off-diagonal price gives the metric instance on $163,264,326$ with identical differential ratios. The decrease from the preceding ceiling of 99.55710815% is $163/144322560$ in the ratio, approximately **0.00011294 percentage points**. Whether a 99% guarantee is possible remains open. [Previous three-price record](../11175373-11225088-three-values/README.md)

## Why coupling the two graphs helps

The new cubic bipartite parity graph has **42 vertices on each side and 126 labelled edges**. Form two copies of the previous 63-contact component, change the coordinate labels in one copy by an invertible linear transformation over $\mathbb F_2^4$, and exchange the right endpoints of two edges bearing the same label, one in each copy. This preserves each vertex's incident label triple. Honest simplex words therefore still have even parity at every hub. The resulting graph is connected, and the exchange changes which odd hubs can be chosen together. [Construction and binary record](../130686684449-131235840000-two-values/README.md) · [Exact edge list](../130686684449-131235840000-two-values/parity_edges.txt)

For each of the 32,768 equally likely 15-bit signed words, mark every odd hub. A pin set is an independent set of these hubs. On two uncoupled copies, summing the maximum pin counts over all words gives $2\cdot439200=878400$; the coordinate permutation just reorders the uniform words. The coupled graph gives **878624**, a gain of 224. Equivalently, summing once over the 2,048 distinct syndromes increases the sum from 54,900 to 54,914. The mean pins per contact rise by $1/18432$, from $1525/7168$ to

$$p=\frac{878624}{32768\cdot126}=\frac{27457}{129024}.$$

Bipartite matching verifies each maximum. The lower bound on the number of pins alone suffices for hardness. [Pin witnesses](../130686684449-131235840000-two-values/pin_witnesses.txt) · [Lean representative certificate](../130686684449-131235840000-two-values/merged_kernel.lean)

## Every-tour bound in NO

Use the signed simplex source, its 16 sign offsets and the previous mixed-port construction. Let $b$ count signed blocks including the offsets, and $h$ the sheets per block. In doubled price units a contact contributes $9\cdot163+7\cdot101$ and a checker contributes $16\cdot101$. The consistency circles use $7/2$ checkers per contact. Each block per sheet therefore has 126 contacts, 441 checkers, and honest budget

$$H=126(9\cdot163+63\cdot101)=986580.$$

For any Hamiltonian tour of reward $W$, apply the two local port-rounding inequalities. If $U$ counts odd hubs after local decoding and $J$ counts disagreeing rails, then $163U+101J\le Hhb-W$. Rounding the contacts at each variable to their majority changes $C$ contact values with $163C\le101J$. A changed contact touches the two adjacent hubs, at most one of which belongs to any independent pin set. If $P$ sums the base pin counts for the resulting assignment across the signed blocks, the independent sets lift to all sheets and $hP\le U+C$. Thus $163hP\le Hhb-W$. [Physical accounting for the two device lists](../85145831-85524480-mixed-ports-three-values/wiring_budget.lean) · [Circle expansion](../87177447-87556096-three-values/README.md)

In a NO instance, the signed source makes the empirical word distribution close to uniform for **every** assignment. For any prescribed positive error tolerance we can arrange $32768P\ge878624b-e$ with $e/b$ sufficiently small, because the pin statistic is bounded by 42. Substitution gives the finite inequality

$$32768W\le32185037728\,hb +163he.$$

The Lean theorem derives this inequality from the physical device observations and incidence inventories, the source moment inequality, the bound on pin damage, and the expansion inequality. [Conditional NO theorem and exact constants](merged_mixed.lean) · [Signed-source reduction](../14520871599-14581760000-two-values/README.md)

## Completeness and separation

The base graph is connected and has an even number of edges. Orient it with even indegree at every vertex by orienting the non-tree edges first, then choosing the tree edges from the leaves towards a root. The root has even indegree since the total indegree is 126. Pull that orientation back along the cover. Inverting the head signal on every contact preserves all hub parities. Alternating rail inversions preserve equality along each rail. The mixed contact consequently exposes one signal port and one rail port in both modes. This even base graph can be oriented directly.

Fix the accuracy before reducing the source input. Uniform repetition makes each variable/sign class sufficiently large for the consistency templates and deterministic gluing. In a YES instance the witnessing assignment satisfies all but a chosen $\epsilon$ fraction of blocks. Each failed block per sheet has at most 84 odd hubs. Coherent paths can be joined into a single tour with a further arbitrarily small fractional loss by taking the girth large and the allowed fraction of short checker cycles small. The proof applies to this graph because it is cubic and every coordinate sign is balanced by the 16 offsets. Thus for every $\xi>0$ the parameters can be fixed so that some YES tour earns at least $(H-\xi)hb$. [Completeness, cycle opening and deterministic gluing](../85145831-85524480-mixed-ports-three-values/README.md#completeness-and-the-ceiling)

For any fixed guarantee $\alpha$ above the ratio below, the reduced instances have nonnegative minimum tour reward, so the algorithm earns at least $\alpha(H-\xi)hb$ in YES. Choose $\xi$ and the source error small enough that this strictly exceeds the NO bound. Comparing the returned reward against that bound would decide the NP-hard source promise in polynomial time. The limiting ratio is

$$1-\frac{163\cdot878624}{32768\cdot986580}
=1-\frac{27457/129024}{9+63(101/163)}
=\frac{1005782429}{1010257920}.$$

## Reproduction

Run `python3 -B verify_record.py` in this directory with Python 3.10+ and Lean 4.14.0. The `LEAN` environment variable can give the executable path. The runner recomputes the graph and the pins by matching, checks the strict improvement and the 21,616 rational endpoints of the expansion certificate, and enumerates all 5,303 feasible mixed-contact states. It compiles the Lean modules in a fresh temporary directory. A physical test uses all 16 sign offsets on 72,576 cities. It scores four coherent tours and 21 altered or arbitrary tours, checking majority rounding, pin damage and the physical inequality on each. [Combined verification](verify_record.py) · [Physical tour tests](check_physical.py)

The word-by-word theorem constructs an ordinary pin mask for every one of the 32,768 source words. It proves that the selected hubs are odd and independent and that every mask has at most 42 hubs. The ordinary counts sum to 878,624 pins and 1,376,256 odd hubs. Lean checks this statement using only `propext` and `Quot.sound`. The numerical ceiling and the conditional NO theorem use the packed totals directly. The original hash-table enumeration serves as an additional cross-check. [Word-by-word witness theorem](../130686684449-131235840000-two-values/WordWitness.lean) · [Binary verifier and proof scope](../130686684449-131235840000-two-values/README.md#reproduction-and-scope)

The combined build audits 141 named public theorems. Of these, 24 have a transitive native-evaluation dependency, and none uses `sorryAx`. The verifier rejects native evaluation in the word-by-word witness theorem, the packed certificate, the reported ceiling and the conditional NO bound. Constructing the physical templates, relating the tour to the incidence lists and applying the signed-source theorem use written arguments.

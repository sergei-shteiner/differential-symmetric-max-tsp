# A three-price ceiling of 2011564369/2020515840

Assuming $P\ne NP$, symmetric Max-TSP on the three prices $0,101,163$ has no deterministic polynomial-time algorithm with a fixed differential guarantee strictly above **$2011564369/2020515840$ (99.55697101%)**. The [previous ceiling](../1005782429-1010257920-three-values/README.md) on the same prices was $1005782429/1010257920$. The decrease is $163/673505280$ in the ratio, or 0.00002420 percentage points. The bound also applies to general rational weights and to the three metric prices $163,264,326$ obtained by adding 163 to every off-diagonal price.

## Why doubling the graph improves the ceiling

Take two copies of the 126-contact parity graph. Relabel one copy by a linear bijection on the fifteen nonzero 4-bit labels, then exchange the right endpoints of two edges bearing the same label. The new graph is connected, with 84 vertices on each side and 252 edges. Each vertex still has three distinct incident labels whose XOR is zero, as required for an honest simplex word. The 16 sign offsets balance every input bit. [Graph construction](../8494602451-8530329600-two-values/README.md) · [Labelled edge list](../8494602451-8530329600-two-values/parity_edges.txt)

For a signed word, a pin is an odd hub chosen as part of an independent set. Two disjoint copies give $2\cdot878624=1757248$ pins in total over the 32,768 words. Relabelling either copy permutes that uniform distribution. The exchange raises the total to $1757344$, a gain of 96. Over the 2,048 equally likely odd-hub masks the gain is six. The per-contact mean becomes

$$p=\frac{1757344}{32768\cdot252}=\frac{54917}{258048}.$$

Bipartite matching computes the optimal pin count for every mask. The hardness proof only needs the independent sets exhibited by the certificate. The word-by-word Lean theorem shows that, for every word, the selected hubs are odd and independent and their count is at most 84. It also verifies the total of 1,757,344. [Pin witnesses](../8494602451-8530329600-two-values/pin_witnesses.txt) · [Lean word-by-word theorem](../8494602451-8530329600-two-values/CrossWordWitness.lean)

## Every-tour bound in NO

Use the previous mixed contacts and consistency circles. Let $b$ count signed blocks, including the offsets, and $h$ be the number of sheets per block. In doubled reward units each contact has budget $9\cdot163+7\cdot101$, and each checker has budget $16\cdot101$. The circles use $7/2$ checkers per contact. On one sheet the 252 contacts and 882 checkers of a block give budget

$$H=252(9\cdot163+63\cdot101)=1973160.$$

For any tour of doubled reward $W$, local rounding gives $163U+101J\le Hhb-W$, where $U$ counts odd hubs in the decoded local modes and $J$ counts disagreeing rails. Rounding the contacts at each variable to their majority changes $C$ contact values. Circle expansion gives $163C\le101J$. Each contact meets two adjacent hubs, and therefore damages at most one member of an independent pin set. Lifting the pins on each block to all sheets gives $hP\le U+C$, where $P$ sums the base pin counts after majority rounding. Thus $163hP\le Hhb-W$. [Local device accounting](../85145831-85524480-mixed-ports-three-values/wiring_budget.lean) · [Circle expansion](../87177447-87556096-three-values/README.md)

In NO the signed source puts the word distribution within any prescribed positive total variation distance $\eta$ of uniform for every assignment. Since the pin count takes values from 0 to 84, the expectation loss per block is at most $84\eta$. Write the resulting source inequality as $32768P\ge1757344b-e$, with $e/b$ arbitrarily small after choosing the accuracy and, if needed, repeating the source. Substitution bounds every tour by

$$32768W\le64370059808\,hb+163he.$$

Lean derives this inequality for any device and incidence inventories that meet the physical hypotheses, expansion, source and pin-damage bounds. [Finite NO theorem](cross_mixed.lean) · [Signed-source reduction](../14520871599-14581760000-two-values/README.md)

## Completeness and separation

The base graph has an even number of edges. It admits an orientation with even indegree at every vertex. Orient the non-tree edges arbitrarily, then orient the tree edges towards or away from their parents, from the leaves upwards, to make every non-root indegree even. The root's indegree is even because the sum of all indegrees is 252. Lift the orientation to each sheet. Inverting contact signals at their heads changes an even number of incident signals at every hub, preserving parity. Alternating inversions on a rail preserve equality. The mixed contacts and checkers now realize the coherent path modes from the preceding construction.

For an arbitrarily small positive $\xi$, fix the source error, girth and short-checker-cycle tolerance as in the mixed-port tour assembly. The number of odd hubs per unsatisfied block per sheet is at most 168. This fixed constant allows the source error contribution to fall below any prescribed fraction of $H$. The number of cuts needed to join coherent cycles is controlled by the girth and the short-cycle tolerance. Repetition makes the required templates available at every variable. The construction then gives a YES tour of doubled reward at least $(H-\xi)hb$. [Completeness and tour assembly](../85145831-85524480-mixed-ports-three-values/README.md#completeness-and-the-ceiling)

For every fixed $\alpha$ strictly above the quotient below, choose the source tolerance and $\xi$ sufficiently small. Because the minimum tour reward is nonnegative, an $\alpha$-differential algorithm would return a YES reward strictly above the NO threshold. This would distinguish the NP-hard source promise in polynomial time. The limiting quotient is

$$1-\frac{163\cdot1757344}{32768\cdot1973160}
=1-\frac{54917/258048}{9+63(101/163)}
=\frac{2011564369}{2020515840}.$$

## Reproduction and scope

From the repository root use Python 3.10+ and Lean 4.14.0. Set `LEAN` to the compiler path if needed.

```sh
python3 -B upper-bound/2011564369-2020515840-three-values/verify_record.py
```

The runner recomputes the 2,048 matching numbers, checks the expansion on 21,616 rational endpoints and the small-cut bound, and enumerates all 5,303 feasible mixed-contact states. A physical regression uses all 16 sign offsets on 145,152 cities. It checks majority, pin damage and reward accounting on four coherent tours, twenty modified tours and one arbitrary tour. Use `--physical-only` to run that regression on its own. [Combined runner](verify_record.py) · [Physical test](../1005782429-1010257920-three-values/check_physical.py)

The Lean build checks the wordwise independent sets, their total, the conditional physical NO bound, and the arithmetic separation. It rejects native-evaluation dependencies or `sorryAx` in those named results. The signed-source hardness theorem, construction and gluing of physical templates, incidence correspondence for a tour, and YES tour assembly use the written arguments linked above.

# Mixed signal and rail ports give a ceiling of 85145831/85524480

Assuming $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP can guarantee a fixed differential ratio strictly above **$85145831/85524480$ (99.55726244%)** on the three weights $0,101,163$. This also bounds the unrestricted problem. Adding 163 to every edge yields the metric palette $163,264,326$ with identical differential ratios. The previous ceiling on the same three weights was $87177447/87556096$ (99.56753554%). The sub-99% question remains open. [Previous result](../87177447-87556096-three-values/README.md)

The improvement changes the tour itself. Each honest contact exposes one signal port and one rail port in **both** Boolean states. This changes its normalized cost from $12+4r$ to $9+7r$ for $r=101/163$. The pin count, circle expansion and number of checker devices per contact stay the same. The new routing requires a separate proof that its honest paths can be joined at negligible cost.

## The eight-city contact

Use internal edges $04,06,15,17,25,26,34,37,45$. The five edges $04,06,25,26,45$ cost two; the others cost $2r$. Signal ports 0 and 2 can accept up to two exterior incidences each. Rail ports 1 and 3 have a single exterior edge each. A signal incidence earns one and a rail incidence earns $r$, counting half the physical edge price at each end. The two spanning paths are

$$
 (0,6,2,5,4,3,7,1),\qquad (2,6,0,4,5,1,7,3).
$$

They expose respectively $01$ and $23$. Each has four expensive and three middle-price internal edges. Its score with the exterior halves is $8+6r+1+r=9+7r$.

Consider an arbitrary tour. Its positive internal edges in any one device form a linear forest. Observe the exterior degrees and choose the profile with the fewest incorrect signal parities, breaking ties by the number of incorrect rail parities. Write $e_s,e_r$ for the two error counts and $W_{\rm loc}$ for the observed score. Then

$$W_{\rm loc}+e_s+r e_r\le9+7r\qquad(0\le r\le1).$$

For the fixed decoded profile both sides are affine in $r$. Checking the two endpoints suffices. The exhaustive check allows every internal forest and every degree vector compatible with its remaining capacity; there are 5,303 observations. The Lean kernel checks the forest and port tables and proves the inequality for the full interval. Checkers use the previous all-rail selector with budget $16r$. [Mixed-port certificate](contact_core.lean) · [Independent enumeration](check_contact.py) · [Checker certificate](../1621736621-1628741632-three-values/uniform_selector.lean)

## Changing the port interpretation

Use the signed simplex blocks and the 336-contact cubic bipartite test graph of the preceding hardness construction. Each contact formerly showed the same signed input bit at its two signal hubs, and a pair of rail bits complementary to that signed value. Checkers formerly activated the two ports of one circle. The signs are balanced for every source variable, including repeated edge labels. [Signed source and 336-contact test](../696997416973-699924480000-two-values/README.md) · [Original circle interpretation](../14520871599-14581760000-two-values/README.md)

Invert the interpretation at just one signal end of every contact, with an even number of inversions at each hub. Such choices exist in a connected graph with an even number of edges: orient nontree edges arbitrarily and then process the spanning tree from the leaves to give each processed vertex even indegree. The root also has even indegree by the parity of the total number of edges. Invert at the head of every edge. Some components of the 336-edge graph have odd size in edges. For each component take a two-sheet cover, crossing the sheets on one nontree edge and lifting the other edges straight. The spanning tree connects each individual sheet; the crossed edge connects the sheets. Every new component has twice the original edge count. Each original independent set of odd hubs lifts twice, since adjacent lift vertices project to adjacent base vertices. Repetitions of this fixed cover can be disjoint. The two-sheet cover is needed here only for parity orientation.

On each rail circle invert both ends of alternate rail edges. With $q$ checkers and one contact per seven gaps, its length is $8q/7$, an even integer. Each contact now activates exactly one of its two rails and exactly one of its two signals. Its two logical states use disjoint pairs, so name the active signal and rail of one state ports $0,1$ and those of the other ports $2,3$. Each checker activates one rail on each circle, again with complementary pairs of ports. Give its two pairs the old all-rail selector's $01,23$ names.

Equality of the rail bits is invariant under inverting both ends of an edge. The parity of the three predicted signal bits at a hub is invariant under the chosen even number of inversions. The decoded states of all devices therefore satisfy the existing soundness argument. If $U$ hubs have odd predicted signal parity and $J$ rails disagree, their discrepancies are charged to distinct local incidences. The sum of the budgets exceeds the tour score by at least $U+rJ$. Rounding to a majority for each variable changes $c$ contacts with $(163/101)c\le J$. For every rounded source assignment, if $P$ is its certified number of independent odd hubs in the full replicated instance, $P\le U+c$. One changed contact can touch at most one member of an independent set. [Expansion certificate](../87177447-87556096-three-values/README.md) · [Original pin-damage argument](../3915717511-3932160000-two-values/README.md)

## Pure checker cycles

For a fixed truth value, the selected rails form one alternating matching on each of its two circles. Every contact has one selected rail and every checker has one on each circle. After following the honest paths through checkers, the rails give paths pairing all contacts of that variable, and possibly some cycles containing only checkers. There are two possible contact matchings per variable, one per truth value.

Fix an integer $g$ and a tolerance $\delta>0$. When selecting the circle template, impose the additional requirement that for each truth value at most $\delta q$ checker-only cycles of length at most $g$ occur, measuring length in checker devices. To see that a good template exists, keep the two alternating matchings fixed on the two pre-identification checker sets and identify their $q$ positions by a uniform bijection. In the graph before identifying the positions, a projected checker-only cycle becomes an alternating cycle of fixed rail edges and bijection edges. Start at any upper position by taking its fixed rail edge, leaving its own bijection edge unrevealed. There is at most one way to continue along unused fixed and revealed bijection edges at each step. For a specified simple-cycle length at most $g$, the final lower position must use a previously unrevealed bijection edge to the start. Conditional on the preceding exposure, at least $q-2g$ partners remain, or the proposed simple cycle is already impossible. Summing over starts and lengths gives expected count at most $2gq/(q-2g)$ for $q>2g$. This bound also covers two parallel selected rails. Markov's inequality for the two truth values shows that the extra requirement holds with probability tending to one. The earlier expansion proof gives failure probability tending to zero for the same uniform identification. Thus both properties hold simultaneously at all sufficiently large admissible sizes. At fixed source accuracy the occurrence bound and the chosen repetition factor are fixed; templates can be found by finite exhaustive search as in the previous reduction.

## Gluing without short mixed cycles

Construct a graph on source contact slots by connecting every pair that meets at a signal hub. Its maximum degree is four. In a disjoint graph on the abstract rail contacts include both of each variable's possible pairing matchings. Its maximum degree is two. The two sides have equally many contacts in each class given by a variable and a sign. Join them by a bijection in each class. These auxiliary bijection edges specify where the physical contacts are placed.

For any fixed integer $G$ this can be done deterministically in polynomial time with **no cycle of length at most $G$ using a bijection edge**. The auxiliary graph has maximum degree five throughout. Set $B=\sum_{j=0}^{G}5^j$ and make every nonempty class larger than $3B$ by uniform source repetition. When adding an unmatched left vertex $x$, use an unmatched right vertex $y$ of its class at distance greater than $G$ if available. This creates no short cycle. Otherwise all remaining right vertices of that class are in the radius-$G$ ball around $x$, so at most $B$ remain. More than $2B$ pairs of the class have already been assigned. Choose any remaining $y$. Some assigned pair $c,d$ has **both endpoints** outside the union of the radius-$G$ balls around $x$ and $y$, since distinct matching edges are vertex-disjoint. Remove $cd$ and add $xd,cy$.

A new cycle using just one new edge would require an old path across the chosen distance. A cycle using both would, after deletion of these edges, contain either a path between a near and a remote vertex or both an $x$–$y$ path and a $c$–$d$ path. In the latter case a $c$–$d$ path shorter than $G$ in the old graph without $cd$ would previously have formed a short cycle **containing $cd$ itself**, contrary to the induction hypothesis. Cycles consisting solely of old nonmatching edges are immaterial. This finishes the induction. Balls are found by ordinary breadth-first search. [Constructive gluing and distance checks](gluing.py)

Apply this construction with $G=2g$. For a coherent assignment, pair the active signals within each hub, leaving one unpaired signal at every odd hub. A cycle involving contacts alternates between a variable pairing and a signal-hub pairing. If it visits $k$ contacts, it lifts to a cycle of length $2k$ in the auxiliary graph by inserting a bijection edge at each contact. The contacts are distinct because each honest contact is a single spanning path. Even when the same pair of contacts is matched on both sides, its lift is a four-cycle. Thus each mixed cycle visits more than $g$ contacts, for every assignment, simultaneously.

## Completeness and the ceiling

Let $M=336hb$ be the number of contacts on $b$ signed blocks and $h$ replicated sheets, including the two-sheet lift. There are $Q=7M/2$ checker devices. Satisfied blocks have even signal parity everywhere. On a coherent assignment with a fraction $\epsilon$ of failed blocks, the number of unpaired signal ends is at most $224h\epsilon b$ since each copy of the base block has 224 hubs. The honest spanning paths and the chosen exterior edges now form paths and cycles on all cities. There are at most $\delta Q+Q/g$ checker-only cycles and at most $M/g$ mixed cycles. Open each cycle at cost at most two and join the remaining paths to a Hamiltonian cycle on the complete graph. The loss from unpaired signals and cycle openings is at most

$$224h\epsilon b+2\delta Q+2(Q+M)/g.$$

This can be made smaller than any prescribed positive multiple of $hb$ by choosing fixed $g$ large, then fixed $\delta,\epsilon$ small, and enough repetitions to satisfy the template and gluing bounds.

In normalized units the honest budget per contact, including its checker share, is $9+7r+(7/2)16r=9+63r$. The NO loss per contact approaches at least $6969/32768$ by the signed-word soundness theorem and the independent pin certificate. Nonnegative minimum tour value ensures a differential $\alpha$-algorithm returns at least $\alpha$ times the YES maximum. For every fixed $\alpha$ above the ratio below the source, template and tour-assembly errors can be chosen strictly smaller than the separating margin.

$$
 1-\frac{6969/32768}{9+63(101/163)}
 =\frac{85145831}{85524480}.
$$

The integer checker multiplies the normalized weights by 163 so that a signal half-edge counts as 163. Its per-block, per-sheet budget is $336(9\cdot163+63\cdot101)=2{,}630{,}880$. Dividing every integer edge weight by two gives the stated palette and preserves the differential ratio. Both extremes and the middle price occur in the constructed complete graphs.

## Reproduction and scope

Run from this directory with Python 3.10+ and Lean 4.14.0. The environment variable `LEAN` may point to the compiler executable.

~~~sh
python3 -B verify_record.py
~~~

The runner checks the 5,303 physical mixed-contact observations, both honest paths, the parity orientation on the doubled graph, the deterministic matching repair, and a 3,456-city instance with eight assignments and 126 decoded arbitrary or perturbed tours. It recomputes the inherited source graph, pins and circle expansion, and compiles the Lean modules. Lean derives the physical loss inequality from a list of feasible contact and checker observations. It checks all eight possible selections of a hub triangle's edges, both endpoint predictions on a rail, and their contributions to the sum. Its conditional NO theorem takes the identification of the same incidences in the wiring and device lists, the score identity, the source, pin-damage and expansion hypotheses. [Wiring and summed NO bound](wiring_budget.lean) The auxiliary graph construction, probabilistic template selection, completeness argument and complexity conclusion are written proofs. The circle matrices use exact rational calculations in Python. [Runner](verify_record.py) · [Physical graph checks](check_wiring.py) · [Conditional arithmetic](mixed_bound.lean)

The combined run audited 97 explicitly named public theorems in 15 Lean modules. Of these, 24 depend transitively on native evaluation. None depended on `sorryAx`. The verifier rejects a native dependency in the mixed contact's endpoint inequalities and honest paths, and in the hub, rail and summed physical reward bounds. The numerical NO theorem uses the native calculation of the 336-edge graph's pin moment. [Axiom checks](../362447675-364019712-three-values/verify_record.py) · [Pin moment](../696997416973-699924480000-two-values/doubled_graph.lean)

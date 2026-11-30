# A cycle requirement for a large variable selector

Consider one physical selector with $d$ distinct observed signal ports. Its two honest port profiles are complementary $0/1$ words of length $d$. Each selected external incidence receives unit reward credit at this device. Let $H$ be its local ceiling. Require an honest internal linear forest attaining $H$ for each profile. For every internal linear forest and every compatible $0/1$ signal demand, require its internal reward plus signal credits plus the Hamming distance to the nearer profile to be at most $H$. This is weaker than demanding the certificate for external degrees two as well. Internal edges have arbitrary nonnegative weights. Other cities may have slack. The canonical forests need not be connected or span their cities by positive edges.

Let $G$ be the union of the two honest internal forests, taking only edges of positive weight after deleting any internal zero edges. Let $g$ be its girth if it has a cycle. Then
\[
             2H-d\ \ge\ g(d-2).
\]
If $G$ is acyclic, the two honest modes cannot satisfy the rounding certificate for $d>2$. Consequently a selector with $H/d<50/3$, the target budget per occurrence for the half-gap ternary compiler, cannot have $g\ge33$ for $d\ge99$. A large-girth expander obtained as the union of two forests would face the same issue. This statement concerns device-local soundness for all compatible signal states.

## Exchanging alternating trails

Add a private leaf at each signal port. In each honest mode include the new leaf edge exactly when the port's signal is one. The two augmented graphs have degree at most two, and their weights both equal $H$ when each included leaf edge is given unit credit. Every one of the $d$ leaf edges belongs to exactly one mode.

Ignore the common edges and colour the two exclusive edge sets red and blue. At every vertex pair opposite-coloured incident edges until at least one colour is exhausted. The resulting successor links partition the exclusive edges into alternating trails and alternating closed trails. Each trail contains at most two signal edges because a signal leaf has degree one. Exchange all edge colours on any chosen subset of trails. This preserves degree bounds in both configurations. At a vertex the paired incidences swap in opposite-coloured pairs, while all unpaired incidences had one colour, so both new degrees are between the two original degrees.

Choose a subset of trails containing $h$ signal edges with $|h-d/2|\le1$. This is possible because their separate contributions are 0, 1, or 2 and total $d$. The distance of each exchanged profile to its nearer honest profile is $\min(h,d-h)$. Across the two configurations all edge multiplicities and total reward are conserved.

The internal edges now have maximum degree two. Cut each cycle at a minimum-weight edge. None of the leaf edges is on a cycle, so the profiles persist in the resulting valid forests. The local rounding inequality requires the total removed weight to be at least $2\min(h,d-h)\ge d-2$. Each cycle has length at least $g$ and loses at most $1/g$ of its own weight. The total internal weight before cutting is exactly $2H-d$. This proves the inequality. When $G$ is acyclic the cut loses zero.

There is also a lower bound on the weight that must sit on short cycles. Let $E_{<b}$ be the total honest multiplicity-weight on edges that lie on some cycle of $G$ shorter than $b>3$, counting a shared honest edge twice. Disjointness of the cycles within each exchanged configuration gives
\[
 d-2 \le E_{<b}/3 + (2H-d-E_{<b})/b.
\]
Indeed the total weight used by short cycles is at most $E_{<b}$ and all longer cycles lose at most their weight divided by $b$. For example $H\le16d$ and $b=64$ force $E_{<64}\ge(33d/64-2)/(1/3-1/64)$.

For the same reason every feedback edge set of $G$ must carry honest multiplicity-weight at least $d-2$: deleting all its used edges from both exchanged modes suffices to obtain forests without changing any signal. This applies without a girth assumption.

## Terminal expansion and treewidth

For any subset $U$ of the physical cities let $h$ be the number of its signal ports. One may use the restriction of the first honest forest on $U$, the restriction of the second on its complement, and reverse these choices to form a second forest. In both cases the appropriate local signal stubs still fit. Both profiles have distance $\min(h,d-h)$ to the nearer prediction. The entire loss over the two forests is exactly the honest multiplicity-weight of the internal edges crossing the cut. Hence *every* cut of the union $G$ has crossing multiplicity-weight at least $2\min(h,d-h)$.

For edge weights at most two this implies $\operatorname{tw}(G)\ge d/12-1$. To see it, take a tree decomposition and a bag $S$ of size at most $\operatorname{tw}(G)+1$ such that each component of $G-S$ holds at most $d/2$ signals. Such a bag is obtained by assigning each signal to a containing bag and taking a weighted centroid of the decomposition tree: the bags of a vertex outside the centroid bag all lie on one side, and adjacent vertices share a bag. If $|S|>2d/3$ the bound is immediate. Otherwise the outside components together hold at least $d/3$ signals and can be grouped to form a union $U$ containing between $d/3$ and $2d/3$. Take any individual component in that interval if present; if none qualifies, accumulate components with fewer than $d/3$ signals until the lower bound is reached. Every cut edge of $U$ touches $S$. A city of $S$ has at most four incidences across the two honest forests and each costs at most two, so the entire cut is worth at most $8|S|$. The necessary terminal expansion gives $8|S|\ge2d/3$. Thus an arbitrarily long assembly along a bounded-treewidth skeleton fails this local soundness condition even if every cell contains small cycles.

The [constructive check](wires_bulk.py) builds the trail exchanges, removes the cheapest cycle edges, and independently computes girth. It tests 512 pairs of forests with arbitrary complementary signal profiles.

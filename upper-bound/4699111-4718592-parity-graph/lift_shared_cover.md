# A parity relaxation for shared path covers

Consider a proposed implementation of the cubic predicate using one device for an arbitrary number of occurrences of each variable. There are disjoint sets of cities for the devices. Each signal port is a distinct city and belongs to one cubic check hub, whose three ports form a unit-reward triangle. Internal edges and hub edges are disjoint. Each device has two spanning honest internal forests. On adding a stub at every active port, its cities all have degree two in each mode. Every port changes its stub state between modes. Internal edges used by the modes have positive reward, and unused edges in the complete graph are nonnegative. These hypotheses permit the two honest forests to have any number of paths. At least three cities are assumed.

The following deterministic algorithm makes a high-reward **Hamiltonian tour of the entire graph**. Its performance depends on an observable cycle packing, and usually on no unsatisfied checks at all.

## A graph on the hubs

Add a separate leaf at each port to represent its stub. Delete edges common to the two augmented modes. Colour the remaining edges by their mode. At every city the counts of the two colours agree, since the two total degrees are equal before the common edges are deleted. Pair incidences of opposite colours arbitrarily. This partitions the exclusive edges into alternating closed trails and open trails with endpoints at the leaves. Unlike a comparison with a general unsaturated local state, there is no third kind of endpoint. The open trails pair all the signal ports. Interchanging colours on any subset of trails maintains degree two at every city in each complementary configuration. Stub use at both ends of a chosen open trail is toggled, including when initially exactly one of its ends was active. Multiple visits to a city on a trail preserve the degree identity.

Make an undirected multigraph $Q$ on the cubic hubs. Each pair of ports is an edge whose ends are the hubs of the two ports, allowing loops. Start with each device in its first mode and compute the vector $s$ of odd hub counts. With an independent switch bit $x_e$ for every paired trail, the syndrome after exchanging trails is exactly
$$
                        s+\partial_Q x\quad\text{over }\mathbb F_2 .
$$
Thus the smallest possible number of unsatisfied hubs in this relaxation is
$$
 B=\#\{K\in\operatorname{components}(Q): |s\cap K|\text{ is odd}\}.
$$
In each component, fix a root and process a spanning tree bottom up, toggling its parent edge at each current odd nonroot vertex. All remaining defects are the $B$ roots. A loop has no effect. The total number of original stubs is even, because summed internal city degrees equal twice the internal edge count, plus the number of stubs. Hence $B$ is even. In particular **when $Q$ is connected all hub checks can be met**, independently of the signs, predicates and consistency of the original instance.

## Completing an actual tour

Delete all stubs. In each cubic hub, pair its active ends if there are two, join any two if there are three, and leave a single unmatched end if its parity is odd. The reconstructed graph spans every city and has degree two except at exactly $B$ ends of degree one. Consequently it consists of $B/2$ path components and $c$ cycle components. Break one minimum-weight edge in each cycle and join the resulting paths in cyclic order in the complete graph. If the only component is already a Hamiltonian cycle, keep it. No component is a singleton. For two components consisting of single edges, the two joins can be distinct. Thus this construction is valid even for small component counts.

In a binary instance on $N$ cities the tour has reward at least
$$
                               N-B/2-c .
$$
Every coherent choice of the honest modes is available among the exchanged configurations, by flipping all trails in the devices whose second mode is requested. Thus if a YES source permits at most $u$ odd hubs under its coherent assignment, its polynomially computable $B$ is at most $u$. A reduction with small YES error cannot derive a gap from the size of $B$ alone unless the source promise is already polynomial-time decidable.

Let $P$ bound the maximum number of vertex-disjoint possible cycles in the union of honest internal edges and hub edges, subject to using at most one edge from each hub across the cycles. Then $c\le P$. For example, if any such cycle avoiding a city set $S$ has length at least $g$, then $P\le |S|+(N-|S|)/g$: if $a$ cycles meet $S$, the others have at most $N-a$ cities available. This count ignores the spurious length-three cycles made of three edges of one hub. Hence $B/2+|S|+(N-|S|)/g<0.01N$ rules out a one-percent all-tours loss from a near-$N$ reference on the specified instances. A substantial density of eligible short cycles or components with odd total charge is a necessary quantitative parameter for this mechanism. Presence of many such cycles alone supplies no lower bound on the cost of the best tour.

## Internal rewards one and two

Suppose all hub edges have reward one and internal rewards are in $\{1,2\}$. If $Q$ is bridgeless, draw the pair bits uniformly among solutions with the fixed optimum residual above. Every pair bit is then fair: adding any cycle through its edge pairs the solutions with that bit zero and one. A loop is its own cycle. Also flip each internally closed alternating trail by an independent fair bit. The expected internal reward of the resulting set is the average, over the two modes, of the sum of their internal rewards. Every port is active with probability $1/2$. If there are $L$ ports then exactly $B$ active ends are left unmatched, so the expected total hub reward is $L/4-B/2$. Write
$$
 H=\tfrac12\sum_{i}(w(F_i^0)+w(F_i^1))+L/4.
$$
After joining paths the reward is at least $H-B/2-2P$ in expectation. This lower bound can be attained deterministically by conditional expectations. The pre-joining reward is affine in the trail bits: every exclusive internal edge and every active-end bit equals a particular bit or its complement, and the number of used hub edges is $(\#\text{active ends}-B)/2$. Gaussian elimination computes its conditional expectation on each affine subspace; keep the better of the two feasible choices. The cycle-cut upper bound $2P$ is independent of those choices. If each honest local budget counts half the number of stubs plus the internal reward and is mode-independent, then $H$ is exactly the sum of these budgets. The same derivation replaces $2P$ by an upper bound on the sum of minimum edge rewards over a collection of eligible disjoint cycles.

## A two-city-per-occurrence construction and its exact defect

Give an occurrence $i$ two ports $p_i,q_i$, one at each end of the associated cubic predicate edge. For each variable with a cyclic order of its occurrences, draw a private ring with alternating edges $p_iq_i$ and $q_ip_{i+1}$. Require at least two occurrences per variable and both signs, as in the sign-balanced source. For either variable value remove every diagonal $p_iq_i$ at a true signed occurrence, so the signed input is read at both ports. Each honest internal state is a spanning forest, and satisfied even subgraphs can be paired at all hubs. This costs exactly $2$ cities per occurrence.

The rings alone can also be used in their entirety, simultaneously at every variable. With $v$ variables this gives $v$ disjoint good cycles regardless of all constraint signs. Breaking and joining them gives at most $v$ missed unit rewards in a real tour. With $D$ mean occurrences per variable, $N=2Dv$ and the additive loss is at most $N/(2D)$. Thus at $D>50$ even a perfect-versus-defective reference $N$ cannot certify a one-percent gap on this very inexpensive layout. The projected pairing graph pairs the two ports of the same occurrence; its components have even baseline syndrome. The ring solution also shows why a soundness proof must rely on more restrictive internal short cycles. The general necessary condition above applies to alternative path covers that permute the paired ends.

## Relation to published maximum linear forest hardness

For a graph $G$ with at least one city, add one isolated city $z$, use reward one exactly on original edges, and complete the graph with reward-zero edges. For at least three total cities, the maximum tour reward *equals* the maximum edge count of an undirected linear forest on $G$. Good edges of any tour form a linear forest since $z$ lies outside them. Conversely, any forest is completed by cyclically joining its paths together with $z$; extra good edges can only increase its reward. The transfer also leaves a maximum-size forest recoverable in polynomial time from an optimal tour.

The explicit published maximum-linear-forest result located for simple graphs is the $1/534$ excluded fraction in Corollary 3.1 of Bai, Bérczi, Csáji et al., itself transferred from binary TSP. The primary PDF has a reversed inequality in the wording of Corollary 3.2; Corollary 3.1 and its proof use hardness for $1-\epsilon$ with $0<\epsilon<1/534$. The isolated-city construction above removes an off-by-one for Hamiltonian positive graphs. Binary rewards are nonnegative, so any differential $\alpha$-algorithm obtains at least the ordinary $\alpha$ guarantee, sufficient for the transfer. This published gap supplies no improvement over the project's $1193221/1198080$. [Bai et al., Section 3](https://eprints.lse.ac.uk/129975/1/1-s2.0-S0195669825001581-main.pdf)

[Finite checker](lift_shared_cover.py) constructs the exchanges in 55 small instances, enumerates the resulting parity solutions, joins their physical components into Hamiltonian tours, and checks the weighted expectation on 24 bridgeless projections.

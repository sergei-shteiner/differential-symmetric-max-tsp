# Conditional three-reward ceiling of 287/288 from a weighted bi-wheel

**Status.** The proof on this page depends on the stated weighted Hybrid gap. The uniform random matching in the published proof of Theorem 5 fails with probability tending to one: an explicit cut of weight 11 can contain 12 contacts on its smaller side. Existence of an alternative sequence of matchings with the parameters of that theorem remains open here. A [separate proof using eight checker sites per interval](transfer_split_medium.md#eight-gap-improvement) establishes the stronger ceiling $7163/7188$, so the conclusion at $287/288$ also follows independently under $P\ne NP$. [Obstruction and probability calculation](direct_contracted_obstruction.md)

Conditional on the weighted source below, for any fixed $\alpha>287/288$, a deterministic polynomial-time differential $\alpha$-approximation for maximum-weight Hamiltonian cycles in undirected complete graphs with weights in $\{0,1,2\}$ implies $P=NP$. Adding two to every edge gives a metric instance with weights in $\{2,3,4\}$.

## Weighted source

The premise needed is the Hybrid gap that would follow from Chlebík and Chlebíková's Theorem 3 and the amplifier asserted in Theorem 5 with $\tau=11$, circle weight $1/2$, matching weight $1$ and uniform ternary right hand side $b=1$. Their instances have $m$ ternary equations of weight 1, $3m$ contact sites, $33m$ circle equalities and $15m$ matched checker pairs. YES admits a consistent assignment violating at most $\epsilon m$ ternary equations. NO forces loss of at least $(1/2-\epsilon)m$ in every assignment. The proof uses $v$ source variables of regular occurrence $2k$, hence $v/m=3/(2k)$, with arbitrarily large admissible $k$ at each fixed accuracy. [Theorems 3, 5, source regularization and Definition 3](https://link.springer.com/article/10.1007/s10878-020-00659-0)

## Graph and local accounts

The $15m$ matched checker pairs use the eight-city selector from the [binary reduction](transfer_rails.md). All nine internal edges have reward 1. The $3m$ contacts each use six cities numbered 0 to 5. Edges $03,05,14$ have reward 1 and $15,24,25$ have reward 2. Edge $34$ is designated as internal with reward zero. All unpriced edges in the complete graph have zero reward.

Form circle edges of reward 1 linking the outgoing rail port of each site to the incoming rail port of the next. The first two ports of every contact are its rail ports. The two pairs of rail ports of a checker are $(0,1)$ and $(2,3)$. For each ternary clause form a triangle of reward 2 on port 2 of its three contacts. Port 3 of each contact has no positive external edge.

Allocate the full reward of an internal edge to its device, and half the reward of a circle or triangle edge to each participating device. Unspecified zero edges add nothing regardless of their endpoints. For every tour the sum of these local scores $S$ is its total reward. There are $18m$ devices, each with a score ceiling of 8, giving $H=144m$.

At a checker, $s_i\in\{0,1\}$ records use of the circle edge at port $i$. At a contact, $s_0,s_1\in\{0,1\}$ record circle-edge usage and $s_2\in\{0,1,2\}$ counts the triangle edges used at port 2. The predicted profiles are the two canonical vectors $p=(1,1,0,0)$ and $(0,0,1,1)$, representing the active pair of ports.

* At a checker, some $p$ satisfies $\tfrac12\sum_{i=0}^3 [p_i\ne s_i]\le 8-S$.
* At a contact, some $p$ satisfies $\tfrac12[p_0\ne s_0]+\tfrac12[p_1\ne s_1]+[p_2\ne s_2\bmod2]\le 8-S$.

The [exhaustive verifier](transfer_weighted.py) and its [Lean version](transfer_weighted.lean) check both statements. Enumerate each subset $F$ of the listed internal edges, including the designated zero edge in the contact. Keep acyclic subsets of maximum degree at most two. A proper subset of the cities of a Hamiltonian cycle cannot contain a cycle of its edges, so every possible internal restriction is considered. Enumerate all listed external demands not exceeding the remaining vertex capacities. The doubled scores are
$$
 2S_{\rm checker}=2|F|+\sum_i s_i,\qquad
 2S_{\rm contact}=2w(F)+s_0+s_1+2s_2.
$$
Taking the smaller doubled discrepancy over the two profiles checks an integer inequality for every state. There are 3,968 feasible checker states and 661 feasible contact states.

## From local accounts to the gap

In a YES assignment the checker paths $0,6,2,5,4,3,7,1$ and $2,6,0,4,5,1,7,3$ have internal reward 7. The active and idle contact paths, respectively $0,3,4,2,5,1$ and $2,4,1,5,0,3$, each have internal reward 7. Every active path gets two circle half-edges of weight $1/2$. Every idle contact in a satisfied equation gets one triangle half-edge of weight 1. Since $b=1$, a satisfied clause has zero or two idle contacts, so join the two idle ports 2 whenever present. Each failing equation has one or three idle contacts. Pair all but one, losing just one unit of local score. The active circles give $v$ cycles. All idle components are paths. Remove one circle edge of reward 1 from each cycle and join the resulting paths into one tour. Additional connectors have nonnegative reward. Hence YES achieves reward at least $144m-v-\epsilon m$.

Decode arbitrary tour profiles separately by the displayed local inequalities. Checker pairs are complementary. Each failed circle equality consumes at least one discrepancy at a port of its edge. In a triangle, the three observed triangle-degree parities sum to an even number. A failed ternary equation predicts an odd number of idle contacts and thus consumes a contact discrepancy in coordinate 2. The [global Lean accounting theorem](transfer_accounting.lean) proves the sum inequality for any wiring whose port lists are a permutation of these device slots, given the local certificates, identical observations at the two rail ends, and even observed triangle parity. The source loss is bounded by $144m-W(T)$ because each consumed port has the correct source weight and is used only once in these charges. In NO, every tour has reward at most $144m-(1/2-\epsilon)m$.

All rewards are nonnegative, so an $\alpha$-differential algorithm returns at least $\alpha$ times the maximum. The inequality $144\alpha>144-1/2$ holds precisely for $\alpha>287/288$. Choose the source error and $v/m$ sufficiently small to distinguish the two promises. The source hardness at these weighted parameters remains an explicit premise. The counterexample to the published random matching proof leaves the local certificates, global assembly and conditional implication above intact.

# A differential guarantee of 5/6 for two weights

On every complete undirected graph with two rational edge weights, a deterministic polynomial-time algorithm returns a Hamiltonian tour of weight at least
$$
m+\frac{5}{6}(M-m)=\frac{5M+m}{6}.
$$
Here $m,M$ are the minimum and maximum tour weights. The endpoint $5/6$ is approximately **83.333333%**. It improves the [previous binary guarantee of $4/5$](../4-5-two-values/algorithm_binary.md) by $1/30$, about 3.333 percentage points. Positive affine normalization gives edge weights zero and one. A constant-weight instance is immediate. The published ordinary guarantees used below are $6/7$ for binary weights and $4/5$ for nonnegative weights. [Berman and Karpinski, Theorem 2](https://eccc.weizmann.ac.il/report/2005/069/download/) · [Dudycz, Marcinkowski, Paluch and Rybicki, Theorem 1](https://arxiv.org/abs/1512.09236)

## A large clique taken from a bipartite vertex cover

Apply Ore closure to the graph of high (weight-one) edges $H$. Adding a missing edge whose endpoints have degree sum at least $n$ preserves the maximum. Reversing the additions lifts *any* closed tour without decreasing its score. Closure can only raise the minimum, so it suffices to prove the guarantee for the closed graph. In the rest of the proof $M,m$ are its extrema. For the minimum binary weight $b$ of a permutation with no fixed points, the existing closure lemma gives $m≤b+1$. [Closure, lifting, and the degree-sequence proof](../4-5-two-values/algorithm_binary.md)

Form the bipartite double cover of the low graph. A low edge $uv$ supplies both $u_Lv_R$ and $v_Lu_R$. Compute a maximum matching and a minimum vertex cover of the same size, for instance by augmenting paths and alternating reachability. Partition the original vertices into $C,B,A$ according as zero, one or two of their copies occur in the cover. Put $c=|C|$, $a=|A|$, $S=V\setminus C$, and $s=|S|$. Every low neighbour of $C$ lies in $A$, since both oriented low edges must be covered. In particular $C$ is a high clique and every $C$–$B$ edge is high. The matching deficiency is $k=n-(2a+|B|)=c-a≥0$.

Complete the low matching to a permutation without fixed points. If $k=0$, it already is one. When $k≥2$, the $k$ unmatched rows may be bijected to the $k$ unmatched columns without using any diagonal. Indeed the allowed complete bipartite graph misses only a matching, so Hall's condition holds. When $k=1$ the unmatched row and column can be joined unless they name the same vertex $v$. In that case replace an existing matched arc $x\to y$ by $x\to v$ and $v\to y$ (both are loopless). This last case uses at most two high arcs; all other cases use at most $k$. It follows that
$$
 m≤b+1≤c-a+2. \tag{1}
$$

## Collecting an additive contribution from the clique

Assign auxiliary weights $g=1$ to high $S$–$S$ edges, $g=1/2$ to high $S$–$C$ edges, and zero to all others. Let $G$ denote the maximum auxiliary tour weight. Every tour has at most $c+g(T)$ high edges. Indeed, if it has $z$ internal clique edges then there are exactly $2c-2z$ crossing incidences by degree two. At most that many crossing edges are high. Counting the high edges and subtracting $g(T)$ gives at most $z+(2c-2z)/2=c$. Thus $G≥M-c$.

Use bounded-edge prepayment with the ordinary $4/5$ algorithm to find an auxiliary tour $T$ of weight at least
$$
 g(T)≥\frac{4G+\min(10,G)}5. \tag{2}
$$
Positive auxiliary prices are at least $1/2$. Some set of at most 20 edges in a maximum auxiliary tour therefore has weight at least $\min(10,G)$: use all positive edges if there are at most 20, otherwise any 20. Enumerate these edges and the neighbouring blocks and ports of each contracted path, solve the nonnegative reduced instances, and take the best expansion. Graphs of order at most 23 may instead be solved exactly. [Bounded-edge contraction and expansion](../4-5-two-values/algorithm_binary.md)

If all edges of $T$ are $g$-positive, the original tour is all-high and optimal. Otherwise keep its positive edges as a spanning linear forest, including isolated vertices. Let $x$ count its $S$–$S$ edges and $y$ its $S$–$C$ edges. Then $g(T)=x+y/2$. An isolated vertex has two free endpoint slots. The number of free slots in $S$ is $2s-2x-y$. As long as two distinct paths have free slots in $S$, join them using an arbitrary edge between those endpoints. Each merge consumes exactly two slots in $S$ and preserves the forest. Once this stops, at most one path can carry any free slot in $S$ and that path has at most two. The number $j$ of new $S$–$S$ edges consequently satisfies $j≥s-x-y/2-1$. Complete the forest in arbitrary cyclic order, reversing paths as needed.

To count the completed tour, give vertices of $C$ a charge $+1/2$ and vertices of $S$ a charge $-1/2$. Subtracting these endpoint charges changes every tour by $c-s$. The residual prices are zero within $C$, the original binary price on crossing edges, and one plus the original price within $S$. They are all nonnegative. The original forest contributes $2x+y$, and the $j$ new edges each contribute at least one. Restoring the common charge gives the first output
$$
 A_1≥c-s+2x+y+j≥c+g(T)-1. \tag{3}
$$

## Removing unsatisfied vertices before inserting the clique

For $s≥3$ let $Q$ be the maximum binary score of a tour on the core $S$. Removing all $C$ vertices from an optimal full tour loses at most $2c$ high edges and yields a core tour after shortcutting, so $M≤Q+2c$. Use the bounded-edge construction again, this time with the binary ordinary $6/7$ algorithm and at most seven high edges of an optimal core tour. Its designated connector weights are themselves binary. The resulting core tour has score
$$
q≥\frac{6Q+\min(7,Q)}7. \tag{4}
$$
Solve core graphs of order at most ten exactly; graphs of core order below three are covered separately below.

Delete every vertex of $A$ having no high incidence in this particular cyclic core order. Let $z$ be the number deleted and let $A'$ be the remaining $a-z$ vertices of $A$. If there are at least three remaining vertices, retain their cyclic order and shortcut the deleted runs. No old high edge is removed. Thus its new binary score $q'$ is at least $q$. Every vertex of $A'$ still has an old high incidence and hence at most one low incidence in this shorter cycle.

A clean gap is a low edge of this shorter cycle with both endpoints in $B=S\setminus A$. The number of clean gaps satisfies
$$
 f≥(s-z)-q'-(a-z)=s-a-q'.
$$
In fact the first difference counts all low gaps and each low gap touching $A'$ uses at least one of its at most $a-z$ low incidences.

When $f>0$ and $c>0$, put one clique vertex into each of $\min(c,f)$ clean gaps; put all surplus clique vertices into one of these runs. Each filled gap has two true high boundary edges since $C$–$B$ edges are high. All the clique–clique edges inside the runs are high. A run of length $j$ replacing a low gap gains $j+1$. The resulting score is $q'+c+\min(c,f)≥\min(q+2c,n-a)$. For $c=0$ retaining the shortened tour meets the same inequality. Reinsert all $z$ deleted vertices as a single consecutive block in any gap. This removes at most one high edge, so the resulting full tour scores at least $\min(q+2c-1,n-a-1)$.

When $f=0$ and $c>0$, the shortened core already has $q'≥s-a$. Insert all of $C$ as a consecutive run into any gap. Its $c-1$ internal edges are high and at most one previous high edge is lost. Reinserting the deleted block loses at most one more, so this full tour scores at least $n-a-3$.

If the shortened core has at most two cities, or the original core had $s≤2$, then $|B|≤2$. In the orders $n>23$ considered here, $a≤c$ implies that $c≥3$. Begin with a cycle of $C$ and insert the at most two $B$ vertices into distinct gaps. The enlarged cycle is all-high. Insert all of $A$ in a single gap, losing at most one high edge, to reach $n-a-1$ or more.

Consequently, when a nontrivial core tour is used, the second output satisfies
$$
 A_2≥\min\{q+2c-1,\ M-a-3\}. \tag{5}
$$
The small-core construction directly satisfies the second term.

## Reaching the endpoint

Return the greater actual score $A$ among the two procedures. In addition to (1), $m≤2c+1$: for $c≥1$ this follows from (1), and for $c=0$ one has $k=a=0$, a low perfect derangement, and hence $m≤1$. Put $\Delta=M-m$.

* If the first term of (5) is a lower bound for $A_2$ and $Q≥7$, (4) and $M≤Q+2c$ imply $7A≥6M+2c≥6M+m-1$. Thus $A≥m+(6/7)\Delta-1/7$. For $\Delta≥6$ this is at least $m+(5/6)\Delta$, since $6/7-5/6=1/42$. If $Q<7$, (4) gives $q=Q$, hence $A≥M-1$ and the same guarantee for $\Delta≥6$.
* Otherwise the second construction gives $A≥M-a-3$. If $G≥10$, (2) and (3) give $5A≥4M+c+5≥4M+m+a+3$ by (1). Adding the inequalities gives $6A≥5M+m$. If $G<10$, (2) returns an exact auxiliary optimum, giving $A≥c+G-1≥M-1$, which again suffices for $\Delta≥6$.

The small-range branch needs neither $G$ nor the unknown extrema as input. Greedily look for six vertex-disjoint quartets on each of which the three opposite-pair sums are not all equal. If six are found, the range is at least six. Otherwise take a maximal such packing, whose union has at most 20 vertices. Off this union the binary prices are sums of vertex charges. Enumerating the tour neighbours of the at most 20 vertices, then completing each feasible path forest outside the union, solves the closed instance exactly. The same [bounded-range proof and enumeration](../4-5-two-values/algorithm_binary.md) also handle equal tour weights. All enumeration sizes above are absolute constants; the construction is deterministic polynomial time. Lift the best tour through the previous Ore additions to return to the original graph.

## Intermediate bounds from the same construction

The changes below all use (1) and the auxiliary forest estimate (3). They concern the full binary class.

| Bound | Treatment of the core path and its clique insertions |
| --- | --- |
| $30/37$ | Make $C$ universal, then restore the original prices, losing at most $2a$. When $c≤s$, averaging this candidate with a separate ordinary binary tour gives $(6M+c)/7-a$. Combining this with (3) using weights $7/37$ and $30/37$ cancels $a$ and the fixed prepayment covers the endpoint constants. For $c>s$ the universal graph admits an all-high tour. |
| $9/11$ | Insert only into original low $B$–$B$ gaps. At most $2a$ low gaps touch $A$, which yields the alternative $M-2a-2$ even without deleting any core vertices. Combining it with two copies of the paid fivefold inequality for (3) gives $11A≥9M+2m$. |
| $67/81$ | As well as preserving the whole core, try deleting all of $A$ and returning it as one block. Write $d$ for the high incidences at $A$ in the core tour and $P=q+2c$. The first candidate scores at least $\min(P,n-2a+d)-2$, the second at least $\min(P-d,n-a)-1$. Taking the better gives at least $\min(P,n-a,(P+n-2a)/2)-2$. Combining the middle term with (3) and an ordinary binary candidate yields $67/81$, up to constants covered by fixed prepayment. |
| $5/6$ | Remove just the vertices of $A$ having no high incidence. Every remaining such vertex obstructs at most one low gap, and the term $M-a-3$ in (5) pays for all of them. The preceding proof includes the endpoint. |

## A stronger guarantee for a checkable subclass

When the computed high clique $C$ occupies at least half the vertices, $c≥|A|+|B|$, another deterministic construction reaches **$9/10$**. It treats all of $B∪C$ as the complement of the auxiliary core and uses the free endpoints at $C$ to avoid every low $B$–$B$ join. Equality in the size condition and isolated vertices of the intermediate forest are included. [Proof and explicit path order](majority-clique.md)

## Verification

Run the following from this directory. The Python checks exercise the closure and cover decomposition, completion of auxiliary forests, insertion through clean gaps before and after the deletions, and comparison with exact optima. The standalone Lean file checks the covering implication for both copies of a low edge, slot accounting and the endpoint inequalities. The input approximation algorithms, the closure and bounded-edge reductions, and the global deterministic polynomial-time construction use the proofs cited above.

```sh
python3 -B check.py
python3 -B check_refined.py
python3 -B check_majority.py
lean --trust=0 BinaryClique.lean
```

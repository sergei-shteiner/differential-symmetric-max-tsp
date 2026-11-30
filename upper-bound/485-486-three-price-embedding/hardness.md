# Hardness with three prescribed, dense price classes

Consider symmetric maximum-weight Hamiltonian tours on complete graphs. Normalize any fixed rational palette to $0<t<1$, with endpoints $0$ and $1$. Write $m$ and $M$ for the minimum and maximum tour score. A differential $\alpha$-algorithm returns a score at least $\alpha M+(1-\alpha)m$.

**Theorem.** Suppose minimizing a symmetric tour with edge lengths in $\{1,2\}$ is NP-hard to approximate within every factor strictly less than $1+g$. For every fixed $\alpha>1-g$ (with $\alpha\le 1$), a deterministic polynomial-time differential $\alpha$-algorithm on the stated three-price graphs implies $P=NP$. This remains true if every input satisfies both promises below.

1. At least $c n^2$ edges have each price, for a constant $c>0$ that may depend on the strict margin $\alpha-(1-g)$.
2. To obtain any graph of the form $p_i+p_j+s b_{ij}$ with real vertex potentials $p_i$, real scale $s$, and binary $b_{ij}$, one must edit at least $c n^2$ edge weights. Alternatively, one must delete at least $c n$ vertices to obtain such a representation on the surviving induced graph.

The same two promises and conclusion hold for the classical **metric palette $\{1,2,3\}$**. The [density-19/3 wheel](wheel19.md) gives the ceiling $485/486$ on genuinely three-priced instances. The earlier [round-three binary hardness result](../2449-2454-wheel/priority.md) gives $2449/2454$. Using just the published binary ratio $535/534$ gives the independent ceiling $533/534$. Neither statement rules out $4/5$. [Karpinski and Schmied, Theorem 6(i) and Corollary 4](https://arxiv.org/pdf/1201.5821).

## Reduction

Start from binary length $\ell_{ij}\in\{1,2\}$ and take reward $w_{ij}=2-\ell_{ij}$. Choose a rational $0<\delta<1/4$ such that $8\delta<\alpha-(1-g)$. For sufficiently large $n$, select four disjoint groups of $k=\lfloor\delta n\rfloor$ cities. Number them $1,2,3,4$. On the six complete bipartite graphs between the groups, in order $12,13,14,23,24,34$, prescribe constant edge weights $(0,0,1,1,t,0)$. All other weights remain binary. Each price appears on at least $k^2$ edges.

Every choice of one city per group yields three opposite-pair sums $0,t,2$. In a binary-potential representation those sums belong to $C+s\{0,1,2\}$, where $C$ is the common sum of the four vertex potentials. Three distinct values in that set must be in arithmetic progression, including for negative $s$. Here their middle term is strictly below one. All $k^4$ such quartets therefore obstruct the representation. Editing one edge can meet at most $k^2$ of these quartets, and deleting one vertex meets at most $k^3$. The stated distance guarantees follow.

All changed edges have both endpoints inside the union of the four groups. A Hamiltonian tour uses at most $4k$ such edges, since its degree sum on these vertices is $8k$. Each individual change has magnitude at most one. Every tour changes by at most $D=4k$, so both extrema change by at most $D$. A differential $\alpha$-algorithm for the three-price instance therefore returns a cyclic order whose original binary reward $A$ satisfies

$$A\ge\alpha M+(1-\alpha)m-2D,\qquad M-A\le (1-\alpha)n+8k.$$

The second inequality uses $M-m\le n$. In original lengths the optimum is $L^*=2n-M\ge n$, and the returned tour has length $L^*+(M-A)$. Its ordinary approximation factor is at most $2-\alpha+8\delta<1+g$. Small inputs below the fixed cutoff are solved by enumeration. This contradicts the binary hardness assumption.

## Metric construction far from binary weights plus vertex potentials

Take the same four groups, choosing $32\delta<\alpha-(1-g)$, and start with metric lengths $1+w_{ij}$, for which long tours correspond to high binary reward. Give all intra-group edges length one. Give edges between different groups lengths $(1,2,2,2,3,1)$ in the same order as above. Give every edge from one of the four groups to the outside length two. Preserve the initial lengths between outside cities.

The four-group pattern is a metric: its two unit edges are disjoint, ruling out a $(1,1,3)$ triangle on three distinct groups. A triangle with two cities in the same group and one in another has lengths $1,d,d$. A triangle with one or two outside cities has two edges of length two, and all outside lengths lie in $\{1,2\}$. This covers every triangle. Its transversal opposite-pair sums, in increasing order, are $2,4,5$. As above, removing all obstructions requires editing at least $k^2$ edges or deleting $k$ cities. Every price occurs on at least $k^2$ edges.

At most $8k$ edges of any tour touch one of the groups, and no changed edge shifts by more than two. Thus $D\le16k$, and the same approximation transfer gives ordinary binary factor $2-\alpha+32\delta<1+g$. The argument works for differential maximum tours on the metric lengths $1+w$. One also obtains hardness for differential minimum tours by starting instead with the original binary lengths $\ell$, applying the same edits, and using the reversed perturbation inequalities.

## An exact embedding for equally spaced prices

There is also a change of weights with zero loss when a binary good-edge graph $G$ has $O(n)$ edges. Such families include the fixed-size gadget construction of [Karpinski and Schmied, §7](https://arxiv.org/pdf/1201.5821). If $|E(G)|\le Cn$, at least half its vertices have degree at most $4C$. Greedily select from this induced subgraph an independent set $S$ of linear size, truncating it so $|S|\le n/2$. Each chosen vertex eliminates at most $\lfloor4C\rfloor+1$ candidates.

With binary reward $w$ equal to the good-edge indicator, let $w'_{ij}=w_{ij}+\mathbf1_S(i)+\mathbf1_S(j)$. Independence excludes value three. Every edge inside $S$ has value two, all except $O(n)$ cross edges have value one, and all except $O(n)$ edges within $V\setminus S$ have value zero. Each of the three classes occupies a positive fraction of all edges, with constants independent of $\alpha$. Every tour uses each vertex twice, so each tour score, including both extrema, increases by exactly $2|S|$. The embedding preserves every tour’s differential quality.

**Metric consequence.** Add one to every lifted edge. The new lengths are $1,2,3$ and form a metric. Indeed, every edge of length three touches $S$, while every edge incident to $S$ has length at least two. Thus a triangle of lengths $(1,1,3)$ is impossible. The uniform shift adds $n$ to each tour.

To force irreducibility on this metric family as well, take four vertices of $S$. Replace their six lengths in order $12,13,14,23,24,34$ by $(1,2,2,2,3,1)$. Their three opposite-pair sums are $2,4,5$ in increasing order, excluding a binary-potential representation. The only new unit edges are the disjoint pairs $12,34$; none of their endpoints has any other unit neighbour. Hence the modified lengths still form a metric. At most three of the six changed edges occur in a tour on $n>4$ vertices; the perturbation is at most six per tour. All three price classes retain positive quadratic density, with constants independent of the approximation margin. The source binary rewards are one precisely on the sparse unit-edge gadget graph, so the hardness transfers to **maximum** metric $(1,2,3)$-TSP in the differential convention.

## Other published comparisons

Hirade and Itoh prove ordinary hardness $817/816$ for symmetric metric $(1,2,3)$-TSP. Its direct transfer using the elementary range bound $B-b\le 2n$ gives differential ceiling $1631/1632$. Karpinski and Schmied’s $337/336$ result is for truncated distances up to four. Section 8 defines $d(x,y)=\min\{4,\operatorname{dist}(x,y)\}$ on a graph that has both unit and double-length edges; the result does not specify a three-element palette. [Hirade and Itoh, Theorem 5.2](https://doi.org/10.4036/iis.2002.63) · [Karpinski and Schmied, §8](https://arxiv.org/pdf/1201.5821).

[Lean lemmas](HardnessLift.lean) prove the potential shift for permutation tours, the four-vertex obstruction over the reals, the four-city metric and its opposite-pair sums, the edit-count arithmetic, the triangle inequality before the four-vertex edit, and the two approximation-transfer inequalities. The graph construction, counting and complexity reduction are given above.

# Lossless subcubic parity checks with three edge rewards

**Theorem.** Given m≥1 Boolean constraints $x_i\oplus x_j=b$, with different endpoints and at most three occurrences per variable, one can build a complete undirected graph on $10m$ cities with rewards in $\{0,1,2\}$. Put $H=11m$. An assignment failing $u$ constraints has a corresponding tour worth exactly $H-u$. From any tour of reward $H-k$ one can recover an assignment failing at most $k$ constraints in polynomial time. Consequently the maximum tour reward is exactly $10m+\mathrm{OPT}_{\rm sat}$. The minimum tour reward is zero. Adding two to every reward gives the metric palette $\{2,3,4\}$ and preserves differential quality.

## The six-city check

Number the cities of each check 0 through 5. Its positive internal edges are 01, 02, 04, 13, 15, 23, 25, 34, 45. Give 02 and 13 weight two and the other seven edges weight one. The left port offers 0 or 2 according to the input bit. The right port offers 1 or 3 according to its bit after XOR with the right-hand side. Thus the honest terminal pairs are 01 and 23. A maximum-weight spanning path with the specified ends scores seven exactly for these two pairs and six for the two inconsistent left-right pairs 03 and 21. These paths may use zero edges.

Let $T\subseteq\{0,1,2,3\}$ be the terminals at which the tour uses a designated external edge. Let $d(T)$ count sides for which both terminals are in $T$. Let $b(T)$ equal one when $T$ is exactly 03 or 21 and zero otherwise. Every internal linear forest $F$ compatible with these terminal incidences satisfies

$$ w(F)+d(T)+b(T)\le7. $$

Indexed by the 4-bit mask for $T$ in order 0 through 15, the exact maximum forest scores are $7,7,7,7,7,6,6,6,7,6,6,6,7,6,6,5$. The [certificate](wires.py) enumerates subsets of the nine positive edges, checks degrees and acyclicity, then tests all compatible outer masks. Isolated vertices are allowed. An arbitrary Hamiltonian tour induces such a forest when restricted to the positive edges inside a check because there are cities outside it.

Lean 4.14 independently checks the local inequality for all 8,192 mask pairs and the four explicit spanning-path witnesses with `native_decide`. The decoding, semidefinite bound and splicing argument below are proved in prose. [Lean certificate](wires.lean)

## Connecting a variable's occurrences

Put the occurrences of each variable in a cyclic list. Introduce one head and one private leaf per occurrence. The head at index $i$ has three unit edges: one to its leaf, one to the zero port of occurrence $i$, and one to the one port of occurrence $i+1$, cyclically. The port labels here are logical bits; the right-hand side controls their physical numbering. All unspecified edges have reward zero, including all edges between leaves.

On a given truth assignment every head for a variable chooses its zero port or every head chooses its next one port. Thus each check sees exactly one edge per side. Connect the prescribed internal spanning path to its two heads and their leaves. The resulting m disjoint paths cover all cities. Join their leaf endpoints cyclically with zero edges. Their total reward is $7m-u+4m$ as claimed.

## Decoding every tour

Let $a$ count heads using both positive port edges and $b$ those using neither. Let $f$ count omitted leaf edges. Every head making both choices omits its leaf edge, hence $a\le f$. Let $W$ be the sum of internal positive rewards on the tour and set $S=7m-W$. Summing the local forest certificate gives $S\ge U+B$, where $U$ counts occurrences using both port edges and $B$ counts checks whose two used ports are an inconsistent left-right pair. The tour uses $2m+a-b$ positive port edges and $2m-f$ leaf edges, so

$$k=H-w(\mathrm{tour})=S+b+f-a\ge U+B+b.$$

For any variable, the graph of possible head-to-occurrence choices is an even cycle, with parallel label choices possible for a single occurrence. If all of its degrees on the tour are one, its matching is one of the two coherent truth modes. Otherwise call the variable dirty. Every dirty variable has at least two nonunit degrees because the degree sum is even. Write $U_0$ for the total number of occurrences touched by no positive port edge. Counting head-to-port edges from each side gives $a-b=U-U_0$. The total number of nonunit degrees on the choice cycles is $a+b+U+U_0=2(U+b)$. At most $U+b$ variables are dirty.

Read off each clean variable's bit. Every failing check on two clean variables already contributes one to $B$. Fix an order of dirty variables and assign each affected check to its last dirty variable. When a variable is reached, each assigned check asks for one definite bit. There are at most three requests, so following the majority violates at most one. The total number of failed checks is bounded by $B+U+b\le k$. A decoder can also mark a variable clean whenever every occurrence has exactly one selected port and sees the same bit; this gives the same two coherent matchings.

The positive graph has maximum degree four. Its complement has minimum degree at least $10m-5\ge 5m$ and admits a Hamiltonian cycle by Dirac's theorem. This establishes the claimed lower endpoint of the reward range.

## What the reduction yields

A promise separating source acceptance fractions $c$ and $s<c$ excludes differential guarantees strictly above $(10+s)/(10+c)$. To move below 99%, the source would need $c-s>0.1+0.01c$.

**Obstruction for every signed binary-parity source.** Every fixed promise with $(10+s)/(10+c)<0.9903$ is already distinguishable in deterministic polynomial time on the source. This applies to equality and inequality constraints in arbitrary proportions. To see this, assign a unit vector $v_i$ to each variable. The contribution of $x_i\oplus x_j=b$ to the standard semidefinite relaxation is $S=(1+\cos\theta)/2$, where $\cos\theta=(-1)^b\langle v_i,v_j\rangle$. Under a uniform random hyperplane, the probability of satisfying this edge is $p=1-\theta/\pi$. [Goemans and Williamson](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

Put $r=9903/10000$. We have $10+p\ge r(10+S)$ for every $\theta\in[0,\pi]$. The difference is $f(\theta)=11-\theta/\pi-r(10.5+\cos\theta/2)$. Both endpoints are positive. Its only interior local minimum is at $\theta_0=\arcsin(2/(r\pi))$. Let $a=0.6981$, $b=0.6983$, $L=3.14159$, $U=3.14160$. The alternating Taylor upper bound for $\sin a$ through degree 9 is less than $2/(rU)$, and the lower bound for $\sin b$ through degree 7 exceeds $2/(rL)$. Thus $a<\theta_0<b$. The upper bound $C=1-a^2/2+a^4/24-a^6/720+a^8/40320$ on $\cos a$ gives $f(\theta_0)\ge11-b/L-r(10.5+C/2)>1/5000$. The three rational inequalities are checked with exact fractions in [the certificate](wires.py).

Let $S^*$ be the optimum normalized SDP value. Summing the edge inequality and comparing the expectation with the best assignment gives $r(10+S^*)\le10+\mathrm{OPT}_{\rm sat}/m$. In YES, $S^*\ge c$. In NO, $S^*\le(10+s)/r-10$. Whenever $(10+s)/(10+c)<r$, these intervals have a fixed positive separation. A deterministic SDP computation to sufficiently small constant additive error distinguishes them. Computing a source assignment or a tour is unnecessary for this barrier. Consequently, unless P=NP, the exact reduction above cannot prove a hardness ceiling below 99.03% via a fixed signed binary-parity gap.

## Universal closure with a fixed matching

The following independent splicing lemma applies whenever honest routing induces some perfect matching of boundary heads in a known bounded-degree graph $A$. It is useful when the free concatenation through leaves is unavailable.

**Lemma.** For every constant $g\ge3$ and degree bound $\Delta$ there is a deterministic polynomial-time construction on every sufficiently large even set of $n$ heads. Given a simple possible-pair graph $A$ of maximum degree at most $\Delta$, it finds a perfect matching $M$ edge-disjoint from $A$ such that every cycle in $A\cup M$ using at least one edge of $M$ has length at least $g$. Thus for every perfect matching $P\subseteq A$ simultaneously, $P\cup M$ has at most $n/g$ cycles.

Choose a ball bound $B=1+\sum_{i=1}^{g-1}(\Delta+1)^i$ in a graph formed by $A$ and a partial matching. Assume $n>5B$. While possible, pick any unmatched $x$ and pair it to an unmatched $y$ outside its radius-$(g-1)$ ball. This cannot create a short cycle. When no such $y$ is available, at most $B$ heads are unmatched. Take a second unmatched $y$. At least $(n-B)/2>2B$ old matching edges exist, so one, $uv$, misses both radius-$(g-1)$ balls about $x,y$. Replace $uv$ by $xu,yv$. A newly created short cycle using just one new edge is impossible by these distance bounds. If it uses both, its old portions either connect $x$ to $v$ and $y$ to $u$, again too far, or connect $x$ to $y$ and $u$ to $v$. In the latter case an old $u$–$v$ path after deletion of $uv$ has length at least $g-1$ by the induction invariant at that matching edge. Two more heads have been matched in either case. Breadth-first searches implement the construction. A physical path replacing an abstract pair is assumed to span its assigned cities, and the matching-switch argument only bounds the resulting number of genuine components. Arbitrary-tour soundness for any use of this lemma must be proved in that encoding.

The [matching test](wires_splice.py) verifies the resulting matching one edge at a time, using a fresh breadth-first search after deleting that edge; it includes every six-vertex simple graph with ten extra isolated heads and several larger graphs at higher girths.

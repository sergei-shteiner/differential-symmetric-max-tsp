# An exact four-port budget with arbitrary canonical linear forests

The checker used in the weighted bi-wheel reduction contributes eight reward units. Within the following local accounting rule, eight is the minimum even with arbitrarily many cities, arbitrary neutral endpoints, and disconnected honest configurations. The proof uses the three internal rewards 0, 1, 2. This closes the size restriction in the [previous path-pair calculation](mask_budget.py).

Label the two rail-port pairs 01 and 23. An exterior edge contributes one half at its occupied port. Assume that each port hosts at most one designated exterior edge. If the observed exterior set is $S$, rounding to a legal pair incurs half its Hamming distance to the nearer of 01 and 23. Two honest internal linear forests, one compatible with each designated pair, have the same reward $K$. Their local reward after adding the two exterior contributions is $H=K+1$. All components and isolated cities may be joined outside at zero reward.

For any internal linear forest $F$, call a port free if its degree in $F$ is below two. Let $t,b$ be the numbers of free top and bottom ports. The local rule that score plus rounding cost is always at most $H$ is exactly

$$w(F)+\min(t,b)\le K.$$

Indeed, if $i,j$ free top and bottom ports are occupied, the sum of their exterior score and their rounding cost is $1+\min(i,j)$. It is largest when all free ports are occupied. This proof concerns the rule that admits every such exterior port set as a possible local environment.

**Claim.** $K\ge7$, and $K=7$ is attainable.

### Reducing all graph sizes to a finite search

Discard edges outside the union of the two honest forests and discard all zero-weight internal edges from both witnesses. Their reward stays $K$, and deleting edges only frees ports. In the top witness $A$, the two top ports are free. Both bottom ports must consequently have degree two in its positive forest. Deleting an edge between the bottom ports would free both while the top ports remain free; that edge must have weight at least two. Thus the four bottom incidences require at least four reward units. The other witness $B$ has the same properties with top and bottom interchanged. Consequently the only integer cases to exclude are $K=4,5,6$.

Keep distinct names for all four ports, even when isolated. Among positive witnesses let $a$ and $b$ be the counts of nonports actually used in $A$ and $B$. Retain all identifications already present between their nonports. Match up the remaining vertices exclusive to $A$ with those exclusive to $B$ until the smaller set is exhausted, identifying each matched pair. An identification never merges two vertices of the same witness. Each witness therefore remains a linear forest with the same port degrees. If edges coincide, retain their larger reward.

Every linear forest in the resulting graph lifts to a linear forest in the old graph: choose a highest-reward original representative of each edge. Splitting a vertex cannot create a cycle or a vertex of degree above two. The four port degrees and the selected total reward are unchanged. Hence the new graph obeys the bound whenever the original graph did. In particular each witness still has weight exactly $K$; an increase would contradict the bound after lifting. Thus coinciding edges in the two projected witnesses must have equal weights.

After interchanging the two modes if necessary, all nonports of $B$ now inject into those of $A$. A positive witness has at most $K$ edges, and at least four of its endpoint incidences are used by the bottom pair in $A$ or by the top pair in $B$. Consequently it uses at most $2K-4$ nonports. At $K\le6$ the projected graph has at most **12 cities**, independently of the original graph size.

### Exhaustive exclusion

The [template generator](forest_profiles.py) writes every possible positive witness as a disjoint union of paths. It enumerates the partition of its edge count into path lengths, all positions of the labelled ports under the degree conditions, and all assignments of rewards one and two with sum $K$. It identifies list order and path reversal. Every unlabelled position denotes a distinct nonport.

The [integer checker](forest_profiles.cpp) tries every compatible injection of the smaller nonport set into the larger. It rejects immediately if an identified edge has inconsistent costs or if an edge of one witness can be added to the other witness as a linear forest of weight above $K$. For every remaining graph it enumerates the linear forests of the union until one violates the displayed inequality.

| $K$ | Templates for one mode | Injections tried | Unions passed to full forest search | Feasible |
|---:|---:|---:|---:|---:|
| 4 | 23 | 1,138 | 14 | 0 |
| 5 | 177 | 259,004 | 1,032 | 0 |
| 6 | 872 | 40,036,640 | 54,347 | 0 |

Run `python3 -B upper-bound/7163-7188-paired-contacts/forest_profiles.py` with Python and a C++17 compiler. The six-city example at the end of [mask_budget.py](mask_budget.py) attains $K=7$ and $H=8$. The conclusion applies to the specified local charge with half-unit port shares. A joint checker and clause test, asymmetric port charges, or globally correlated exterior states can have different accounting.

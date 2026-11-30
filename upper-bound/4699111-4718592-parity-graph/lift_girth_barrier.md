# A one-circle limitation on linear, locally tree-like tripartite sources

Consider any tripartite parity system with $m$ ternary equations, one variable from each of $X,Y,Z$ per equation. Assume two distinct equations share at most one variable, every $X$ variable has degree at least nine, every $Y$ variable has positive even degree, and the bipartite graph on $Y,Z$ with one edge per equation has girth greater than twelve. Place each variable's occurrences on **any** circle. The ordering may depend on the entire instance, including its parity right-hand sides.

There exist local occurrence bits satisfying every clause and having at most $29m/64$ total circle transitions. Thus the best universal lower bound one could prove for $C+J/2$ on this family is at most $29m/128$. This is a limit on arguments deriving a tour shortfall solely by lower-bounding that occurrence potential. It does not provide an upper bound on the actual tour shortfall for a given compiler. In particular, with the usual reward budget at least $24m$, even attaining this potential ceiling would only exclude ratios above $1-29/3072>99\%$. Clause duplication, nonlinear high-codegree lifts, joint tour constraints or other input families fall outside this statement.

## A feasible starting tape

Give every $Y$ and $Z$ variable an independent uniform global bit, constant throughout its circle. Give every $X$ occurrence the unique bit making its equation true. For any list of at most twelve distinct equations, these $X$ target bits are mutually independent uniform bits. The corresponding $YZ$ edges form a forest by the girth assumption. Exposing bits along rooted trees gives a fresh independent child bit, hence a fresh independent edge parity on every such edge. The fixed right-hand sides preserve uniformity.

Consequently the expected initial $J/2$ is $m/4$. In fact there are $m$ adjacent edges across the $X$ circles, each comparing two independent target bits with probability $1/2$ of disagreement.

## Simultaneous pair improvements

Partition each even $Y$ circle into disjoint consecutive pairs. Within a pair the two equations have different $X$ variables by linearity. Call a pair eligible if both of its $X$ positions are isolated bits on their respective circles, with both neighbors opposite. The two $X$ neighborhoods contain six distinct equations; eligibility has probability $1/16$. There are $m/2$ pairs.

Two different pairs conflict if an $X$ position of one is adjacent to an $X$ position of the other. For a particular pair of pairs let $r$ be the number of these adjacencies. Each pair uses distinct $X$ variables, and each $X$ circle has length at least nine; hence $r$ is zero, one or two. The four isolation tests prescribe a disagreement across each of $8-r$ distinct circle edges. The touched neighborhoods involve at most twelve distinct equations, so their bits are jointly uniform. The edges carrying these tests form a forest: at most eight edges have been used, and each $X$ circle has length at least nine. The simultaneous eligibility probability is exactly $2^{-(8-r)}$.

Let $N_r$ count the unordered pairs with $r$ adjacencies for $r=1,2$. All $m$ circle adjacencies connect positions in different pairs; thus $N_1+2N_2=m$. The expected number of conflicts between eligible pairs is $N_1/128+N_2/64=m/128$. From the eligible vertices delete at most one per conflict edge to obtain an independent set. Its expected size is at least $m/32-m/128=3m/128$.

For each retained pair flip both its $Y$ occurrence bits and both selected $X$ bits. Every involved equation has two bits changed and remains satisfied. The nonadjacency condition ensures each selected isolated $X$ flip removes exactly two $X$ transitions. The two consecutive $Y$ flips add at most two $Y$ transitions in total per pair; adjoining flipped pairs can only save more. Each retained pair lowers $J/2$ by at least one. The expected final potential is at most $m/4-3m/128=29m/128$. Some fixed tape achieves this bound.

The [finite check](lift_girth_barrier.py) verifies the joint isolation probabilities for every relative position of the four centers on their circles, including overlapping neighborhoods. The forest and expectation proof above holds for every permitted instance size.

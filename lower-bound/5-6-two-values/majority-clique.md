# Nine-tenths when the uncovered high clique occupies at least half the input

Use the binary closed graph and double-cover partition $C,B,A$ of the [five-sixths proof](README.md). Write $c=|C|$, $b=|B|$, $a=|A|$. The known clique $C$ and every $C$–$B$ edge are high. On the additional promise $c≥a+b$, there is a deterministic polynomial-time differential $9/10$ algorithm. The condition concerns the partition computed after closure. It does not merely assume there is some high clique of that cardinality.

Apply the auxiliary construction using $S=A$ and treating $K=C∪B$ as the complement. That is, give a high $A$–$A$ edge auxiliary price one, a high $A$–$K$ edge price one-half, and all other edges zero. Its optimum $G$ is at least $M-|K|$ by the endpoint degree identity; this inequality only uses that all prices in $K$ are at most one. A fixed prepayment of six units yields $g(T)≥(4G+\min(6,G))/5$ by guessing at most 12 positive edges of an auxiliary optimum. As before, if the whole returned tour is positive it is an original optimum. Otherwise retain all its positive edges as a linear forest and join paths at free $A$ endpoints until at most two such slots remain.

Assign the vertex charge $+1/2$ on $K$ and $-1/2$ on $A$. The only negative residual edges are low $B$–$B$ edges. None of these occurred in the initial positive forest or the merges at $A$. Arrange the paths into a tour in which no newly added edge joins two $B$ endpoints. Indeed the forest has used at most $2a$ of the $2c$ endpoint slots at $C$, since every retained edge incident to $C$ has its other end in $A$. Its remaining $C$ slots thus number at least $2c-2a≥2b$, as many as all free $B$ slots.

Here is the cyclic arrangement explicitly. Call a path red if both ends belong to $B$, blue if neither does, and mixed otherwise. A singleton contributes two slots at the same actual vertex. At least as many slots are outside $B$ as inside, hence there are at least as many blue paths as red. If there are red paths, alternate red and blue paths until the red paths run out, then append any remaining blue paths. In this cyclic order there is a blue endpoint at some join; insert all mixed paths there as an oriented run, with each successive connection using an endpoint outside $B$. If there are only blue and mixed paths, orient the mixed paths consistently and concatenate the two lists. If all paths are mixed, orient them consistently in the cycle. This constructs a Hamiltonian tour for $n≥3$, including a single path (which cannot then have two $B$ ends).

Consequently all final residual prices are nonnegative and the accounting in the original forest argument gives
$$
 A≥|K|+g(T)-1=n-a+g(T)-1.
$$
If $G≥6$ it follows that $5A≥4M+n-a+1$. The closure bound $m≤c-a+2=n-2a-b+2$ implies $2a≤n-m+2$. Therefore $10A≥8M+n+m≥9M+m$. If $G<6$, the auxiliary oracle returns $G$ exactly, so $A≥M-1$ and the endpoint follows whenever $M-m≥10$. Use the exact bounded-range method for the at-most-nine-quartet case. All-high inputs and bounded orders can be solved directly.

Run `python3 -B check_majority.py` for direct exhaustive tests of the path-order construction on two-colour endpoint types. The five-sixths record supplies the general forest and closure details.

# A degree-two sparse source with asymptotic Hamming loss one half

For every $r\ge2$ put $k=2^r-1$. There is a deterministic NP-hard robust CSP promise with **exactly two occurrences per Boolean variable**. Every constraint is a signed translate of a balanced pairwise independent binary linear code, and its objective is the Hamming distance to that code. The number $m$ below counts original data tests. For every fixed accuracy the YES loss is at most $\epsilon km$. The NO loss is at least

$$m\left(\frac{k}{2}-\sqrt{\frac{k\ln(k+1)}{2}}-\epsilon k\right).$$

Thus the loss per original data coordinate approaches $1/2$ with increasing fixed arity. The construction has an optional version with every consistency test of arity exactly 14. This is a source hardness result. Its conversion into a more economical tour is the outstanding step.

## The high-arity cost

The simplex code $S_r$ of length $k$ evaluates all linear functionals on the nonzero elements of $\mathbb F_2^r$; it has $k+1$ words. Every pair of coordinate vectors is linearly independent, hence the uniform codeword bits are pairwise independent. Use Chan's signed additive CSP over $S_r$, including its proof that in NO the signed word for every assignment is arbitrarily close to uniform. At fixed arity one may use bounded unweighted occurrence lists as in the [previous source audit](vector_cycle.md). [Chan, Theorem 1.1, Sections 4–5 and Appendix D](https://eccc.weizmann.ac.il/report/2012/110/download/)

For a uniform word $U$, the distance to any one fixed $c\in S_r$ is binomial $(k,1/2)$. For $t>0$,

$$\mathbb E\exp\bigl(t\max_{c\in S_r}(k/2-d(U,c))\bigr)
   \le (k+1)\cosh(t/2)^k\le(k+1)e^{kt^2/8}.$$

Jensen's inequality and minimization over $t$ give $\mathbb E d(U,S_r)\ge k/2-\sqrt{k\ln(k+1)/2}$. In YES the witnesses that satisfy the membership predicate also have zero distance. The total contribution of unsuccessful tests is at most $\epsilon km$. Since a Hamming distance is at most $k$, the stated total-variation soundness gives the NO bound.

An exact finite lower bound uses only Pascal's recurrence. Write $V_j=\sum_{i=0}^j\binom{k}{i}$. No more than $(k+1)V_j$ words have distance at most $j$ from some codeword. Summing the number at distance greater than $j$ over all radii and dividing by $2^k$ gives

$$\mathbb E d(U,S_r)\ge2^{-k}\sum_{j=0}^{k-1}\bigl(2^k-(k+1)V_j\bigr)_+.$$

The [Lean integer certificate](vector_sparse_volume.lean) gives strictly more than $103.85$ at $k=255$, $457.6$ at $k=1023$, and $942.99$ at $k=2047$.

## Splitting each coordinate deterministically

Replace every occurrence $i$ of every original variable by a private pair of Boolean variables $p_i,q_i$ and substitute $p_i\oplus q_i$ in the data test. The data test is now the inverse image of its signed simplex coset under the pairwise XOR map. For any set $A\subseteq\{0,1\}^k$,

$$d\bigl((p,q),\{(p',q'):p'\oplus q'\in A\}\bigr)=d(p\oplus q,A).$$

A disagreeing coordinate costs at least one physical change. Flipping only the second member of each disagreeing pair attains equality. For a balanced linear code $A$, draw a uniform $a\in A$, choose the $p_i$ independently and fairly, and put $q_i=p_i\oplus a_i$. Two coordinates of the same pair are independent because $a_i$ is fair; coordinates of different pairs are independent conditional on $a$. Thus the new data relation is also balanced pairwise independent.

For each original variable with $d$ occurrences add one $2d$-ary test $C_d$ requiring its $d$ pair parities to equal the same bit, with standard Hamming loss. There are exactly $2km$ new Boolean variables. Each belongs to one data and one consistency test. As in the [pair consistency proof](vector_sparse.md), the distance to $C_d$ is exactly the count of minority pair parities. Correct every pair to its variable majority. Each changed occurrence can increase the distance in one data test by at most one, by the Hamming triangle inequality. This proves that the optimum of the degree-two instance equals the optimum of the original simplex-distance CSP, in both directions and for each individual instance. Simultaneously changing both shares of an occurrence leaves all costs invariant: the pair description supplies the stated pairwise-independent predicates, and does not by itself reduce the cost of representing consistency on a tour.

## Fixed 14-bit consistency tests

Repeat all original tests the same sufficiently large fixed number of times. If a variable has $d$ occurrences after repetition, choose a simple six-regular graph on its sites with edge expansion $h\ge26/25>1$. Such graphs exist for all sufficiently large $d$ by Bollobás's Corollary 2, which states the almost-every-graph lower bound $i^*(6)>26/25$. Every $d$ needed here is bounded for fixed $k$ and source tolerance. A deterministic algorithm can enumerate graphs and verify the cut inequalities for the finitely many sizes used. Uniformity can alternatively be obtained by trying increasing common multipliers and enumerating finite graph tuples in parallel until a valid multiplier is found; the needed multiplier and enumeration work are bounded by constants at the prescribed accuracy. [Bollobás, Corollary 2](https://doi.org/10.1016/S0195-6698(88)80014-3)

Each site now sees seven logical wires: six graph edges shared with its neighbours, and its data occurrence. Store every logical wire in a pair of shares, with its projected value equal to their XOR. At the site put $C_7$ on those fourteen bits. Each of the $km$ sites contributes one such check. The global number of logical wires is $4km$, and the number of physical bits is $8km$, each appearing exactly twice. The $m$ data tests have arity $2k$.

For an arbitrary assignment let $y_u$ be a closest common bit at each site. Decompose its local Hamming cost as input mismatches $A$ plus equality-wire incidences $B$. If two site predictions on an edge differ then at least one of that edge's two incidences contributes to $B$. Majority decoding for each original variable therefore changes at most $B/h$ site predictions in total. Relative to the raw data wires, the decoded projected word changes at most $A+B/h\le A+B$ data coordinates. Data loss changes by at most that amount. Conversely an honest global assignment makes all $C_7$ tests exact and preserves the original data score. The optimum still agrees exactly.

For a source of ordinary ternary XOR checks one obtains $3m$ fourteen-bit checks and $m$ six-bit checks, all of fixed arity. This version also gives an ordinary *unit-cost* gap. Each failed $C_7$ has at most three mismatches. Its maximum contribution to $A+B/h$ is $1+2/h\le38/13$ if its data wire disagrees, and at most $3/h\le38/13$ otherwise. Each failed six-XOR contributes one. Consequently NO forces at least $(13/38)(1/2-\epsilon)m$ failed tests among $4m$, i.e. a failed fraction of at least $13/304-o(1)$. YES has failed fraction $o(1)$. This furnishes a deterministic numerical two-occurrence Max-CSP promise even for unit penalties.

The same calculation allows $t$ data occurrences per site and a $q$-regular consistency graph with expansion $h\ge t$. Repeat the source enough times that each variable degree is divisible by $2t$. Each local test is $C_{q+t}$, there are $km/t$ such sites and $(2+q/t)km$ shared physical bits. Rounding a minority site spin changes at most $t$ data wires, so $A+tB/h\le A+B$ still applies. For example, $t=1,q=7$ yields $C_8$ with $9km$ physical wires. A seven-regular bipartite Ramanujan graph exists at every even order; its edge expansion is at least $(7-2\sqrt6)/2>1$. This follows by applying the adjacency spectral gap to the centred indicator of a cut. In $C_8$ both hidden common spins have the same total terminal parity, whereas the two spins of $C_7$ have opposite total parity. Another example is $q=19,t=5$, giving $C_{24}$ and $29km/5$ physical wires, since $(19-2\sqrt{18})/2>5$. [Marcus, Spielman and Srivastava](https://arxiv.org/abs/1505.08010)

## What the tour would have to cost

At $k=1023$ the elementary exponential estimate already gives a mean loss strictly greater than $451.5$, while the stronger exact certificate gives more than $457.6$ per block. For a binary tour compiler with negligible YES loss and $2l\ge\text{decoded CSP loss}$, a budget of at most $22880m$ cities would therefore be sufficient to place the ceiling strictly below 99%, by choosing the fixed source error small enough. This is about $22.37$ cities per original coordinate. In the two-occurrence construction with one high-arity consistency check per original variable, this is about $11.18$ cities per physical input bit. In the fixed $C_7$ version it is about $2.80$ cities per physical bit. These are required budgets for a future compiler; no device family satisfying them is currently proved.

One economical interface assigns one shared city to each bit wire and gives each declared good edge a unique factor owner. If the two factor degrees at the city are $s_A,s_B$ and $z$ bad incidences are used there, then $s_A+s_B=2-z$. The two observed degree parities disagree exactly when $z$ is odd, so the number of wire inconsistencies is bounded by the number of bad incidences there. For a canonical YES cover one factor may request local degree $b$ and the other $2-b$ if their gadgets support those specific requests. A design must handle potential overlap of good-edge ownership at pairs of shared sockets, internal cycles left by the assembly, and the local distance costs. The parity identity only settles the interface.

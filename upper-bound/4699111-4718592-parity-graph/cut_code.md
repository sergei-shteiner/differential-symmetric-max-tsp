# Testing a complete-graph cut code inside one block

For $K_n$ put $k=\binom n2$ and encode local labels $z_v$ by $x_{uv}=z_u\oplus z_v$. This is a subgroup with balanced, pairwise independent coordinates: any two distinct edge differences of uniform independent vertex bits are independent. Its size is $2^{n-1}$, so the distance of a uniformly random input word to the code is $(1/2-o(1))k$. A union bound over the code, using the binomial lower tail for each fixed codeword, suffices. Chan's signed additive CSP gives arbitrarily near-perfect completeness for this fixed predicate and an arbitrarily uniform block-word distribution for every global assignment in NO. Use the unweighting, offset-by-codeword sign balancing and fixed repetitions of the [vector reduction](vector_cycle.md). [Chan's source theorem](https://eccc.weizmann.ac.il/report/2012/110/download/)

## Local occurrence circles

For each original signed input occurrence use the weighted six-city contact and the two-type global consistency circles with four eight-city checker devices per input contact. Their reward budget is $8(4+1)=40$ per input. For each edge $e=uv$ inside a block add two further six-city contacts, one for each of $z_{u,e}$ and $z_{v,e}$. The local contacts for the same $v$ lie on a single bare circle in any fixed order. They have no checker pairs. The three sockets of each edge equation form a triangle of reward-two edges. Interpret idle as one at all three sockets; even parity is exactly $x_e=z_{u,e}\oplus z_{v,e}$. The local contacts add $16$ per edge, for total $H=56km$ on $m$ blocks. [Weighted contact certificate](../7163-7188-paired-contacts/transfer_weighted.md) · [Global terminal expansion](../7163-7188-paired-contacts/wires_typed.md)

Let $a$ denote the block word after rounding the external physical circles to a global assignment. Before rounding, let $C$ count failed triangle parities, and let $J_{\rm loc},J_{\rm ext}$ count transitions on the respective circles. Then $H-W\ge C+J_{\rm loc}/2+J_{\rm ext}/2$, and the external rounding changes at most $J_{\rm ext}/(2\lambda)$ contact inputs, with $\lambda=417/500>5/6$. An input change can alter one edge parity. It follows that the deficits pay the sum over blocks of
\[
 F(a)=\min_z\left[\tfrac56\#\{e=uv:a_e\ne z_{u,e}\oplus z_{v,e}\}
                      +\tfrac12 J_{\rm loc}(z)\right].
\]
In YES choose the common $z_v$ witnessing each good block. A bad block can lose one signal credit per failed edge. Joining idle contact paths via their triangle mates leaves free endpoints and introduces no cycles. Break one unit rail edge on each active local circle and on each original global-variable cycle. This adds at most $n$ per block and $v$ for the $v$ original variables.

For a uniform input $a$ and a *fixed* endpoint profile $z$, its mismatch count is binomial $(k,1/2)$. There are $2k$ local endpoint positions. Their weighted sum over all binary profiles satisfies $\sum_z t^{-J(z)/2}\le2^n(1+t^{-1/2})^{2k}$ for any $t>1$, by choosing starting bits and transitions. Hence
\[
 \Pr[F(a)\le\gamma k]\le
 2^n\left[t^\gamma(1+t^{-5/6})(1+t^{-1/2})^2/2\right]^k.
\]
For $t=(13/6)^6$ and $\gamma=5/48$ the bracket is strictly below one, as checked by taking its 48th power. For fixed sufficiently large $n$ the expected loss per edge approaches at least $5/48$ as $n$ grows, while the completeness cost $n/k$ vanishes. This gives the deterministic ceiling $2683/2688$ in this family.

## An exact finite improvement

In each original block repeat its input word on $D$ copies. All occurrences are counted by the global consistency devices as usual. For each local vertex place all its $D$ successive incidence lists on one long circle. The honest assignment to this block can use the same vertex label on all $D$ copies, so there remain at most $n$ local cycles to break, independent of $D$. For arbitrary labels drop the nonnegative costs of the transitions between copies. This leaves $D$ independent copies of the same relaxed loss $F_{\rm path}(a)$, using only the $d_v-1$ internal transitions of each vertex list. For fixed $n,D$, the sign balancing, occurrence bound, and deterministic source compilation remain valid.

The scaled value $6F_{\rm path}(a)$ is a weighted shortest-word length on $\mathbb F_2^k/C$. Changing a single input edge costs five. A local bit transition between two consecutive places on a vertex list flips the suffix of its incident edges at cost three. The initial bit flips the entire star at no cost, and those stars generate exactly $C$. Conversely any selected suffix choices and starting bits define a valid path word, so the formulation is exact. Modulo the full star one can equivalently use the complementary prefix.

For $K_8$ with each vertex's neighbors in increasing order, eliminate the seven star edges at vertex zero. The remaining 21 syndrome bits are $a_{ij}\oplus a_{0i}\oplus a_{0j}$ for $1\le i<j\le7$. Start with cost zero at syndrome zero, infinite elsewhere. For each generator $(g,w)$ replace the cost array by $d'(s)=\min(d(s),d(s\oplus g)+w)$. No generator needs to be used twice. Across the $2^{21}$ equally likely syndromes, the sum of the resulting integer costs is **41,189,971**. Thus
\[
 \mathbb E F_{\rm path}(a)/k
   =41189971/(6\cdot2^{21}\cdot28)=41189971/352321536.
\]
Using the budget $56$ per input and choosing $D$ large and the source error small gives the deterministic differential ceiling
\[
 19688816045/19730006016=99.7912318\ldots\%.
\]
This is weaker than the [fifteen-input lifted cycle-space ceiling](vector_lift.md). The [exact checker](cut_code.py) computes the $K_8$ table and independently compares direct endpoint-profile optimization with the quotient recurrence for $K_3$ through $K_6$.

## A limit on reordering the local circles

In a connected base block make a vertex for each endpoint bit, so there are $2k$ vertices and $k$ disjoint edge constraints whose signs are $a_e$. Take a spanning tree containing these $k$ disjoint matching edges, completed by $k-1$ of the $2k$ rail equalities. A tree assignment satisfies all its edges. Each of the remaining $k+1$ rail errors is a linear function of $a$, so under a uniform word its probability is at most $1/2$. This gives expected cost at most $(k+1)/4$ irrespective of all the local orders. For $D$ copies whose local vertex lists lie on common circles use the same argument on $2Dk$ endpoint bits. The graph is connected, and each error is still a homogeneous linear function of the *same* word $a$, even when its coordinates repeat. The upper bound becomes $(Dk+1)/4$.

The maximizing tour can actually use these tree profiles: choose all external inputs coherently, every triangle has even parity, and omit rail edges only at transitions (one missing half-unit of canonical credit per transition). Break the remaining homogeneous active circles and concatenate the resulting paths. Their number of cycles is bounded by the original-variable count plus $n$ per block. In the limit of vanishing source error and negligible closure overhead, this particular compiler with budget $56$ per coordinate therefore cannot give a threshold below $1-1/(4\cdot56)=223/224$. Its failure to recover the whole cut distance comes from the cheap independent changes of local endpoint values. A separate [weighted matching barrier](cut_code_matching.md) applies to the idea of removing all local consistency cost and testing the word by one socket per input with arbitrary hidden factor vertices.

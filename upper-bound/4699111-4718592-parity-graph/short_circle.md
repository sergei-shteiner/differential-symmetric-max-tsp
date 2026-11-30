# A three-price hardness ceiling of 1174789/1179648

For every fixed differential guarantee $\alpha>1174789/1179648$ (approximately 99.58810%), a deterministic polynomial-time algorithm for symmetric Max-TSP with exactly the three weights $0,1,2$ would imply $P=NP$. This also holds for the metric palette $2,3,4$.

Use the [fifteen-bit labelled predicate](vector_label.md), with 45 physical contacts per block per sheet. Its signed constraints come from [Chan’s additive CSP theorem](https://eccc.weizmann.ac.il/report/2012/110/download/). The construction below shortens the consistency circles at each individual source variable. It preserves their required expansion for every possible cut.

## Consistency with 22 checker sites per ten contacts

Use the [canonical-cut proof](../7163-7188-paired-contacts/direct_contracted_canonical.md) with successive gaps $4,5,4,5,4$ on each circle. One period has 22 shared checker sites and five marked gaps on each of the two circles, hence ten contacts. For a source variable of degree $d$, repeat this period $d/10$ times and identify the two checker orders by a uniform random bijection. The source unweighting and sign balancing are as in the [tour construction](vector_cycle.md). Repeating its list a fixed multiple of ten ensures that all $d$ are admissible. There are $q=11d/5$ distinct checkers. At each fixed accuracy there are finitely many required degrees, so verifying cuts by exhaustive search produces the requisite graphs deterministically in polynomial time in the source input size.

For clarity, a violating cut must have $J<d/2$ transitions in the underlying circles and $J<T$, where $T$ counts marked gaps touched by a one. Choose a cut maximizing the violation and then minimizing the number $s$ of one-checkers. Complement symmetry gives $s\le q/2$. Each one-checker sees at most one crossing edge since switching a checker with two or more crossings preserves or increases the violation. In each cyclic word mark the one-checkers incident to exactly one transition on an unsubdivided edge. The two resulting sets must be disjoint after identification. If their sizes are $A_1,A_2$ and $A_1/s\ge l$, this has conditional probability at most $(1-l)^{A_2}$. These are the same necessary conditions as in the canonical-cut proof. For $s/q\le1/1000$ the [small-set estimate](../7163-7188-paired-contacts/direct_contracted.md) applies verbatim because every gap has length at least four.

For the remaining sizes write $x=s/q$ and bound $A_1/s$ in an interval $[l,h]$. For each gap of length $b$ the four-state transfer uses $b-2$ ordinary-to-ordinary steps, one ordinary-to-marked step and one marked-to-ordinary step. Multiply the five gap matrices in their stated order. Write $R_1,R_2$ for the two upper bounds on spectral radii, $g=l$ if the tilt $t\ge1$ and $g=h$ otherwise. The log of the first-moment bound per checker, up to a polynomial prefactor, is

$$F(x)=\frac{\log R_1+\log R_2+5\log\ell}{22}
       -x\log(z_1z_2)-xg\log t+x\log x+(1-x)\log(1-x).$$

The term $5\log\ell/22$ uses $d/(2q)=5/22$. The [rational certificate](short_circle_certificate.txt) covers $[1/1000,1/2]\times[0,1]$ by 34 rectangles. The [verifier](short_circle.py) multiplies the matrices exactly, checks positive test vectors and encloses logarithms with a rational series and a tail bound. At all 68 endpoints $F\le-1014/10^7$. Convexity in $x$ gives the bound throughout each rectangle. Summing the estimates over the possible sizes proves that the probability of a violating cut tends to zero. Thus for all sufficiently large admissible $d$ the required cut expansion exists.

## Gap for all tours

With $D$ sheets and $m$ source blocks the total number of cities is $N=8(1+11/5)45Dm=1152Dm$. For any tour let $L$ be its number of missed unit rewards. The selector discrepancy inequality, expansion just proved, and [independent-set argument](vector_label.md) imply $2L\ge D\sum_j |I(a_j)|$ for the words of the single decoded assignment. The mean of $|I|$ on uniform fifteen-bit words is $310976/32768=4859/512$. Each score is at most 15. Thus a NO-instance with signed-word distribution within total variation $\eta$ of uniform has

$$W_{\rm NO}\le \big(1152-4859/1024+15\eta/2\big)Dm.$$

In YES a satisfying assignment for all but an $\epsilon$ fraction of blocks gives a tour earning at least $N-v-45Dm/g'-45\epsilon Dm$, where $v$ is the number of source variables and $g'$ is the girth of the chosen cover. First choose a fixed cover of sufficiently large girth, then sufficiently small fixed source errors and a large fixed repetition factor so $v/(Dm)$ is small. The minimum reward is nonnegative, so an $\alpha$-differential approximation earns at least $\alpha$ times the YES lower bound. At any fixed

$$\alpha>1-\frac{4859}{1024\cdot1152}=\frac{1174789}{1179648}$$

the YES and NO intervals separate strictly. Doubling binary rewards and changing a single zero edge to one incurs at most one extra unit in the NO bound and preserves the growing strict gap. Adding two to every edge then gives the metric palette and adds the same constant to every tour. The [finite NO arithmetic in Lean](short_circle.lean) includes an explicit additive source error. The proof uses no assumption about the existence of an algorithm at the endpoint.

The [Lean decoder](vector_decoder.lean) checks two intermediate quantifiers. First, arbitrary observed incidences with even hub parity and matching rail-end observations obey the global discrepancy budget when the wiring uses each selector port once. Second, a single majority assignment satisfies the loss bound simultaneously for every choice of pinned hubs whose input contacts are disjoint. In this application the inverse images of an independent set give precisely these disjoint contacts. Selecting the pins after decoding therefore introduces no dependence of the assignment on those pins.

Fixing this same cost per occurrence puts a limit on the argument. The [perfect matching bound](vector_label.md) gives at most $1/4$ independent odd vertices per edge in expectation for any cubic bipartite labelled base with linear syndrome. Consequently the lowest ceiling that this independent-set calculation could reach at $128/5$ cities per occurrence is $1-(1/4)/(256/5)=1019/1024$, about 99.512%. Crossing 99% requires changing another part of the reduction.

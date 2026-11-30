# A differential hardness ceiling of 2159/2168

If a deterministic polynomial-time algorithm for symmetric Max-TSP guarantees any fixed differential ratio strictly above $2159/2168$ (about 99.58487085%), then $P=NP$. This holds with two weights, with exactly three weights including the metric palette $\{2,3,4\}$, and in the unrestricted class. The previous ceiling exceeds this one by $7159/426246144$, about 0.001680 percentage points. The status of a 99% guarantee remains open. [Previous ceiling](../1566361-1572864-parity-graph/parity_graph.md)

The construction uses the same 45-edge parity graph. Two changes give the improvement. A shorter consistency circle brings the number of cities per block per sheet from $1152$ to $2295/2$. Its expansion is slightly greater than one, so a contact correction can pay for part of a second odd endpoint. The expansion coefficient below gives a simple fraction for the final ceiling.

## A cut bound for every contact labelling

Let $\delta=247/1012727$ and $\lambda=1+\delta$. For each sufficiently large multiple $d$ of 16, take two cyclic orders on the same $q=35d/16$ checkers. In each order, subdivide marked edges by contacts placed at successive cyclic spacings $4,4,5,4,4,5,4,5$. There are $d$ contacts in total. We show that the two orders can be chosen so that **every cut crosses at least $\lambda$ times the number of contacts on its smaller contact side**. Crossing edges are counted with multiplicity.

Choose the identification of the two orders by a uniform bijection. Among cuts maximizing $\lambda$ times the minority contact count minus the boundary size, pick one minimizing the number $s$ of one-checkers. Complement symmetry gives $s\le q/2$. In a monochromatic gap the contact agrees with its ends, since changing a disagreeing contact saves two crossings at a cost of at most $\lambda<2$. Thus the boundary size is $J$, the combined number of transitions in the two underlying checker words. A one-checker has at most one incident boundary edge. Otherwise flipping it while holding all contact labels fixed preserves or improves the objective and decreases $s$. Let $T$ count the marked gaps in both words touching a one. The minority contact count is at most $\min(T,d/2)$. A violating maximizer therefore has

$$J<\lambda\min(T,d/2),\qquad J<d/2+\delta d/2,\qquad J<T+\delta d/2.$$

The case $s=0$ cannot violate the bound. For $0<s/q\le 1/1000$ let $k$ count the one-runs of both cyclic words combined. Then $J=2k$. Each run of length $h$ touches at most $1+\lfloor h/4\rfloor$ marked gaps, so $T\le k+s/2$. A violation forces $u=k/s<\lambda/[2(2-\lambda)]\le13/25$. For given run counts in the two words, cyclic run enumeration and the factor $1/\binom qs$ for matching the colours give the expectation bound

$$4\,[4(2e/u)^u (s/q)^{1-u}]^s.$$

For $0<u\le13/25$, $(2e/u)^u$ increases. At $x=1/1000$, $4(6/(13/25))^{13/25}x^{12/25}<1$, an integer-power check in the verifier. This gives a summable majorant after including at most $s^2$ choices of run counts. For each fixed $s$ the bound tends to zero as $q$ grows. The probability of any small violating cut tends to zero. [Cyclic run enumeration](../7163-7188-paired-contacts/direct_contracted.md#small-checker-sets)

## Sampling without replacement for the remaining cut sizes

In each word mark the one-checkers incident to an ordinary transition, meaning a crossing of an unsubdivided edge. No one-checker can have two such transitions in its word. The marked one-checkers from the two words must be disjoint after identification. Write $A_1,A_2$ for their counts. Given that the two words match in colour, there is a uniform permutation of their $s$ one-checkers. The conditional probability of disjointness is $\binom{s-A_1}{A_2}/\binom{s}{A_2}$ (zero for impossible counts).

Suppose $A_1/s\in[l,h]$. Take a tilt $0<r\le 1-l$. For $l>0$ put $p=1-r$ and $D(l\Vert p)=l\log(l/p)+(1-l)\log((1-l)/(1-p))$. Then

$$\Pr(\text{disjoint}\mid\text{colour match})\le (s+1)\,e^{sD(l\Vert p)} r^{A_2}.$$

Indeed, if $a=A_1/s\ge p$, exposing draws without replacement gives at most $(1-a)^{A_2}\le r^{A_2}$. For $l\le a\le p$, generate the first set by independent inclusion with probability $p$ and condition on its cardinality $sa$. The unconditioned avoidance probability is $r^{A_2}$. The conditioning event has probability at least $e^{-sD(a\Vert p)}/(s+1)$, by the binomial mode bound at parameter $a$. On $[l,p]$, $D(a\Vert p)\le D(l\Vert p)$. This proves the displayed inequality for integer cardinalities, including endpoints. Rows with $l=0$ use $r=1$ and the trivial bound 1, with entropy term zero.

The [four-state transfer](../7163-7188-paired-contacts/direct_contracted_canonical.md#four-state-transfer-and-finite-certificate) tracks two consecutive checker bits. A step to the next bit $c$ contributes $z^c$, a factor $(\ell\mu)^{-1}$ per transition, and $\mu$ per marked gap touching a one. A one-checker with two ordinary transitions has weight zero. Exactly one ordinary transition at a one-checker gives a factor $t$ in the first circle or $r$ in the second. The violating-cut inequalities give

$$\ell^{d/2-J}\mu^{T-J}(\ell\mu)^{\delta d/2}\ge1\qquad(\ell,\mu\ge1).$$

Write $R_1,R_2$ for upper bounds on the spectral radii of the 35-step products and $a_*=l$ if $t\ge1$, $a_*=h$ otherwise. With $x=s/q$, the expected number of candidate pairs in a rectangle at a fixed $s$ is at most a polynomial in $q$ times $\exp(qF(x))$, where

$$\begin{aligned}
F(x)={}&\frac{\log R_1+\log R_2+8\log\ell+8\delta\log(\ell\mu)}{35}
       -x\log(z_1z_2)-x a_*\log t\\
     &+x\log x+(1-x)\log(1-x)+xD(l\Vert1-r).
\end{aligned}$$

Here $1/\binom qs\le(q+1)x^{qx}(1-x)^{q(1-x)}$ accounts for the initial colour match. The conditional avoidance bound gives the last term and the second-circle tilt. For a period matrix $P$, a positive vector $v$ satisfying $Pv\le Rv$ yields $\operatorname{tr}(P^{q/35})\le4R^{q/35}$. The [certificate](expansion_certificate.txt) supplies both vectors and the tilts for each of 40 rectangles covering $[1/1000,1/2]\times[0,1]$. The [rational checker](verify_expansion.py) bounds the maximum of all 80 endpoint values by $-741/10^9$. Convexity in $x$ extends this to every point of each rectangle. Summing over sizes and rectangles gives failure probability tending to zero. Together with the small-set estimate, this proves existence for every sufficiently large admissible $d$.

## From expansion to a bound for every tour

Use the [signed fifteen-coordinate source and labelled parity test](../4699111-4718592-parity-graph/vector_label.md), the [45-edge graph](../1566361-1572864-parity-graph/parity_edges.txt), and its fixed $h$-sheet lift with arbitrarily large prescribed girth $g$. Each of the $b$ source blocks supplies $45h$ physical contacts. At each fixed accuracy the source has bounded variable occurrence counts. Balance the signs by adding codeword offsets and repeat the block list by a sufficiently large constant multiple of 16. All variable degrees are then admissible. There are finitely many template sizes at this accuracy. Trying the checker bijections and testing every cut takes time bounded by a constant depending on the accuracy. Equivalently, try successive repetition factors until every required template passes. The existence just proved ensures termination. The resulting reduction is deterministic and polynomial in the source size. The binary reward budget equals the integer number of cities $N=Hhb$, where $H=8\cdot45(1+35/16)=2295/2$. [Hard source](https://eccc.weizmann.ac.il/report/2012/110/) · [Unweighting and balancing](../4699111-4718592-parity-graph/vector_cycle.md)

Fix any Hamiltonian tour missing $L$ unit rewards. Round its selectors to local profiles. Let $U$ be the total number of odd local hubs and $C$ the number of rail disagreements. The selector inequality gives $U+C\le2L$. After complementing the labels of each second circle, take one majority value per variable. Let $n$ be the number of contact bits changed from the local profile by this single assignment. Expansion gives $\lambda n\le C$. Let $O$ count odd hubs of the lifted global words, and let $P$ count the inverse images of the certified independent sets inside their odd vertices. Correcting one contact changes parity at most twice, and at most once among the independent pins. Therefore $P\le U+n$ and $O\le U+2n$ even when all locally rounded sheets differ. It follows for this same tour and assignment that

$$(1-\delta)P+\delta O\le U+(1+\delta)n\le U+C\le2L.$$

On a uniform fifteen-bit word the mean number of pinned base vertices is $19509/2048$. The mean number of odd vertices is 15, since each of the 30 hubs tests the parity of three distinct fair bits. Thus the mean base score is $S=(19509+11211\delta)/2048$. The score lies in $[0,30]$. In NO every assignment's signed-word distribution has total variation distance at most $\eta$ from uniform, so every tour has reward at most $(H-S/2+15\eta)hb$. In YES an assignment failing at most an $\epsilon$ fraction of blocks yields a tour of reward at least $Hhb-v-45hb/g-45\epsilon hb$, where $v$ counts source variables. Choosing the girth, source tolerance and repetition factor makes the latter at least $(H-\xi)hb$ for any fixed positive $\xi$. [Selector discrepancy and completeness](../4699111-4718592-parity-graph/vector_cycle.md#one-selector-per-input-occurrence) · [Lifting independent pins](../4699111-4718592-parity-graph/vector_lift.md) · [Pin enumeration](../1566361-1572864-parity-graph/parity_graph.md)

Because the minimum reward is nonnegative, a differential $\alpha$-algorithm earns at least $\alpha(H-\xi)hb$ in YES. For every fixed

$$\alpha>1-\frac{S}{2H}=\frac{2159}{2168},$$

choose $\xi,\eta$ with $\alpha\xi+15\eta<H(\alpha-2159/2168)$. Comparing the returned reward with the NO upper bound decides the NP-hard promise problem. To obtain exactly three prices, double binary rewards and give one formerly zero edge reward one. The NO upper bound gains at most one over the doubled bound, absorbed by the growing strict gap. Adding two to all edge weights gives the metric palette $\{2,3,4\}$ and preserves every tour's differential ratio. [Three-price embedding](../485-486-three-price-embedding/hardness.md)

## Verification scope

Run the following from the repository root with Python 3.10+ and Lean 4.14.0 on the command path.

```sh
python3 -B upper-bound/2159-2168-consistency-circles/verify.py
```

The [Python checker](verify_expansion.py) verifies the 35-step transfers, rational logarithm enclosures, rectangle coverage, and small-set constant. The [Lean file](weighted_transfer.lean) combines the selector incidence bound and the expansion hypothesis for one majority assignment, recomputes both statistics on all 32,768 words of the actual parity graph, and proves the finite NO bound and strict-margin arithmetic. A [second Lean file](source_moments.lean) derives score error bounds for finite word histograms. The probabilistic construction of the circles, the external PCP soundness theorem, and the high-girth YES construction use the written proofs. These parts of the theorem do not yet have an end-to-end Lean formalization.

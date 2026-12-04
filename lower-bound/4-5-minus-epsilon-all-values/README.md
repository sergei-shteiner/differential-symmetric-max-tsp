# Every fixed differential ratio below 4/5 for symmetric Max-TSP

**Transfer theorem.** Given a deterministic polynomial-time ordinary $4/5$ algorithm for nonnegative symmetric Max-TSP, for every fixed rational $0<\rho<4/5$ there is a deterministic polynomial-time algorithm that, on any complete undirected graph with signed rational edge weights, returns a Hamiltonian cycle $T$ satisfying

$$w(T)\ge \rho\max_C w(C)+(1-\rho)\min_C w(C).$$

The targets include 79%, 79.9% and 79.99% for arbitrarily many distinct weights, including exactly three. The strict inequality leaves attainment of the differential $4/5$ endpoint open on unrestricted inputs. More generally, an ordinary guarantee $\alpha$ transfers to every fixed differential $\rho<\alpha$. Conversely, on nonnegative weights an $\alpha$-differential guarantee implies the ordinary $\alpha$ guarantee. Thus the suprema of deterministic polynomial-time guarantees for the two formulations agree. Dudycz, Marcinkowski, Paluch and Rybicki state the ordinary $4/5$ theorem. Two allowed choices in their exchange construction fail on explicit examples with tied optima. These examples concern the proof of the ordinary premise. Amano and Makino give a published differential baseline of $3/4$ for unrestricted weights. [Ordinary theorem](https://doi.org/10.1007/978-3-319-59250-3_15) · [Exchange witnesses and repairs](FourFifthsExchangeAudit.md) · [Differential baseline](https://doi.org/10.1016/j.tcs.2025.115435)

## What is verified in Lean

| Differential guarantee on every signed symmetric rational instance | Ordinary algorithm supplied to the formal proof |
| --- | --- |
| $751/1000$, including this endpoint | The repository supplies the algorithm. Lean verifies the emitted tour, its differential score and a polynomial bound on elementary interpreter transitions from serialized input to binary output, and the exact clock reading at first halt. [Joint theorem](Primitive751FirstHalt.lean) · [Machine model and reproduction](PrimitiveVerification.md) |
| Every fixed rational $0<\rho<7/9$ | Supply an ordinary $7/9$ program with its quality and polynomial cost bounds. [Reduction](DifferentialEndpointReductions.lean) |
| Every fixed rational $0<\rho<4/5$ | Supply an ordinary $4/5$ program with its quality and polynomial cost bounds. [Reduction](DifferentialEndpointReductions.lean) |

For either reduction, the ordinary program receives a finite symmetric matrix of nonnegative integers. The proved conclusion concerns a single run on the original encoded rational input. It returns a permutation of the cities whose cyclic score meets the chosen differential target, with a reported charge polynomial in the encoded input length for that fixed target. The two reductions share the argument below and allow negative weights, ties and any number of distinct weights in the original instance. [The two specializations](DifferentialEndpointReductions.lean)

For a fixed real tolerance, `real_tolerance` first chooses a smaller rational tolerance and proves the real-valued score bound for the same algorithm. The program makes zero ordinary calls in the exact branch and one call on the clipped matrix in the large branch. For every supplied program, one polynomial in the encoded input length bounds the charge reported outside that call. The constants are independent of the supplied program. A running-time interpretation requires an operational justification of these charges and of the ordinary solver’s own accounting. [Polynomial overhead theorem](DifferentialOracleOverhead.lean) · [Ordinary input and cost specification](DifferentialRatioProgram.lean)

## 1. Centering the weights

Fix integers $L\ge4$ and $d=16L^5$. Use the construction below when $n\ge L(4d+2)$. Minimize $\sum_{i<j} w_{ij}x_{ij}$ over the undirected degree equations $\sum_{j\ne i}x_{ij}=2$ with $0\le x_{ij}\le 2/d$. This rational linear program is feasible because $x_{ij}=2/(n-1)$ is feasible. Obtain any optimal primal and dual solutions. Write $p_i$ for the free vertex potentials and $z_{ij}\ge0$ for the upper-bound multipliers. The dual constraint is $p_i+p_j-z_{ij}\le w_{ij}$, and the dual maximizes $2\sum_i p_i-(2/d)\sum_{i<j}z_{ij}$. Set

$$s_{ij}=w_{ij}-p_i-p_j,\qquad h_{ij}=\max(0,s_{ij}),\qquad P_{ij}=x_{ij}/2,\quad P_{ii}=0.$$

Every tour loses the same constant $2\sum_i p_i$ in passing from $w$ to $s$. Complementary slackness has two consequences.

* Every edge with $s_{ij}<0$ has $z_{ij}>0$ and $x_{ij}=2/d$. The graph of these forbidden edges has maximum degree at most $d$.
* If $P_{ij}>0$, dual equality gives $s_{ij}=-z_{ij}\le0$, so $h_{ij}=0$. The symmetric matrix $P$ has row and column sums one and entries at most $1/d$.

Write $H=\max_C h(C)$ and $m_s,M_s$ for the tour extrema under $s$. We have $M_s\le H$. Two different arguments below use the two consequences of complementary slackness.

## 2. A short tour for the clipped weights

Assign each vertex independently and uniformly to one of $L$ ordered layers. For each adjacent pair of layers form a bipartite graph between the earlier layer and the later layer. For an eligible oriented edge $i\to j$, put $r_i=\sum_{k\text{ in the later layer}}P_{ik}$ and $c_j=\sum_{k\text{ in the earlier layer}} P_{kj}$. Give the edge fractional matching weight

$$y_{ij}=\frac{L P_{ij}}{\max(1,Lr_i,Lc_j)}.$$

Each row and column of this submatrix sums to at most one. By integrality of the bipartite matching polytope, take a random matching with these exact edge marginals. Do this for each consecutive layer pair. Every chosen edge has $h$-weight zero. Their union $F$ has indegree and outdegree at most one and strictly increasing layers along directed edges. It is a spanning forest of paths, counting singletons. Each path contains at most $L$ cities, so its number of components $R$ satisfies $R\ge n/L$.

**A vertex usually has its required match.** Fix the layer of $i$ to be some $t<L$, and condition on $j$ being in layer $t+1$ for an edge with $P_{ij}>0$. Under this conditioning,

$$\mathbb E[Lr_i]=1+(L-1)P_{ij}\le1+L/d,
\qquad \operatorname{Var}(Lr_i)\le L\sum_{k\ne i,j}P_{ik}^2\le L/d.$$

The same bounds hold for $Lc_j$ since $P$ is doubly stochastic and has zero diagonal. For either variable $X$, Cauchy–Schwarz gives $\mathbb E(X-1)_+\le L/d+\sqrt{L/d}$. For nonnegative $A,B$ we have $1/\max(1,A,B)\ge1-(A-1)_+-(B-1)_+$. Thus the conditional mean of $y_{ij}$ is at least $LP_{ij}(1-f)$ with

$$f=2\big(L/d+\sqrt{L/d}\big)\le 1/L^2.$$

Now average over the layer of $j$ and sum over all $j$. Given the layer of $i$, if $i$ requires an outgoing match then its probability of missing that match is at most $f$. The incoming direction obeys the same bound.

**Pairwise control without independence of the matchings.** Let $q_i=2-\deg_F(i)$. Write $q_i=B_i+e_i$, where $B_i$ is the indicator of the first or last layer, and $e_i$ counts missing matches in required directions. We have $q_i\le2$, $B_i\le1$ and $\mathbb E e_i\le2f$. For different vertices $B_i,B_j$ are independent even though the degrees need not be. Expanding one factor at a time gives

$$q_iq_j=B_iB_j+e_i q_j+B_i e_j\le B_i B_j+2e_i+2e_j,
\qquad\mathbb E(q_iq_j)\le 4/L^2+8f\le12/L^2.$$

**Join the paths.** Given $F$, choose a uniformly random cyclic order of its paths and independent fair orientations. For vertices $i,j$ in different paths the probability of a joining edge is $q_iq_j/[2(R-1)]$. This follows by exposing adjacency in the cyclic order and the incident endpoint slots. An isolated vertex has two slots. For vertices of one path the connector probability is zero. Here $R\ge3$. Thus the total expected $h$-weight of the constructed tour is at most

$$\frac{12/L^2}{2(n/L-1)}\sum_{i<j}h_{ij}\le \frac{12(n-1)}{4L^2(n/L-1)}H\le\frac6L H.$$

The uniform Hamiltonian cycle uses each edge with probability $2/(n-1)$, proving the middle inequality. The last uses $n\ge2L$. Since $s\le h$ pointwise, $m_s\le 6H/L$. All randomness has served solely to bound the minimum. The algorithm never needs to sample a forest or compute a minimum Hamiltonian cycle in its large-instance branch.

## 3. Recovering a long tour deterministically

Run an ordinary $\alpha$-approximation on the nonnegative weights $h$. If implementing an even-order ordinary routine, the same ratio on odd orders follows by guessing one optimum-tour edge and its two neighboring attachments, contracting that edge and expanding as in the [bounded-edge reduction](../4-5-two-values/algorithm_binary.md). In the output cycle, delete all forbidden edges, of $h$-weight zero, and also the $k=4d+2$ cheapest edges of the original output cycle. Ties may be decided in any fixed order. The union of these cuts leaves $R'\ge k$ paths, including singletons, and retains at least $\alpha(1-k/n)H$ by averaging. Orient each path arbitrarily. Make two paths compatible if *both* the join from the end of the first to the start of the second and the reverse-order join avoid forbidden edges. A path has at most $2d$ incompatible other paths because starts and ends of different paths are distinct within each list. The compatibility graph has minimum degree at least $R'-1-2d\ge R'/2$.

A Hamiltonian cyclic order of these paths can be found in polynomial time. Add the missing edges in order, and start with any cyclic order in the resulting clique. Undo additions in reverse. When a removed edge $ab$ is used, deleting it leaves a spanning path $v_1=a,\ldots,v_{R'}=b$. In the graph before that addition the degree sum was at least $R'$, so there is an $i$ with $bv_i$ and $av_{i+1}$ present. These two edges and the two corresponding segments of the spanning path give a Hamiltonian cycle. Indeed the two index sets are subsets of $\{1,\ldots,R'-1\}$ with sizes $\deg b$ and $\deg a$. This also explains why the reversal procedure is constructive. Join the oriented paths in the resulting order. All retained and added edges obey $s=h\ge0$, so the signed value $A$ of the output satisfies

$$A\ge \alpha(1-k/n)H\ge(\alpha-1/L)H.$$

## 4. Finite parameters and scope

For fixed $0<\rho<\alpha\le1$ choose $L=\max(4,\lceil 7/(\alpha-\rho)\rceil)$, $d=16L^5$ and $N=L(4d+2)$. For $n<N$ solve exactly, for example by Held–Karp dynamic programming. For $n\ge N$ the preceding bounds give

$$\rho M_s+(1-\rho)m_s\le[\rho+6(1-\rho)/L]H\le(\alpha-1/L)H\le A.$$

This also covers $H=0$, negative $m_s$ and equal tour weights. Adding back $2\sum_i p_i$ proves the original differential inequality. For fixed target the cutoff is a constant. Exact rational LP optimization, one ordinary Max-TSP call and the closure repair are polynomial in the input length on the large branch. Equivalently, on large $n$ one may take the largest $L$ with $L(64L^5+2)\le n$, giving additive ratio loss $O(n^{-1/6})$ for a single polynomial algorithm there. The cutoff for a specific near-endpoint guarantee is large and gives no practical performance estimate.

**Why the endpoint needs another argument.** For the fixed $d=16L^5$, take $g\ge3$ groups of $d+2$ vertices, weight zero within a group and one between groups. Give each internal edge $x_{ij}=2/(d+1)$ and each intergroup edge zero. This is optimal, and every internal edge lies strictly between its bounds. Complementary slackness with this primal forces $p_i+p_j=0$ on every internal edge for *every* optimal dual. Each group contains triangles, so all $p_i=0$. A shortest tour uses exactly $g$ intergroup edges by visiting each group contiguously. Alternating the groups in round-robin order gives a longest tour of weight $n=g(d+2)$. Thus $m_s/H=1/(d+2)>0$ for every optimal centering of this example, even with arbitrarily large $n$. This identifies a limitation of the shortest-tour estimate at fixed cap. The binary algorithm already attains the endpoint on this particular family.

**A partial route to the exact endpoint.** The repair loss alone can be paid exactly for every fixed $d$. For $\alpha=4/5$, enumerate the $5k$ heaviest edges of an optimal $h$-tour among guesses of $5k$ edges. The bounded-edge contraction reduction guesses attachments and returns an $h$-tour worth at least $4H/5$ plus one fifth of the guessed edges' weight on the correct guess. The heaviest $5k$ edges weigh at least $5kH/n$. The $k$ cheapest edges of the returned tour cost at most $kH/n$, and all forbidden edges have clipped weight zero. This yields a repaired tour worth at least $4H/5$ under $s$. Solve exactly if $n\le5k+3$. Enumeration is polynomial for fixed $d$. Hence inputs with a certified $m_s\le0$ attain the exact $4/5$ guarantee this way. For general inputs the positive shortest-tour contribution above remains to be paid. [Bounded-edge contraction and expansion](../4-5-two-values/algorithm_binary.md)

## Verification

Use Lean 4.14.0 and a built Mathlib checkout at revision `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`. From the repository root use `primitive` for the unconditional 75.1% instruction bound, `reductions` for the conditional ratio transfers, or `all` for both together with the operational and source checks.

```sh
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --target primitive --mathlib /path/to/mathlib4
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --target reductions --mathlib /path/to/mathlib4
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_751.py --target all --mathlib /path/to/mathlib4
```

For the original manuscript's component checks, run `python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_record.py` from the repository root with the pinned Lean 4.14.0. The Python checks use only the standard library.

* [Capped LP certificates](centering.lean) prove the two edge-sign implications from feasible scaled primal and dual data and zero duality gap, and the degree bound on forbidden edges. [Independent exact flow checks](check_centering.py) construct 100 primal–dual certificates on rational examples including negative, additive and constant prices. They also verify 80,628 tour shifts. The checker uses the equivalent bipartite flow formulation: minimize cost on a simple bipartite $d$-factor on two copies of the vertex set with diagonal edges excluded. For a directed incidence matrix $Y$, take $x_{ij}=(Y_{ij}+Y_{ji})/d$ and $P=x/2$. Equality of the certificate's two objectives is checked exactly.
* [Layer moments](layer_variance.lean) prove the conditional mean and second-moment identities for the actual finite sum over all free layer assignments, the resulting variance bound for capped weights, and an upper bound on the positive part of the overload from these same finite moments. [Endpoint and transfer lemmas](transfer.lean) prove the pairwise endpoint estimate from its marginal inputs, clipping arithmetic and the finite error budget. The last theorem connecting ordinary and differential scores takes the signed minimum and repaired-tour inequalities as hypotheses.
* [Finite layer and tour checks](check_layers.py) enumerate all layer assignments on three small graphs, including a nonuniform stochastic support on seven vertices. The script decomposes the actual fractional matchings into distributions using exact rational arithmetic, verifies the conditional moments, and checks endpoint correlations. It also enumerates 9,308 oriented cyclic joins and carries out 120 constructive forbidden-edge repairs.

The later Lean development joins the centering, short-tour estimate and constructive repair into a program with a proved bound on its reported charge. Its two ratio specializations expose the ordinary solver's guarantee and polynomial cost as hypotheses. The separate $751/1000$ theorem provides its own solver, discharging the algorithmic premises for that target. [Both reduction theorems](DifferentialEndpointReductions.lean) · [Self-contained primitive program and cost bound](Primitive751Verified.lean) · [Earlier Ore exchange proof](../4-5-two-values/algorithm_ore.lean)

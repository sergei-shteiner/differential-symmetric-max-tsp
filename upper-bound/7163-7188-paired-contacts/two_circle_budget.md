# A 101/102 limit for a family of two-circle proofs

There are two costs in the weighted construction: consistency on two circular orders and the local reward needed to round a tour at one site. Combining lower bounds on both gives a limitation on the method. Even if contacts share sites with checkers, the assumptions below only certify differential ceilings **at or above $101/102$**. This is a limit on the proof method. The threshold for the underlying TSP remains open.

## A cut forced by one circular order

Consider $q$ checker labels appearing once on each of two cycles. Their two occurrences represent the same bit after complementing one whole cycle. There are $d$ terminals; each is on a checker or along a subdivided gap of a cycle. Each circle equality has weight one half. Assign all terminals on subdivided gaps to the immediately preceding checker for the purpose of the following cut. Suppose each checker is assigned at most $B$ terminals including those located directly on it. Assume the required expansion is at least $\lambda$ times the number of minority terminals on every cut, where $0<\lambda\le1$.

Partition the first circular order into consecutive blocks of length at most $L$, using $\lceil q/L\rceil$ blocks. Assign each block an independent fair bit and give its checkers' terminals the same bit. Only block boundaries can differ in the first order. The second order has $q$ edges. Each candidate edge has disagreement probability at most one half. On a subdivided gap a disagreement costs exactly one half regardless of the number of subdivisions. Thus the expected weighted cut is at most $(q+\lceil q/L\rceil)/4$.

If block $i$ owns $n_i$ terminals, then $\sum n_i=d$ and $n_i\le BL$. In independent sign notation the imbalance between the two sides has second moment $\sum n_i^2\le BLd$. Cauchy–Schwarz bounds the expected absolute imbalance by $\sqrt{BLd}$. The expansion requirement implies

$$2\lambda(d-\sqrt{BLd})\le q+\lceil q/L\rceil.$$

In an asymptotic family with $d\to\infty$, $q/d$ bounded and $B=o(d)$, take $L\to\infty$ slowly enough that $BL=o(d)$. It follows that $q/d\ge 2\lambda-o(1)$. The estimate holds for arbitrary pairs of circular orders, including deterministic constructions. It uses the cut guarantee for all labelled terminal assignments.

## Reward at a checker with clause ports

Use a separate local device for each checker label. The legal rail profiles are 1100 and 0011, each with two exterior ports. A used rail port contributes reward one half and a mismatch costs one half. Suppose $k$ distinct signal ports are also attached, each with unit exterior credit and unit mismatch penalty. Each signal predicts idle in one of the two checker modes, active in the other. Write $k_A,k_B$ for the numbers of signals demanding one incident triangle edge in the two respective modes; $k_A+k_B=k$. Each honest mode attains the same local budget $H$. Internal rewards are in $\{0,1,2\}$. Soundness must bound local reward plus the smaller weighted discrepancy to the two profiles for every internal linear forest and feasible selection of exterior ports.

With $k=0$, the [arbitrary-size forest calculation](forest_profiles.md) proves $H\ge8$. For $k>0$, consider the honest forest in mode $A$. Each port predicted absent must be saturated internally: otherwise it could receive an additional positive exterior incidence and exceed $H$. Remove one internal edge touching absent ports and occupy exactly the newly freed absent ports. Their total mismatch cost $s$ is at most half the distance between the profiles. For $k=1$, $s\le 3/2=(2+k)/2$ since only one signal exists. For $k\ge2$, $s\le2\le(2+k)/2$. Thus the smaller distance after the change is $s$. The gained exterior reward is also $s$, so the removed edge must weigh at least $2s$.

Summing over internal edges charges one unit per incidence on the two absent rail ports and two units per incidence on each absent signal port. Each has internal degree two. The internal weight is at least $4+4k_B$. Honest exterior weight is $1+k_A$. Swapping modes gives

$$H\ge 5+k+3\max(k_A,k_B)\ge8+k \quad(k\ge1).$$

This bound only uses zero or one exterior edge per signal; permitting two can strengthen it. An ordinary separate one-contact device also has $H\ge1$ from its honest exterior credit. Hence a construction with $q$ checker devices and $d$ signals has total reference reward at least $8q+d$, under this accounting.

## Consequence for the source gap

For $m$ Boolean ternary equations, $d=3m$. With a source violation gap approaching $m/2$, the usual majority decoder and a $\lambda$ terminal cut guarantee certify a tour loss of $\lambda m/2$ in the limit. In detail, if $U$ clauses fail and the circle discrepancy has weight $C$, rounding the terminals gives at most $U+C/\lambda$ violations. This certifies $U+C\ge \lambda(1/2-o(1))m$.

Even with tight completeness and a shortest reward of zero, the largest fraction certified by dividing this loss by the reference reward is therefore at most

$$\frac{\lambda}{2(48\lambda+3)}\le\frac1{102}.$$

The comparison treats the stated source gap and this majority estimate as its only soundness input. In fixed bounded-size gadgets with a sparse positive-edge graph on a growing instance, the complement has minimum degree at least half the number of cities for all sufficiently large instances; by Dirac's theorem a zero-reward tour exists. Different global decoders, concentrated terminal loads, richer device states, or correlated exterior conditions require their own analysis.

## Arbitrary four-regular consistency graphs and port polarities

The same budget limit applies if the equality graph is any four-regular multigraph with half-unit equality weights. For this statement, all sites admit the two opposite restrictions of a common consistent bit after fixed sign changes. Charge a contact in a subdivided edge to one end, preserving its bounded-load assumption. A finite component on fewer than $L$ sites can be one random block. In each larger component choose a rooted spanning tree. Process vertices upwards, removing a completed connected block whenever the unremoved descendants attached to the current vertex number at least $L$, including that vertex. Each such block has at most $1+4(L-1)$ vertices. The final leftover is one additional block if nonempty. In a component of size $s$, at most $s/L$ tree edges go between blocks and at most $s+1$ non-tree edges exist. Summed over large components this gives at most $q+2q/L$ possible interblock edges. The variance calculation above holds with block size $4L$. It again gives $q/d\ge2\lambda-o(1)$.

Now permit each local bit to set any of its four wires high in mode A, with the complementary mask in B. With no signal ports the [one-versus-three enumeration](../4699111-4718592-parity-graph/one_three.md), its zero-versus-four observation and the two-versus-two proof together give $H\ge8$. With $k\ge1$ separate signal ports, let $r$ wires and $k_A$ signals be high in A, and let $k_B=k-k_A$. Every absent port must be internally saturated. Every present signal must use one positive internal edge: otherwise adding a second exterior incidence raises the score above its honest ceiling. Deleting an internal edge frees all absent ports it touches and also allows a second incidence at each present signal it touches. The affected bits flip in either case. Their total weight is at most half the profile distance, since the distance is $2+k$ and an edge touches at most two distinct ports. For $k=1$ its maximum is $1.5$. Thus each endpoint of an internal edge on an absent wire requires internal reward one, and each endpoint on a signal whose observed parity can change requires two.

Summing these incidences and the honest exterior credits gives $H\ge8-1.5r+3k+k_B$ in A and $H\ge2+1.5r+3k+k_A$ in B. Their mean is $5+3.5k\ge8+k$ when $k\ge2$. For $k=1$ choose A as the mode with the signal present. The upper of the two lower bounds is $\max(11-1.5r,6+1.5r)\ge9$ for the five integer options $0\le r\le4$. Hence $H\ge8+k$ in all cases under the stated independent-port certificate. Summing and substituting in the original gap estimate yields the same $101/102$ limit without prescribing either two Hamiltonian orders or a two-versus-two port split.

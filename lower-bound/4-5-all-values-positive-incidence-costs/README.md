# Exact four-fifths from vertex charges on the positive edges

A deterministic polynomial-time algorithm attains the exact differential ratio **4/5** on the following recognizable subclass of symmetric Max-TSP with arbitrary rational edge prices. The class permits arbitrarily many distinct prices, unbounded negative cliques after centering, and arbitrarily large ratios between positive prices. The test compares positive prices with sums of nonnegative vertex charges; edges clipped to zero need only pass an upper-bound test. A second sufficient condition uses just the size of a maximum positive 2-matching.

## Input test

Fix an integer `J≥32`. At order `n` use `d=⌊n/J⌋`. Solve small instances exactly as specified below. In the complete undirected graph solve the minimum degree-two LP with edge bounds `0≤x_e≤2/d`. Subtract an optimal set of dual vertex prices `p_v`, writing `s_uv=w_uv−p_u−p_v` and `h_uv=max(s_uv,0)`. The test can use any computed optimal dual, or a supplied optimal primal-dual pair. Its accepted domain is with respect to that choice. Put

    k = 4d+2,      t = ⌈2n/d⌉,      b = 2t.

These are explicit finite constants or parameters. Solve directly when `n<2J` or `n≤b+k+3`; these orders are bounded for fixed J. For larger orders accept if either of the following tests succeeds.

1. A maximum-cardinality simple 2-matching in the strictly positive graph of `h` has at most `n−k` edges. This is the ordinary polynomial degree-bounded matching problem.
2. There are nonnegative rational vertex charges `q_v,y_v,z_v`. Set `c_uv=q_u+q_v`, `C=2Σq_v`, `L=2Σy_v`, `U=2Σz_v`, and let `D_j` be twice the sum of the j largest charges `q_v`. Require

       c_uv − h_uv ≤ y_u+y_v                     for h_uv > 0,
       h_uv − c_uv ≤ z_u+z_v                     for every edge,
       5L + 4U + 5D_k + D_b ≤ C.

   This is a feasibility test in one polynomial-size rational LP. For each `j=k,b` use a nonnegative threshold `a_j` and auxiliary `e_jv≥max(q_v−a_j,0)`. Substitute `2(j a_j+Σe_jv)` for `D_j`. Minimizing this expression gives exactly `D_j`, attained at the j-th largest charge. Every given witness can also be checked by sorting and scanning edges.

For example, fix any `r<5/4`. Choose a fixed J large enough that `1−4/J>4r/5`. If all positive clipped prices lie in `[a,ra]` for some `a>0`, the result applies at all sufficiently large orders, with exact enumeration at the remaining bounded orders. In the LP take `q_v=a/2`, `y_v=0`, `z_v=(r−1)a/2`. This yields `4n(r−1)+5k+b≤n`, equivalent asymptotically to the strict inequality on J. The full charge test also admits unbounded positive spreads.

## Proof

Complementary slackness implies that the negative graph `D⁻={e:s_e<0}` has maximum degree at most d, as every negative edge saturates its upper bound. The matrix `d x/2` has entries at most one, constant row sum d and support on zero clipped prices. The [weighted rotation bound](../4-5-inverse-square-root-all-values/README.md) supplies a zero-price forest with at most t paths. The algorithm uses its existence. Join those paths. The positive edges of the resulting tour form a forest P of at most t edges, including when P is empty.

Let `H=max_T h(T)`, choose an optimal tour O, and let B be its b heaviest edges (break ties arbitrarily). Suppose P has p nontrivial paths and j≤t edges. Shortcut their j−p internal vertices out of O, destroying at most 2(j−p) original edges. Mark only surviving original edges. On the remaining cities the p pairs of path ends are disjoint. Install each missing pair uv by removing the two outgoing edges of u and v in a current cyclic orientation and joining uv and the two former successors. This 2-opt exchange preserves prior pairs and loses at most two marks. If uv is already present, merely erase its mark if any. New edges stay unmarked. Now expand the installed pairs to the paths of P. At least n−2j original marked edges remain, all disjoint from P as edge sets. The new tour contains their full price and h(P), giving `h(P)≤h(B)` by optimality and nonnegativity. The empty forest satisfies the bound as well. Writing `m_s,M_s` for the signed tour extrema, it follows that `m_s≤h(P)≤h(B)` and `M_s≤H`.

Enumerate the b edges and the neighbouring blocks and ports in their contraction. The correct branch uses the [ordinary fixed-edge reduction](../4-5-two-values/algorithm_binary.md) and returns a tour T containing B with `5h(T)≥4H+h(B)`. In each enumerated branch actually score the repaired tour under s; output the best. Since `d≥n/(2J)` beyond the cutoff, `b≤8J` and the enumeration is polynomial for fixed J. The nonnegative ordinary algorithm used on the contraction is due to [Dudycz, Marcinkowski, Paluch and Rybicki](https://arxiv.org/abs/1512.09236).

If T contains no negative edge it already suffices. Otherwise its strictly positive edges form a linear forest. If their number is at most `n−k`, keep them all. The spanning forest, with singleton cities included, has at least k components. Orient them arbitrarily. Two components are compatible when both directed joins, from the end of one to the start of the other, have nonnegative price. At most `2d` other components are incompatible with any one, since starts are distinct and ends are distinct. With R≥k components the compatibility graph has minimum degree `R−1−2d≥R/2`. Construct a Hamilton cycle by Ore closure, orient the components as chosen and expand. The resulting signed weight is at least `h(T)`. This settles the first test even when the positive prices have arbitrary spread.

In the remaining case keep exactly `n−k` positive edges, retaining all **positive** edges of B. This is possible since `n−k≥b`. Denote the retained forest by F and complete its k components by the same construction. Inside any 2-matching the sum of the lower errors `c_e−h_e` over positive edges is at most L. On any set of tour edges the sum of the upper errors `h_e−c_e` is at most U. For any at most j edges of a single tour, their c-price is at most `D_j`: at most `2j` vertex incidences are counted, at most two at each vertex. Every complete tour has c-price C. Therefore

    h(F) ≥ h(B) + C − c(B) − D_k − L,
    H − h(B) ≤ C − c(B) + U.

In the first inequality, the part of T outside `F∪B` contains at most k edges, and all positive edges of B were retained. The second uses O. Subtract four times the second inequality from five times the first, noting that `c(B)≤D_b`. The LP budget gives `5h(F)≥4H+h(B)≥4M_s+m_s`. This includes the case of zero tour range without division. Adding the common vertex shift `2Σp_v` gives the claimed differential bound in the input prices.

## A family with unbounded negative cliques and price spread

Take `J=128` and an integer `g≥4`. Arrange 256 blocks of `g²` cities around a circle. Split each into g smaller cliques of size g. Thus `n=256g²`, `d=2g²`, `k=8g²+2` and `b=512`. Index the cities from zero. Give city i charge

    q_i = 1 + i/(10n) + 16g·1[i=0].

The price is −1 within a smaller clique. It is zero between different smaller cliques of the same block and between blocks at cyclic distance one or two. All other edges have price `q_i+q_j`, with two perturbations. For each block `j=0,…,127`, match each city to the same within-block index in block `128+j`, and increase these prices by 1/100. Match it also to that index in block `128+(j xor 1)`, and decrease these prices by 1/100. These are disjoint perfect matchings on distant blocks. They affect linearly many positive edges.

For the capped LP, set `x/2=1/d` on all negative edges, assign `(d−g+1)/(d(5g²−g))` on every zero edge, and use zero on all positive edges. The row sum is one and all zero-price slots are strictly interior. Saturating all negative edges gives a primal optimum. The zero support is connected and contains a triangle; the tight equations `p_u+p_v=0` on its edges force **every optimal set of vertex prices to be zero**. Clipping therefore removes exactly the union of the growing negative cliques. Take `y_v=z_v=1/200` for the two price perturbations. For each j, `D_j/2≤11j/10+16g`, and `C/2≥n`. The resulting sufficient budget after multiplying by 200 is

    9n + 1100(8g²+2) + 19200g + 220·512 ≤ 200n.

It holds for every `g≥4`. The positive price spread grows with g, and no choice of vertex potentials can reduce the family to a bounded alphabet. To see the latter, fix a smaller clique, choose an anchor inside it and a city in a distant block. For all other members except the distant city's at most two matched partners, subtract their residual price to the inside anchor from their residual price to the distant city. The difference equals their distinct `q_i` plus a common constant. A residual alphabet of size s supplies at most `s²` differences, so `s²≥g−3`.

Two earlier sufficient conditions can be tested explicitly on this family.

* **Sparse negative support and a bounded zero-path cover.** Consider any normalization whose strict negative graph has fixed maximum degree D. Write `u_i=p_i+1/2`. In a smaller clique containing a positive maximum of u, all but at most `D+1` vertices have strictly negative u, since at most D are joined to the maximizer by a negative residual edge. There are at most `D+1` positive vertices in each such clique. If exactly a of the smaller cliques contain a positive maximum, at least `a(g−D−1)` negative-u vertices can have nonpositive edges only to the at most `a(D+1)` positive-u cities in the entire graph, because every input price is at least −1. A spanning forest of nonpositive edges consequently has at least `a(g−2D−2)` paths by its unused endpoint slots. If a=0, no such edge joins smaller cliques, so at least `256g` paths are necessary. Both possibilities preclude a bounded zero-path cover as `g→∞`. At a cap of any fixed positive density, a bounded negative clique number is likewise impossible for any optimal dual. If that number were at most c, at most `256gc` vertices could have positive u. A city with `u≤0` could then have at most `g−1+256gc` nonpositive neighbours, whereas the fractional degree factor requires at least d of them.
* **Separated cuts.** Suppose some potentials and bipartition give nonpositive internal residual prices and nonnegative crossing residual prices. Two same-part edges, one in each part, must cost at most either pairing of cross edges on their four vertices; the potentials cancel. Two blocks at cyclic distance at least three cannot both be mixed: take one city of each part in each. The two same-part interblock prices are positive, while the two intrablock prices are at most zero. Hence at most three blocks are mixed. For any fixed imbalance bound and sufficiently large g, at least 120 blocks of each colour are pure. Choose a representative per block. In this cyclic string there are two colour-transition edges whose respective endpoints are all at mutual distance at least three across the two edges. Otherwise, fixing a transition leaves a single long constant-colour arc outside its distance-two neighbourhood, contradicting the two colour counts. The same-part pairs between the transitions have positive price while the crossing pairs at the transitions have price zero. This rules out a bounded-imbalance separated cut even after arbitrary vertex potentials. For the unbounded-imbalance version requiring an additive majority side, every set of size at least `n/2` has two cities in each of two distant blocks. The sum of the two intrablock prices is at most zero and a corresponding interblock sum is positive, which contradicts additivity on that side. [Separated-cut theorem](../4-5-all-values-separated-cut/README.md)

## Verification

Run `python3 -B verify_record.py` from this folder with the pinned Lean 4.14.0 executable on PATH or in `LEAN`. The tests check the arbitrary-price inequalities and complete actual spanning path forests to tours. They also check the cyclic example, its LP row sums and the entire family budget. Lean checks the degree-charge sum, the threshold arithmetic, the sparse and dense endpoint comparisons, the closure degree threshold, and the infinite-family budget. The capped-LP support, rotation theorem, external ordinary approximation and graph constructions use the written proofs and cited results. This result proves an exact endpoint on the tested class; the case of general inputs outside the tests remains open.

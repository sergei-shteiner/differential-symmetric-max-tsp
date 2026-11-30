# Deterministic choice of cuts and connectors

Let a spanning undirected cycle cover have minimum cycle length four. Let all edge weights on the complete graph be nonnegative rationals. Partition each cycle into consecutive disjoint sets of four to seven edges. Such a partition exists by taking groups of four and absorbing the remainder in the last group. For a group of size $h$, choose one mark with probability $2-h/4$, and two with probability $h/4-1$. Conditional on the number, choose a uniformly random subset of that size. Groups are independent. Write $R$ for the total number of marks and $q_u$ for the number incident to vertex $u$. Removing all marked edges gives exactly $R$ paths, counting isolated vertices as paths.

Call an unordered pair of distinct vertices distant if they lie on different input cycles, or if their shorter distance measured in edges around the same cycle is greater than 14. Each group has a mark, so an unmarked path has at most 12 edges, from portions of two consecutive groups. Consequently a distant pair always lies in distinct output paths. The threshold 14 is a convenient conservative choice. Assume $R\ge2$ for every state. Two or more groups guarantee this. A single group covers at most seven cities and can be solved by enumeration.

Given the paths, order them uniformly around a cycle and orient them independently with either orientation equally likely. In the resulting spanning tour, the expected weight of connectors joining a specified distant pair $u,v$ is

$$
\frac{w_{uv}q_uq_v}{2(R-1)}.
$$

For $R\ge3$, two paths are adjacent with probability $2/(R-1)$. Each specified pair of endpoint *occurrences* for that adjacency is selected with probability $1/4$. An isolated vertex has two endpoint occurrences. For $R=2$, the two paths contribute two connectors and each endpoint-pair occurrence has expected multiplicity $1/2$, also given by the formula. Nonnegativity allows the remaining connectors to be left out of the lower bound.

It suffices to maximize by conditional expectations the following expression for the chosen cuts:

$$
\Phi=w(S\setminus\mathrm{marks})+
\sum_{\{u,v\}\ \mathrm{distant}}
\frac{w_{uv} q_u q_v}{2(R-1)} .
$$

## Choosing all cuts deterministically

Process the groups in any fixed order. To fix a group, test each of its positive-probability local outcomes. There are at most seven singleton outcomes and 21 pairs. Choose an outcome with largest conditional expected $\Phi$, breaking ties by the input order. The following procedure computes that conditional expectation exactly at every step.

1. The expected retained weight is the sum over edges of their weights times their current retention probabilities.
2. Fix one distant pair $u,v$. Its four incident cycle edges belong to a set $I$ of at most four groups. Enumerate the product of the local outcomes on these groups, respecting any fixed outcomes. This determines $q_u,q_v$ and the number $r_I$ of marks on those entire groups.
3. For all other groups $j$, compute the coefficients $p_t$ of the product of their count-generating polynomials $f_j(z)$. For a group fixed at $c_j$ marks this is $z^{c_j}$. For a free group it is $(2-h_j/4)z+(h_j/4-1)z^2$. The product has degree at most $n$ and is available by one-dimensional convolution.
4. For each enumerated local outcome, multiply its probability by $w_{uv}q_uq_v\sum_t p_t/[2(r_I+t-1)]$, summing only terms with $p_t>0$. Add over local outcomes and over distant pairs. Independence justifies using precisely the same product polynomial for every outcome on $I$.

There are polynomially many needed rational operations even when recomputing every product from scratch. The numbers also have polynomial bit length. All local outcome probabilities have denominators bounded by an absolute constant. A common denominator for assignments of outcomes to all groups is therefore $D^n$ for a fixed integer $D$. The additional denominators $2(R-1)$ divide $2n!$. The input edge weights admit a common denominator with bit length at most the sum of their input bit lengths. These bounds apply throughout the direct sum and product evaluation with reduced rationals. Since the average of the tested choices is the current conditional expectation, the resulting deterministic cuts satisfy $\Phi\ge\mathbb E\Phi$.

## Joining the resulting paths deterministically

Use the full expected connector weight for the now fixed paths, allowing every pair of distinct paths. The preceding distant-pair sum is a lower bound on it. Fix the first path in the cyclic order. Average over its two orientations and select the better conditional value. Then repeatedly test each remaining path in each orientation as the next path and select one with highest conditional value.

For a prefix of oriented paths let $a,b$ be its first and last endpoint, respectively. Write $q$ for the number of remaining paths and $E_i$ for the multiset of the two endpoints of path $i$. If $q>0$, the conditional expectation of the connectors still to be added is

$$
\frac{1}{2q}
\left(
\sum_i \sum_{v\in E_i}(w_{bv}+w_{av})
+\sum_{i<j}\sum_{u\in E_i}\sum_{v\in E_j}w_{uv}
\right).
$$

The first sum accounts for the next path and the last path in the remaining uniformly random linear order. Two different remaining paths occur consecutively with probability $2/q$ when $q\ge2$. Their orientation average contributes one quarter of the four endpoint weights. If $q=1$, the second sum is empty. If $q=0$, add the single closing edge $ba$. Include all prefix connectors already fixed when comparing candidate extensions. This finite averaging constructs a single tour of weight at least $\mathbb E\Phi$ in deterministic polynomial time.

[An exact rational checker](approx_threshold_derandom_check.py) compares the local formula and the count convolution with complete enumeration of cuts on two and three cycles. It also compares all 16 conditional connector formulas for subsets of four paths, including a singleton, with explicit permutation and orientation averages.

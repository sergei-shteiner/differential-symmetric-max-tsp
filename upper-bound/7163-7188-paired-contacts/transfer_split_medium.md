# An independent three-price ceiling of 7163/7188

For every fixed $\alpha>7163/7188$, a deterministic polynomial-time differential $\alpha$-approximation of undirected Max-TSP with rewards $\{0,1,2\}$ implies $P=NP$. The metric translation uses $2,3,4$. The source here is the regular signed parity gap of [Chlebík and Chlebíková, Theorem 2](https://link.springer.com/article/10.1007/s10878-020-00659-0). The contracted consistency graph below has its own proof, independent of the weighted bi-wheel claim in their Theorem 5.

## Contracted source at circle weight 67/100

For $d=2k$ contacts of one source variable take two circles, each with $n=7k$ checker sites. Subdivide every seventh checker gap with a contact on each circle. Identify the two sets of checker sites by a uniformly random bijection. For all sufficiently large $k$, a bijection exists for which **every cut has at least $1/c$ times its minority contact count in crossing circle edges**, where $c=67/100$.

For a checker cut, complement if needed so its number $s$ of one-checkers per circle satisfies $s\le n/2$. Let $J$ be the total transitions of the two checker words before subdivision and $T$ the total marked gaps touching a one. Suppose some coloring of the contacts violates the cut claim. In a monochromatic gap whose contact disagrees with its endpoints, resetting that contact reduces the crossing count by two, and the minority contact count falls by at most one. As $2c\ge1$, the violation persists. At this point the crossing count is $J$, hence
$$
cJ<d/2=n/7,\qquad cJ<T.
$$
The case $s=0$ is impossible. Given a fixed pair of checker words with $s$ ones in each, the probability the bijection realizes them is $1/\binom ns$.

**Small cuts.** Write $r$ for the total number of one-runs across both cyclic words. Then $J=2r$. The $h+1$ gaps touching a run of length $h$ contain at most $1+\lfloor h/7\rfloor$ marks, so $T\le r+2s/7$. Therefore $r<\kappa s$ with $\kappa=2/(7(2c-1))=100/119<1$. The circular-word enumeration in the [unweighted contracted proof](direct_contracted.md) bounds the expected number at a fixed $s$ and fixed run-count pair, after division by $\binom ns$, by
$$
4\left[4(2e/\kappa)^\kappa (s/n)^{1-\kappa}\right]^s.
$$
There are at most $s^2$ run-count pairs. The constant in square brackets before the $(s/n)$ factor is below 32 by $e<3$. For $s/n\le10^{-12}$ the bracket is bounded by a constant below one, as $32^{119}(10^{-12})^{19}<1$. The bound tends to zero for every fixed $s$. Dominated convergence shows total failure probability $o(1)$ in this range.

**Remaining cuts.** For positive rational $z,p$ and $\ell,\mu\ge1$ such that $p^{100}(\ell\mu)^{67}\ge1$, use the transfer matrices
$$
 A=\begin{pmatrix}1&pz\\ p&z\end{pmatrix},\qquad
 B=\begin{pmatrix}1&pz\mu\\p\mu&z\mu\end{pmatrix},\qquad P=A^6 B .
$$
Their two-circle weights are $z^{2s}p^J\mu^T$. On a violating word pair $\ell^{n/7}p^J\mu^T\ge1$ by the two necessary inequalities. If $R$ upper-bounds the Perron eigenvalue of $P$, each cyclic trace is at most $2R^{n/7}$. With $x=s/n$ and natural binary entropy $h(x)=-x\log x-(1-x)\log(1-x)$, the expected number of implicated pairs for that size is at most $4(n+1)e^{nF(x)}$, where
$$
F(x)=\frac{2\log R+\log\ell}{7}-2x\log z-h(x).
$$
The [exact verifier](transfer_split_medium.py) checks positive matrix and spectral inequalities for each of [24 rational intervals](transfer_split_medium_rows.py). It uses an outward-rounded rational atanh series with an explicit tail to certify strict negativity at their 48 endpoints. Fixed-parameter $F$ is convex, so this gives a uniform negative upper bound throughout $[10^{-12},1/2]$. Summing over the at most $n$ sizes gives $o(1)$ probability that any violating word pair exists. This proves the claimed deterministic existence. For each fixed reduction accuracy, $k$ is a constant, so finite search over bijections and cuts constructs a suitable graph in constant preprocessing time.

## Differential reduction

Choose arbitrarily large regular occurrence $d=2k$ in the signed parity source with ternary right-hand side one. Each variable's positive and negative occurrences go on separate circles. The decoder gives strictly complementary labels at each checker pair. Flipping all labels on the second circle thus produces a single checker label for both occurrences of its site. Round the contacts of each variable to its majority label. At most $cJ_{\rm all}$ ternary results can change, where $J_{\rm all}$ counts violated circle equalities after assigning bits at contacts. Consequently, if $f$ ternary clauses fail before rounding, then $f+cJ_{\rm all}\ge(1/2-\epsilon)m$ on a NO source.

Use the six-city contact and the eight-city checker with their rewards from the [weighted tour compiler](transfer_weighted.md). The local and global tour lemmas there are independent of source parameters. There are $3m$ contacts and $21m/2$ checker pairs, so the sum of local reward ceilings is $H=108m$. In YES the same circle opening and clause joining preserve at least $108m-v-\epsilon m$, with $v/m=3/(2k)$ as small as desired. The decoder proves $f+J_{\rm all}/2\le H-W(T)$ for every tour. Since $2c\ge1$,
$$
(1/2-\epsilon)m \le f+cJ_{\rm all} \le 2c (H-W(T)).
$$
Thus the limiting NO shortfall is $1/(4c)=25/67$ per ternary equation. The resulting ceiling is $1-25/(67\cdot108)=7211/7236$. This excludes strict improvements over the stated fraction, conditional on $P\ne NP$.


## Eight-gap improvement

Take $L=8$ sites per marked interval and $c=599/1000$. In the argument above $n=Lk$ and $d=2k$. For a run of $h\ge1$ one-sites, $\lfloor h/L\rfloor\le (h-1)/(L-1)$. Indeed for $h=Lq+t$, $0\le t<L$, this is immediate for $q=0$ and otherwise follows from $q+t\ge1$. Summing over all runs on both circles gives the sharper inequality
$$
T\le r+\frac{2s-r}{L-1}.
$$
Consequently a bad cut has $r<\kappa s$ for $\kappa=2/[1+(L-1)(2c-1)]=1000/1193$. The preceding small-set proof applies with this value. On $10^{-12}\le x\le1/2$, replace the period by $P=A^7B$, both denominators 7 in the spectral exponent by 8, and use $p^{1000}(\ell\mu)^{599}\ge1$. The same [exact verifier](transfer_split_medium.py) checks [31 contiguous rational intervals](transfer_split_eight_rows.py) and all 62 strict endpoint inequalities.

There are now $12m$ checker pairs and $3m$ contacts. Thus $H=120m$, and NO loses at least $(1/2-\epsilon)m/(2c)$. The limiting differential ceiling is
$$
1-\frac{1}{4c\cdot120}=1-\frac{25}{7188}=\frac{7163}{7188}.
$$
In particular this is strictly below $287/288$, since $25\cdot288=7200>7188$. No assumption on the published weight-$1/2$ amplifier is used.

The [Lean majority decoder and finite gap theorem](transfer_split_medium.lean) use actual wheel contact/edge lists and a permutation of all occurrence ports. Given the checked expansion inequality, they produce a single source assignment and prove the exact NO reward inequality including finite promise error. The probabilistic existence proof and its rational endpoint certificate are given above.

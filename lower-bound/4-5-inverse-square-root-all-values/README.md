# Approaching four-fifths within an inverse square root

For arbitrary symmetric rational weights on $n$ cities, a single deterministic polynomial-time algorithm achieves differential ratio $4/5-O(1/\sqrt n)$. The previous transfer gave $4/5-O(n^{-1/6})$ for a single polynomial algorithm. A second deterministic algorithm attains **exactly** $4/5$ on the same unrestricted inputs in $2^{O(\sqrt n\log n)}$ times a polynomial in the input length. The two bounds use different time budgets. The polynomial-time endpoint remains open. [Earlier transfer](../4-5-minus-epsilon-all-values/README.md) · [Ordinary four-fifths algorithm](https://arxiv.org/abs/1512.09236)

## Finite statement and algorithm

Choose $d=\lfloor\sqrt n\rfloor$, $\alpha=4/5$ and
$$\beta=\frac{4(n-1)}{d(n-3)},\qquad \sigma=\frac{d+1}{n-3-2d},\qquad r_n=\frac{\alpha(1-\sigma)-\beta}{1-\beta}.$$
When $n-3-2d>0$, $\beta<1$ and $r_n\ge0$, the algorithm guarantees at least $r_n$ on every instance of that size. The finitely many remaining orders can be solved exactly. One may take the better tour from this procedure and the published $3/4$ algorithm at any size. More generally the same formula works for an ordinary deterministic ratio $\alpha\in(0,1]$ in the indicated parameter range. Its deficit from $\alpha$ is $[\alpha\sigma+(1-\alpha)\beta]/(1-\beta)$. At $\alpha=4/5$ this is $8/(5\sqrt n)+O(1/n)$.

Apply the earlier capped minimum-degree LP with cap $2/d$. Subtract its vertex prices, writing $s$ for the signed residual and $h=\max(s,0)$ for the clipped prices. Write $H=\max h(T)$ and $m_s,M_s$ for the two signed extrema. Complementary slackness supplies a symmetric matrix $a=dP$ supported on $h$-zero edges, with zero diagonal, entries in $[0,1]$ and row sums $d$. It also bounds the maximum negative degree by $d$. Run the ordinary solver on $h$. The repair below converts its output back to signed prices. [LP and earlier repair](../4-5-minus-epsilon-all-values/README.md)

## Retaining a long tour

Take the ordinary tour $T$ of clipped weight at least $\alpha H$ and cut its negative edges. If there are none it already works. Otherwise, repeatedly join any two distinct remaining paths whose endpoints admit a nonnegative connection, allowing either path to be reversed. When this stops, one representative endpoint of each path forms a clique of negative edges. Thus at most $d+1$ paths remain. Close them into an arbitrary tour, marking its original retained edges from $T$ with their $h$-weights. Only the at most $d+1$ new joins can be negative. Singletons are allowed, and a single spanning path is closed by its endpoint edge.

For a current negative edge $uv$, open the tour from $u$ to $v$ and consider each of the $n-3$ nonincident edge positions $x,y$. The reversal replacing $uv,xy$ by $uy,vx$ is forbidden in at most $2d$ positions because each of $u,v$ has at most $d$ forbidden neighbours. Among the allowable positions choose a minimum marked charge, where an unmarked edge has charge zero. This removes one or two negative edges and introduces only nonnegative edges. Never mark newly added edges. At most $h(T)/(n-3-2d)$ of original charge is lost per exchange. Every positive edge of $T$ was initially retained, and all final edges are nonnegative. The signed result therefore weighs at least $(1-\sigma)h(T)\ge\alpha(1-\sigma)H$ when $\sigma\le1$.

## A short tour from individual endpoint probabilities

For nonnegative symmetric prices $h$, let $b(v)=\sum_{u\ne v}h_{uv}$. Given any spanning linear forest of zero-weight edges, count its unused endpoint slots at $v$ as $q_v=2-\deg_F(v)$. A singleton has two slots. There exists a tour of weight at most
$$ \frac{1}{n-3}\sum_v q_v b(v) \qquad(n\ge4). $$

Join the paths in any cyclic order. Mark the joining edges of this initial tour, including the closing edge of a single Hamiltonian path. While some marked edge $uv$ remains, delete it to expose the spanning path $v_1=u,\ldots,v_n=v$. Cut a nonincident edge $x y=v_i v_{i+1}$ with $2\le i\le n-2$ and insert $uy,vx$. Reversing the second segment gives a Hamiltonian cycle. In the $n-3$ choices, the $y$ vertices are distinct, as are the $x$ vertices. Their total insertion cost is at most $b(u)+b(v)$. Take the cheapest choice, erase all deleted marks and add no new marks. Every surviving positive edge at termination was paid for by an insertion. Charging the full insertion prices, including prices of edges later removed, proves the bound. The original incident marks count exactly $q_v$. This works for arbitrarily correlated path endpoints.

The uniform Hamiltonian cycle uses each edge with probability $2/(n-1)$, so $\sum_v b(v)\le(n-1)H$. It suffices to find one zero forest whose unused endpoint slots have low total star weight.

## Rotations on fractionally regular support

We adapt the rotation proof of Christoph, Draganić, Girão, Hurley, Michel and Müyesser to the **simple support** $G$ of $a$. Their published Lemmas 2.3 and 3.1 assume an unweighted regular graph. The argument below states the changes that allow a symmetric edge measure of constant degree $d$ and individual mass at most one. All forests and rotations are in the simple graph. [Primary paper, Sections 2 and 3](https://arxiv.org/html/2507.20500v1)

Let $F$ be a spanning linear forest with the fewest paths. Fix a submultiset $X$ of its endpoint slots. Write $C=C(F,X)$ for the vertices to which a free endpoint can move by rotations preserving $X$, and $\ell$ for the number of free slots. Write $B=N(C)\setminus C$. The subscripts $C_j,B_j$ count vertices with exactly $j$ **forest** neighbours in the opposite set. Rotating a free endpoint preserves $C$. Three purely combinatorial facts from Lemmas 2.4, 2.5 and equation (3) of the paper are used below.

1. $B_0$ is empty. The forest-edge count gives $|C_1|+2|C_2|=|B_1|+2|B_2|$.
2. If a free endpoint $v$ is adjacent to a vertex $u\in B_1$, fixing $v$ removes every member of $N(u)\cap C$ from the reachable set.
3. Starting at $(F,X)$, successively move a free endpoint to any $v_i\in C_i^*$ and fix it, where $C_i^*$ denotes the reachable set just before that choice. With the final forest and the original $X$ defining $C_0,C_1$ on the right, one has
$$\ell+\sum_{i=1}^{\ell}|N(v_i)\cap C_i^*|\le |C_1|+2|C_0|.$$
The proof of (3) in the source counts the possible pivot incidences at each vertex. It uses only the chosen vertices being reachable and fixed in sequence. It imposes no degree-maximizing rule on their choice.

We claim $|C(F,X)|\ge d\ell/4$ for every such $F,X$. Induct on $\ell$, with the empty case immediate. Choose $v_i$ to maximize its **weighted** degree $D_i$ inside $C_i^*$ at each step, ending with $C_{\ell+1}^*=\varnothing$. The sets shrink and $D_i$ is nonincreasing. If any cumulative decrease $|C|-|C_{i+1}^*|$ reaches $id/4$, induction at that point proves the claim. Otherwise let $s_i=|C_i^*\setminus C_{i+1}^*|$. Charge the internal edge mass $e_a(C)$ when the first endpoint leaves the reachable set. Summation by parts and $\sum_{j\le i}s_j\le id/4$ give
$$e_a(C)\le\sum_i s_iD_i\le(d/4)\sum_i D_i\le(d/4)(|C_1|+2|C_0|-\ell).$$
The last inequality follows from fact 3 and $a_{uv}\le1$. In the following count use the final forest and original $X$, so its reachable set is still $C$. Weighted regularity gives $e_a(C,B)=d|C|-2e_a(C)$ and $e_a(C,B_2)\le d|B_2|$. Fact 1 therefore yields
$$e_a(C,B_1)\ge (d/2)(|B_1|+|C_1|+2|C_0|)-2e_a(C)\ge (d/2)(|B_1|+\ell).$$
For $\ell>0$, some $u\in B_1$ has weighted degree into $C$ greater than $d/2$, hence more than $d/2$ distinct neighbours there. Move a free endpoint to one of these neighbours and fix it. Fact 2 removes all these neighbours, and induction for the remaining $\ell-1$ slots proves the claim.

To pay for the joins, give each vertex any nonnegative charge $c_v$. Start with a minimum-path forest and no fixed endpoint slots. At each step choose a vertex of least charge in the current reachable set, rotate a free endpoint there and fix that copy. For any threshold $z$, consider the first choice of charge at least $z$. Every vertex then reachable belongs to $\{v:c_v\ge z\}$. If there are $\ell$ slots still to fix, the reachability bound gives $\ell\le (4/d)|\{v:c_v\ge z\}|$. All earlier choices had charge below $z$. Therefore the final number of slots of charge at least $z$ is bounded by the same quantity, including thresholds at which there is no such choice. Integrate over $z>0$ (equivalently, sum over the finitely many charge levels). The resulting forest satisfies
$$\sum_v c_v q_v\le (4/d)\sum_v c_v.$$
This is an existence calculation. The output algorithm need not find a minimum-path forest or perform these rotations.

Use $c_v=b(v)$ in the short-tour exchange. It gives $m_s\le\beta H$. As $M_s\le H$ and $r_n\in[0,1]$, the long-tour bound is at least $r_n M_s+(1-r_n)m_s$. This proof uses no division by the tour range or by $H$ and covers equal tour weights. Adding back the common vertex shift proves the claimed differential bound.

## Exact four-fifths with a subexponential time budget

With no fixed slots the reachability bound gives $2\,\#\mathrm{paths}\le4n/d$. A zero forest therefore exists with at most $t=\lceil2n/d\rceil$ paths. For this exact algorithm use the original safe-order repair with $k=4d+2$. Join those paths. The positive edges of this comparison tour form a linear forest of at most $t$ edges for $n>t$. Remove all edges incident to their endpoints from a maximum $h$-tour $O$, add the positive edges and complete the resulting forest. At most $4t$ edges were removed. Optimality and nonnegativity imply that the $b=4t$ heaviest edges $B$ of $O$ have $h(B)\ge m_s$. The empty set of positive edges gives the same conclusion.

Enumerate these $b$ edges together with the $5k$ next heaviest edges of $O$. On the correct guess, the bounded-edge contraction and expansion gives a tour $T$ containing $B$ with
$$h(T)\ge 4H/5+h(B)/5+ k\big(H-h(B)\big)/(n-b).$$
Cut all negative edges and the $k$ cheapest edges of $T$ outside $B$. The cost among the latter is at most $k(H-h(B))/(n-b)$. Any negative edge belonging to $B$ had zero clipped cost. The previous safe-order repair now recovers signed weight at least $(4H+h(B))/5\ge(4M_s+m_s)/5$. Output the heaviest signed tour over the valid guesses. Solve the finitely many orders with $n\le b+5k+3$ exactly.

There are $O(\sqrt n)$ guessed edges and path blocks. Each guess of endpoints, neighbouring blocks and orientations has $n^{O(\sqrt n)}$ possibilities in total. The smaller ordinary instance, LP and deterministic repairs have polynomial bit complexity. This gives the stated subexponential bound on the number of cities, uniformly over rational price sizes. [Bounded-edge oracle reduction](../4-5-two-values/algorithm_binary.md)

## Verification

Run `python3 -B verify_record.py` from this directory with Lean 4.14.0 on `PATH`, or supply its executable via `LEAN`. The two Python checkers use only the standard library.

- [Weighted rotation checks](check_rotations.py) enumerate 7,876 minimum forests on 30 fractionally regular supports, 11 with nonconstant unweighted degree. They test 528 reachable endpoint sets and 240 weighted choices of a final forest. [Reachability.lean](Reachability.lean) checks the boundary inequality, summation by parts over prefixes, induction over frozen slots, and the conversion from tail counts to a total charge.
- [Tour checks](check.py) construct 1,473 short tours and 176 signed long tours and test the finite-ratio arithmetic at 1,752 input sizes. [Exchange.lean](Exchange.lean) proves the cheapest-position bound, the accounting for a sequence of marked exchanges and the scalar transfer with signed extrema.

The rotation moves and the three cited combinatorial facts, preservation of Hamiltonicity, the complete reduction to the ordinary oracle, and the running-time claims use the written proofs. The Lean files formalize the indicated parts of those arguments.

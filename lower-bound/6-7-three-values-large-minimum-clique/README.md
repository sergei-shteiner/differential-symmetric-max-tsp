# Six sevenths with three prices and a large minimum-price clique

**Theorem.** Write the three rational prices as $a<b<c$ and suppose $b-a\ge c-b$. In the graph consisting of edges of price $a$, suppose a connected component $C$ is a clique. Put $X=V\setminus C$. For every fixed integer $k\ge0$, there is a deterministic polynomial-time algorithm on the instances satisfying $|X|-|C|\le k$ that returns a tour $T$ of weight at least $(6M+m)/7$. Here $M$ and $m$ are the maximum and minimum tour weights. The value $6/7$ (about 85.71%) is attained. In particular $k=0$ covers every such clique containing at least half the cities. The rest of the graph can contain all three prices in any arrangement. The conditions can be tested by inspecting the components of the minimum-price graph.

With arbitrary three-price inputs the general project theorem gives every fixed ratio below $4/5$. The stronger result here concerns this explicitly restricted class. The ordinary binary algorithm used below is Theorem 2 of Berman and Karpinski. Its guarantee is $6/7$ of the maximum positive reward. [General result](../4-5-minus-epsilon-all-values/README.md) · [Berman and Karpinski, revised report, pp. 2 and 16–17](https://eccc.weizmann.ac.il/report/2005/069/revision/1/download/)

## A tour exchange that removes negative edges

Normalize the prices to $-L,0,1$ with $L=(b-a)/(c-b)\ge1$. Assign a potential $-L/2$ to each vertex of $C$ and $L/2$ to each vertex of $X$. Subtract the endpoint potentials from every edge. This shifts every tour by the same amount. The signed prices $s$ are zero inside $C$, zero or one across the cut, and nonpositive inside $X$.

For any tour, let $e_C,e_X$ count its edges internal to the respective sides. Counting degrees gives $e_C-e_X=|C|-|X|$. If both counts are positive, remove one edge of each type. Of the two ways of reconnecting the four endpoints across the cut, one is a Hamiltonian tour: orient the original cycle as $u,v,\ldots,x,y,\ldots,u$ and connect $u$ to $x$ and $v$ to $y$. Both new prices are nonnegative. The signed weight can only increase and both counts decrease by one. The same exchange preserves every previously chosen crossing edge.

First suppose $|C|\ge|X|$. Set all internal prices to zero to obtain binary nonnegative weights $h$. Any $h$-tour can be repaired until it avoids every internal $X$ edge, retaining every unit-price edge. Its signed weight then equals its new binary weight. Consequently $M_s=H$, the optimum binary weight. Ordering all cities of $C$ consecutively and then those of $X$ gives $m_s\le2$, since at most two edges cross and the remaining edges are nonpositive.

## Paying for the two crossings

If $H\ge2$, enumerate two unit edges of a maximum binary tour and the neighbouring blocks and orientations in the standard prescribed-edge construction. The correct guess gains two units before applying the ordinary $6/7$ algorithm. The reduced graph still has binary weights. After expansion and the preceding exchange, the signed output has weight at least
$$2+(6/7)(H-2)=(6H+2)/7\ge (6M_s+m_s)/7.$$
If $H<2$, enumerate zero or one unit edge and complete the prescribed paths; the correct guess attains $H$. For small contracted graphs use exact enumeration. Return the largest signed weight over the candidates. [Prescribed-edge construction](../4-5-two-values/algorithm_binary.md#prepaying-a-bounded-set-of-edges-in-ordinary-max-tsp)

## A fixed deficit in the size of the clique

Now suppose $r=|X|-|C|>0$. Apply the exchange to a signed optimum until it has exactly $r$ internal $X$ edges and no internal $C$ edge. Call those $r$ edges $F$ and their signed sum $f$. They form a linear forest because the optimal tour also visits $C$. Enumerate a guess for $F$. Contract its paths into $X$-blocks, retaining isolated vertices. There are exactly $|X|-r=|C|$ such blocks. Every city of $C$ is its own block.

For each nonsingleton $X$-block guess the two neighbouring $C$-blocks in the contracted optimum and the corresponding endpoints. Give a crossing edge its original binary reward if it is compatible with the guess and give it zero otherwise. Internal edges have reward zero. Small orders with $|C|\le2$ have at most $4+k$ vertices, so solve them exactly. For larger orders the contracted optimal cycle has two distinct neighbours at each block.

On this balanced binary instance, a crossing-preserving exchange removes all same-side edges in pairs. Apply the same two-edge prepayment to obtain a balanced tour of value $A$ with $7A\ge6H+2$ if $H\ge2$, where $H$ is the optimum of the guessed binary instance. Orient the blocks so that every retained positive edge reaches its designated endpoint. The two positive requests at a block, when both are present, come from its two distinct guessed neighbours and use distinct endpoints. All other crossing connections have original signed price at least zero. Restoring $F$ gives signed reward at least $f+A$.

For the correct guesses, the contracted original optimum earns $M_s-f$. Conversely every repaired binary tour lifts with signed reward at least $f$ plus its binary reward, so $H=M_s-f$. A tour ordered as all $C$ cities followed by all $X$-blocks keeps $F$ and has signed weight at most $f+2$. Thus $m_s\le f+2$, and the promised inequality follows. If $H<2$, the correct guess produces the signed optimum. Undoing the common shift and positive price scaling preserves the differential guarantee. For fixed $k$, the graph, ports and two extra prepaid edges have $n^{O(k+1)}$ guesses and each ordinary call is polynomial.

## An unbounded deficit

There is also a polynomial-time test for a class in which $r=|X|-|C|>0$ may grow with the input. Write $x=|X|$ and set $d_e=-s_e$ on edges inside $X$. Let $B_r$ and $U_r$ be the sums of the $r$ smallest and largest such penalties, respectively, and let $\bar d$ be their mean over **all** edges inside $X$. The same differential $6/7$ guarantee holds whenever
$$7U_r\;\le\;6B_r+(x-1)\bar d.$$

Use the binary objective $h$ that counts positive crossings, and write $H$ for its maximum. The two-edge exchange leaves any binary tour with exactly $r$ internal $X$ edges and keeps every positive crossing. Its signed reward is therefore at least its original binary reward minus $U_r$. A maximum signed tour can also be so normalized, giving $M_s\le H-B_r$. For the minimum, put the two groups consecutively and permute $X$ uniformly within its group. Every internal pair of $X$ is consecutive with probability $2/x$. The expected internal penalty is $(x-1)\bar d$. Every such tour has at most $\min(2,H)$ positive crossings, so $m_s\le\min(2,H)-(x-1)\bar d$. This probabilistic calculation only bounds the minimum. The algorithm is deterministic.

For $H\ge2$, prepayment gives a binary reward of at least $(6H+2)/7$. For $H<2$, recover the exact binary optimum, of reward $H$. In both cases the signed output $A$ satisfies $7A\ge6H+\min(2,H)-7U_r$. The displayed test now gives $7A\ge6M_s+m_s$. Sorting the penalties suffices to check it, and there is no enumeration depending on $r$.

For example, the test always holds when all internal $X$ prices coincide, for every size of $C$. More generally a sufficient condition in the original normalized palette is $(|C|-1)(L-1)\ge7r(L+1)$, since $L-1\le d_e\le2L$. At $L\ge2$, this includes all $r\le(|C|-1)/21$.

## Verification

Run the following command at the repository root with Python 3.10+ and Lean 4.14.0 on PATH.

```sh
python3 -B lower-bound/6-7-three-values-large-minimum-clique/verify_record.py
```

The finite checker tests the graph construction against exact tour enumeration on small inputs. The Lean module checks specified counting and transfer steps. The external ordinary approximation theorem, the port-guessing construction and its running time enter through the written proof. [Finite checks](check.py) · [Lean lemmas](Block.lean)

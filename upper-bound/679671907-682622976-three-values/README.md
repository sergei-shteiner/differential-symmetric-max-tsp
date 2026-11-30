# A three-price ceiling of 679671907/682622976

Assuming $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with prices $0,75,121$ guarantees a fixed differential ratio strictly above **$679671907/682622976$ (99.56768683%)**. This lowers the previous ceiling of 99.56814509% for three or arbitrarily many weights. Adding 121 to every price gives the metric palette $121,196,242$. Every tour gains the same constant. The 99% question remains open.

The [168-edge parity graph](../3915717511-3932160000-two-values/README.md) increases the mean number of independent odd hubs to $p=73167/2048$ per block. The calculation below also increases the period-seven terminal expansion from $129/80$ to $121/75$. The graph controls the deficit in every NO tour. The expansion determines how much an honest tour must pay to enforce consistency.

## Terminal expansion

Use one marked gap per seven in each circle. A uniform bijection identifies their $q$ checker vertices. A violating cut maximizing $\lambda c-J$, with ties broken by the smallest number of one-checkers, has the local restrictions proved for every $\lambda<2$. Here $c$ counts the minority among the contacts, and $J$ is the number of boundary wires. An ordinary crossing is a transition between different checker bits across an unmarked gap. A raw crossing also includes such a transition across a marked gap. [Local flips and permutation restrictions](../90612209-91004928-three-values/README.md) · [Counting circular words and the small-cut estimate](../14520871599-14581760000-two-values/circles.md)

Fix words with the same number $s$ of ones and let $N=q-s$. In the first circle let $A$ count ordinary crossings, $B$ the zeros incident to two of them and $Z$ the zeros incident to at least one. Each ordinary crossing has one zero endpoint, giving $Z=A-B$ and $2B\le A$. In the second circle let $D,E$ count zeros with two and exactly one raw crossing, respectively. During the random identification each of the $D$ vertices must avoid all $Z$ positions. All $B$ positions still remain available after that avoidance event, and each of the $E$ vertices must avoid them. Conditional sampling without replacement bounds the zero-side probability by

$$
(1-Z/N)^D(1-B/N)^E.
$$

For a box $x=s/q\in[a,b]$, $A/s\in[l,h]$, put $f=la/(1-a)\le A/N$. Split $B/A$ into the four intervals below. When $A=0$ take the first interval. On an interval $[L,U]$ the discount for each second-circle raw double is $1-(1-U)f$, and the discount for each raw single is $1-Lf$. In the first circle multiply each word's weight by $\theta^{B-UA}\ge1$ for the specified $0<\theta\le1$. This factors over windows. It adds a factor $\theta$ at every zero with two ordinary crossings and $\theta^{-U}$ at each one with one ordinary crossing. The latter positions count $A$, since each one is incident to at most one ordinary crossing. The rest of the transfer, including the extraction of the box's original tilt $u$, is unchanged.

| $L$ | $U$ | $\theta$ | Certified upper bound on the largest endpoint exponent |
| ---: | ---: | ---: | ---: |
| $0$ | $1/84$ | $7/10$ | $-41264933/10^{15}$ |
| $1/84$ | $1/60$ | $9/10$ | $-42303123/10^{15}$ |
| $1/60$ | $1/16$ | $1$ | $-43028185/10^{15}$ |
| $1/16$ | $1/2$ | $1$ | $-43028185/10^{15}$ |

The [checker](verify_circles.py) uses the 1,119 boxes and rational tilts in the [earlier low-double table](../90612209-91004928-three-values/expansion_low.txt) in all four cases. It recomputes both period matrices with the new crossing discounts and $\lambda=121/75$. Numerical proposals supply positive integer vectors. The checker proves the inequalities $Pv\le Rv$ with rational arithmetic and rounds each logarithm bound outwards. It certifies every rational power bound by raising to its positive integer denominator. Each box exponent is convex in $x$ with the discounts fixed. Negativity at all 8,952 endpoints therefore bounds the full region $10^{-7}\le s/q\le1/2$. The separate run estimate also passes at $121/75$ for $0<s/q\le10^{-7}$. With zero one-checkers, each minority contact costs two boundary wires. The four cases exhaust all maximizing cuts. Their union has vanishing failure probability for large multiples $q$ of seven. This proves existence of circle templates with $J\ge(121/75)c$. Exhaustive template selection in the bounded-occurrence reduction is deterministic at each fixed promise accuracy. [Existence and uniformity](../14520871599-14581760000-two-values/circles.md#exact-transfer-and-existence)

## From any physical tour to the NO bound

Use the normalized prices $0,2r,2$ with $r=75/121$, checker density $7/2$ and the signed simplex source. The block budget per sheet is $H=168(12+60r)=999936/121$. The [physical selector inequalities](../1621736621-1628741632-three-values/README.md#paying-for-consistency-with-the-middle-price) round any Hamiltonian tour of weight $W$ to local modes. If there are $U_0$ odd signal hubs and $J$ disagreeing rail wires in $b$ blocks on $h$ sheets, then $Hhb-W\ge U_0+rJ$. Rounding contact modes to a single majority bit for each variable changes $c\le rJ$ contacts. In the resulting assignment, each changed contact touches at most one hub of an independent set. Hence the lifted number of certified odd hubs is at most $U_0+c$.

In NO the distribution of signed words for this assignment is within total variation $\eta$ of uniform. Each word has at most 56 certified pins and their uniform mean is $p$. Thus **every tour** obeys $W\le(H-p+56\eta)hb$. In YES, the satisfying assignment fixes the honest paths. Opening variable cycles and signal cycles in the high-girth lift and in the failed blocks costs at most $2v+336hb/g+336h\epsilon b$ for $v$ variables, girth $g$ and at most $\epsilon b$ failed blocks. Repetition, source tolerance and girth can be chosen so this is at most $\xi hb$ for any fixed $\xi>0$. [Source, balance and lift](../11616661281-11665408000-two-values/README.md) · [YES tour assembly](../362447675-364019712-three-values/README.md)

All physical prices are nonnegative. A differential $\alpha$-algorithm in YES therefore returns at least $\alpha(H-\xi)hb$. For fixed $\alpha>1-p/H$, choose $\xi,\eta>0$ so that $\alpha\xi+56\eta<\alpha H-H+p$. The returned reward separates the NP-hard promise cases. The resulting ceiling is

$$
1-\frac{p}{H}=1-\frac{73167/2048}{999936/121}=\frac{679671907}{682622976}.
$$

The proof excludes each fixed ratio strictly above this fraction. The endpoint itself remains open. The general $119/120$ limitation of this independent-hub argument still applies. [Limit of the method](../90612209-91004928-three-values/README.md#why-changing-these-circles-alone-cannot-reach-99)

## Reproduction and proof scope

From the repository root run the combined verifier with Python 3.10+ and Lean 4.14. The LEAN environment variable can specify the executable.

~~~sh
python3 -B upper-bound/679671907-682622976-three-values/verify_record.py
~~~

The runner checks the graph, all 32,768 words, 2,048 independent-set witnesses, the binary wheel and all four ternary ranges. The Lean modules formalize the finite graph and selectors, the count inequalities for the four cases, the conditional NO inequality, and the exact thresholds. The combined run audits 81 declared public theorems across 12 Lean modules. At `99f5542`, 25 depended transitively on native evaluation. In the current build 21 do, and none depends on `sorryAx`. The kernel now verifies the weighted selector inequalities `local_endpoints`, `local_account`, `sum_accounts` and `physical_budget`. The runner checks their axiom dependencies explicitly. The signed-source theorem, template existence from the certified exponents, physical assembly and final complexity implication retain written proofs. [Kernel-checked selector](../1621736621-1628741632-three-values/uniform_selector.lean) · [Lean threshold and NO inequality](four_ranges.lean) · [Proof runner](verify_record.py)

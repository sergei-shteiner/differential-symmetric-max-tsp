# A binary ceiling of 13068573703/13123584000

Assuming $P\ne NP$, symmetric Max-TSP with two distinct rational weights has no deterministic polynomial-time algorithm guaranteeing a fixed differential ratio strictly above **$13068573703/13123584000$ (99.58082870502%)**. The preceding ceiling was $580826189/583270400$ (99.58094719%). The refinement lowers it by $31099/26247168000$ in the ratio, or 0.00011849 percentage points. The same ceiling applies to the equally spaced metric palette $2,3,4$ through the binary-to-metric embedding. [252-edge parity graph](../8494602451-8530329600-two-values/README.md) · [Metric embedding](../485-486-three-price-embedding/hardness.md)

## The improvement in terminal expansion

Each of the two consistency circles has length $q$ and repeats the gap sequence 44544544544545. Fourteen marked gaps occur in 61 checker positions on each circle. Identifying their checker positions therefore costs $61/28$ checkers per contact. Across every cut let $J$ count crossing wires and $c$ be the smaller contact color class. For all sufficiently large multiples $q$ of 61, some checker identification satisfies **$1000J\ge1003c$**. Both circles, their relative checker density, and the 252-contact parity graph retain their earlier definitions. [Binary circle argument and local restrictions](../4247302199-4265164800-two-values/README.md) · [Common first-circle boundary statistic](../1048942039-1053609984-three-values/README.md)

The first-moment calculation counts candidate extremal cuts on pairs of circular binary words. Each word has $s=xq$ one-colored checkers. The first word has $A$ ordinary crossing gaps and $B$ zero-colored positions incident to two ordinary crossings. In a certificate box write $x\in[a,b]$, $y=A/s\in[l,h]$ and $B/A\in[L,U]$ (assign $A=0$ to the first range). A checker incident to two ordinary crossings cannot have a third raw crossing in an extremal cut. The same one-checker and checker-with-contact flip arguments apply since the new expansion is strictly below two and adjacent gaps are never both marked.

The one-set match probability and the first-circle extraction price $u$ share the boundary statistic $y$. For any $0<r\le 1-l$ (and $r=1$ if $l=0$), the certified log slope is
$$
g(y)=D_+(y,1-r)-y\log u.
$$
Here $D_+$ is binary relative entropy for $y<1-r$ and zero otherwise. The one-set proof conditions independent Bernoulli marks on having exactly $sy$ marks in the first word. For $y\ge1-r$ it exposes the forbidden positions directly. The entropy branch has nonnegative second derivative and meets the zero branch with derivative zero. Thus $g$ is convex on the interval and its maximum is taken at $l$ or $h$. The circle period changes the window product and the cut tilt's coefficient; the conditioning argument has no period assumption. [Conditioning calculation](../1048942039-1053609984-three-values/README.md)

## Sampling zero positions without replacement

There are $N=q-s$ zero positions in each word. In the first circle, the forbidden set for a second-circle raw double has size $Z=A-B$; the set for a raw single has size $B$ and is contained in the former. Put
$$
f=la/(1-a),\quad z=(1-U)f,\quad b_0=Lf,\quad k=z/(1-z),\quad j=b_0/(1-b_0).
$$
These values lower-bound $Z/N$ and $B/N$ by $z$ and $b_0$. Expose the second word's $D$ raw doubles and then its $E$ raw singles. On each preceding successful draw the currently forbidden set has remained untouched. With forbidden fraction at least $v$ and $i$ draws already exposed, the next log success probability is at most $\log(1-v/(1-i/N))$. Its derivative with respect to $i/N$ is at most $-v/(1-v)$ on the feasible interval. An impossible draw contributes zero probability. Summing the tangent bounds gives the upper bound
$$
(1-z)^D(1-b_0)^E
\exp\!\left(-\frac{(k-j)D^2+j(D+E)^2}{2N}+\frac k2\right).
$$
Indeed the unabsorbed linear term is $(kD+jE)/(2N)\le k/2$. It is bounded independently of $q$ in every certificate box and leaves the limiting exponent unchanged.

For arbitrary nonnegative rational tilts $t,w$, apply $v^2\ge2tv-t^2$ to $D/N$ and the corresponding inequality with $w$ to $(D+E)/N$. Using $e^{-c}\le 1/(1+c)$ for $c\ge0$, a raw single acquires factor $(1-b_0)/(1+jw)$ and a raw double factor $(1-z)/[(1+(k-j)t)(1+jw)]$. The extra limiting exponent per checker is $(1-x)((k-j)t^2+jw^2)/2$. This is affine in $x$ and constant in $y$. The conditioning bound still requires just the four $(x,y)$ endpoint pairs per box. Setting $t=w=0$ recovers the previous zero-set factors.

The first circle gives a double zero factor $\theta$ and an ordinary one-boundary factor $u\theta^{-v}$, where $v=U$ for $\theta\le1$ and $v=L$ otherwise. These two modifications multiply the first word's weight by at least one since $L A\le B\le U A$. On both circles the transfer matrix multiplies all 61 windows in the original order. Its spectral radius is certified by $Pv\le Rv$ for a positive rational vector. Combining both log spectral radii and the term $14\lambda\log\ell$, dividing by 61, then adding the extraction, binomial entropy and depletion terms gives the checked exponent. The checker rounds powers and logarithms outward and verifies all inequalities on rationals. [Exact period product](../4247302199-4265164800-two-values/verify_circles.py) · [Supplementary verifier](../580826189-583270400-two-values/verify_circles.py)

| Expansion | Limiting binary ceiling | Boxes | Endpoint pairs | Certified upper bound on the exponent |
|---|---|---:|---:|---:|
| $651/650$ | $8494602451/8530329600$ | prior period-61 certificate | 4,136 | prior four-range bounds |
| $401/400$ | $580826189/583270400$ | 2,068 | 8,272 | $-1656535937/10^{15}$ |
| $1003/1000$ | $13068573703/13123584000$ | 2,569 | 10,276 | $-37147884/10^{15}$ |

The two new certificates start at the same 517 rectangles times four zero-boundary ranges. The earlier refinement uses five rational parameter vectors and needs no subdivisions. The final refinement uses 501 binary splits and 437 distinct supplemental vectors. Both cover $10^{-3}\le x\le1/2$. The runner checks the cyclic one-run inequality separately at $x=10^{-3}$ with minimum gap four and the respective expansion. This bounds smaller positive $x$; $s=0$ cannot violate the cut condition. The old first-moment proof, with the strictly negative certified exponents and polynomial conditioning overhead, gives the claimed identifications. At each fixed source tolerance, finite template enumeration yields a deterministic construction. [Small-set and enumeration argument](../14520871599-14581760000-two-values/circles.md) · [Unsubdivided period-61 record](../580826189-583270400-two-values/README.md) · [Final refinement](circle_witnesses.txt)

## From the expansion to binary tours

The binary devices use the connected bipartite graph with 252 contacts and 84 hubs on each side. Its 32,768 uniform words have 1,757,344 selected pins and 2,752,512 odd hubs in total. The normalized means per contact are $p=54917/258048$ and $1/3$. For any tour of weight $W$, decoding on $b$ blocks and $h$ sheets yields $U$ odd hubs and $J$ inconsistent rails with $U+J\le2(Hhb-W)$ at honest width $H=8\cdot252(1+61/28)=6408$. Majority rounding changes $c$ contacts with $1003c\le1000J$. Each changed contact can damage at most one pin and two odd hubs. Writing $P,O$ for the base counts under the same rounded assignment gives $hP\le U+c$ and $hO\le U+2c$. Weight the inequalities by $997/1000$ and $3/1000$ respectively. Their right side is at most $U+J$. [Graph, ports, sheets and word witnesses](../8494602451-8530329600-two-values/README.md) · [Finite-error every-tour inequality](coupled_binary.lean)

In NO the two counts obey the stated uniform-word moments up to arbitrarily small finite source error. In YES the earlier high-girth assembly and repetition yield a tour arbitrarily close to the honest width. All edge rewards are nonnegative. Any fixed differential guarantee strictly above the limiting quotient separates YES from NO once the source and assembly errors are small enough. The quotient is
$$
1-\frac{(997/1000)(54917/258048)+(3/1000)(1/3)}{16(1+61/28)}
=\frac{13068573703}{13123584000}.
$$
The intermediate line in the table uses $399/400$ and $1/400$ as the corresponding moment weights. [Source and binary reduction](../14520871599-14581760000-two-values/README.md)

## Reproduction

Run with Python 3.10+ and Lean 4.14.0 from this directory.

~~~sh
python3 -B verify_record.py
~~~

The default run checks both rational covers, regenerates the 252-edge graph, verifies the word witnesses by matching, performs a fresh Lean build and audits the exact ceiling, both strict improvements, the wordwise witnesses and the finite-error NO inequality. Set the environment variable `LEAN` to select an explicit compiler or pass `--circles-only` to run both finite cut certificates without the graph and Lean build. To reproduce the intermediate $401/400$ certificate alone, run `python3 -B verify_record.py --earlier-circles-only`. The first-moment, PCP source, gluing and limiting hardness arguments are given in the written proofs linked above. [Full verifier](verify_record.py)

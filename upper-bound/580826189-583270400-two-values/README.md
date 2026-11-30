# A binary hardness ceiling of 580826189/583270400

Assuming $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP on two rational weights achieves a fixed differential ratio strictly above **$580826189/583270400$ (99.58094719%)**. The previous binary ceiling was $8494602451/8530329600$ (99.58117505%). The same exclusion applies to the evenly spaced metric prices $2,3,4$. [Previous binary proof](../8494602451-8530329600-two-values/README.md) · [Metric embedding](../485-486-three-price-embedding/hardness.md)

Keep the 252-edge parity graph and repeat the gap pattern 44544544544545 on each consistency circle. There are $61/28$ checkers per contact and 14 marked gaps every 61 steps. In the first-moment proof both the extraction of the first-circle boundary count $A$ and the conditioning cost of disjoint endpoints depend on $A/s$, where $s$ counts one-colored checkers. Their joint exponent is convex in $A/s$, so both endpoints of its interval suffice. With those endpoints fixed the exponent is also convex in $s/q$, where $q$ is the circle length. The resulting four-endpoint estimate applies to this mixed period by taking the product of its 61 window matrices, with the transition tilt counted 14 times. [Shared convexity argument](../1048942039-1053609984-three-values/README.md#coupling-two-costs-to-the-same-boundary-count) · [Binary pattern and small-cut proof](../4247302199-4265164800-two-values/README.md)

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

The first circle gives a double zero factor $\theta$ and an ordinary one-boundary factor $u\theta^{-v}$, where $v=U$ for $\theta\le1$ and $v=L$ otherwise. These two modifications multiply the first word's weight by at least one since $L A\le B\le U A$. On both circles the transfer matrix multiplies all 61 windows in the original order. Its spectral radius is certified by $Pv\le Rv$ for a positive rational vector. Combining both log spectral radii and the term $14\lambda\log\ell$, dividing by 61, then adding the extraction, binomial entropy and depletion terms gives the checked exponent. The checker rounds powers and logarithms outward and verifies all inequalities on rationals. [Exact period product](../4247302199-4265164800-two-values/verify_circles.py) · [Supplementary verifier](verify_circles.py)

## Certificate and tour bound

Five rational parameter vectors suffice to certify expansion $401/400$ on the 517 original rectangles and four ranges of $B/A$ in each rectangle. These 2,068 boxes require no further splits. The greatest upper bound over their 8,272 endpoint pairs is at most $-1656535937/10^{15}$. The small-cut bound is checked separately. Consequently at all sufficiently large admissible sizes an identification exists with $401c\le400J$ for every cut, with $c$ the smaller contact color class and $J$ the crossing wire count. [Finite certificate](circle_witnesses.txt) · [Exact checker](verify_circles.py)

For each tour, majority rounding damages at most one pin and two odd hubs per changed contact. Combining those two inequalities with weights $399/400$ and $1/400$ charges the total to the physical tour's loss by the expansion just proved. The 252-edge graph gives $p=54917/258048$ pins and $1/3$ odd hubs per contact in the uniform word. The honest budget per block per sheet is 6408. The earlier finite-error source reduction and near-optimal YES assembly therefore exclude every ratio strictly above

$$1-\frac{(399/400)p+(1/400)(1/3)}{16(1+61/28)}=\frac{580826189}{583270400}.$$

[Every-tour reduction](../8494602451-8530329600-two-values/README.md#from-pin-counts-to-a-tour-bound) · [Conditional NO inequality in Lean](unrefined_binary.lean)

## Reproduction

Run `python3 -B verify_record.py` from this directory with Python 3.10+ and Lean 4.14.0. Use `--circles-only` for the rational cut test. The complete runner also checks all signed words, the numerical transfer and its Lean axiom dependencies. The source hardness, existence of the circle templates, YES assembly and limiting complexity argument are written proofs. [Verification runner](verify_record.py)

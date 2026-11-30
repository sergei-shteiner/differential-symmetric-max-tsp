# A mean-tour comparison improves the finite four-fifths guarantee

For unrestricted rational weights one deterministic polynomial-time algorithm has deficit from $4/5$ at most
$$\frac{16}{5\sqrt{5n}}+O(1/n).$$
The preceding coefficient was $8/5$ in front of $1/\sqrt n$. The new coefficient is approximately 1.43108. At one million cities the finite guarantee increases from 79.8391% to **79.8561%**, with both figures rounded down. The limiting ratio and the fixed-target quantifiers are the same. [Preceding record](../4-5-inverse-square-root-all-values/README.md)

## Finite formula

Use the capped LP, signed residual $s$, nonnegative clipped prices $h$, maximum $H$ and weighted endpoint rotation from the preceding proof. Write $\mu$ for the mean clipped weight of a uniformly random tour. Choose $d=\lfloor\sqrt{4n/5}\rfloor$ at $\alpha=4/5$. More generally, for a fixed rational ordinary ratio $0<\alpha<1$, choose $d=\lfloor2\sqrt{(1-\alpha)n}\rfloor$. Define

$$\beta=\frac{4(n-1)}{d(n-3)},\qquad \sigma=\frac{d+1}{n-3-2d},\qquad
r=\frac{\alpha(1-\sigma)-\alpha\beta}{1-\alpha\beta}.$$

Use this formula when denominators are positive, $\alpha\beta<1$, and $r\ge0$. There are finitely many remaining orders for any fixed $\alpha$; solve them exactly. One may also take the better tour from the preceding algorithm and this one at every order.

The endpoint proof bounds the minimum signed weight by $4\sum_v b(v)/[d(n-3)]$, where $b(v)$ is the sum of clipped edge prices incident to $v$. Each edge appears in a uniformly random tour with probability $2/(n-1)$, so $\sum_v b(v)=(n-1)\mu$. Thus $m_s\le\beta\mu$.

Construct two tours on $h$. The ordinary algorithm guarantees at least $\alpha H$. A second tour guarantees at least $\mu$ by conditional expectation: fix a starting city and repeatedly take a next city that maximizes the expected final total for a uniform ordering of the remaining cities. For a fixed prefix with endpoints $u,v$ and remaining set $Z$ of size $t>0$, the conditional mean is the prefix weight plus
$$\frac{\sum_{z\in Z}(h_{uz}+h_{vz})+2\sum_{\{x,y\}\subseteq Z}h_{xy}}{t}.$$
When $t=0$, close the tour. This formula counts the first and last remaining city and adjacent pairs in the random permutation. It also covers a prefix consisting only of the starting city. All comparisons take polynomial time in the binary input length.

Let $B$ be the larger clipped weight of the two constructed tours. The signed repair guarantees output $A\ge(1-\sigma)B$. We have $M_s\le H\le B/\alpha$ and $m_s\le\beta\mu\le\beta B$. Since $0\le r\le1$, these imply
$$rM_s+(1-r)m_s\le [r/\alpha+(1-r)\beta]B=(1-\sigma)B\le A.$$
This also applies when the clipped optimum is zero. Adding back the common shift proves the differential result. The deficit is
$$\alpha-r=\frac{\alpha\sigma+(1-\alpha)\alpha\beta}{1-\alpha\beta}
=\frac{4\alpha\sqrt{1-\alpha}}{\sqrt n}+O(1/n).$$

## Improvement using a triangle-free cycle cover

At $\alpha=4/5$, an additional candidate improves the finite guarantee at one million cities to **79.9276%**, rounded down. For every fixed $\delta>0$ the leading deficit coefficient can be made at most $8/(5\sqrt5)+\delta$, where $8/(5\sqrt5)\approx0.715542$. The algorithm chosen for a given $\delta$ runs in polynomial time.

Fix a rational $0<\eta<4/15$. Apply the weighted triangle-free 2-matching PTAS to the nonnegative clipped prices $h$. A maximum tour is feasible. Completing the resulting matching gives a spanning triangle-free cycle cover of weight at least $(1-\eta)(1-1/(n-3))H$. For $n\ge21$, the deterministic cutting and joining algorithm produces a tour of weight at least three quarters of this cover weight plus $\mu/4-123H/[4(n+12)]$. Both constructions and the cost of loose paths are proved in the earlier record. [Matching PTAS, Theorem 1](https://arxiv.org/html/2603.09144v1) · [Completion and patching](../7-9-minus-epsilon-all-values/README.md) · [Conditional expectations](../7-9-minus-epsilon-all-values/approx_threshold_derandom.md)

One can take $K=63/2$ uniformly, since
$$\frac{3(1-\eta)}{4(n-3)}+\frac{123}{4(n+12)}\le\frac{126}{4n}.$$
After dropping the factor $1-\eta$ the last inequality reduces to $9(n+12)\le1476(n-3)$. Set
$$\theta=4\alpha-3+3\eta,\qquad \theta_n=\theta+\frac{4K}{n},\qquad
d=\left\lfloor 2\sqrt{\frac{(1-\alpha)\theta n}{\alpha}}\right\rfloor.$$
Use the same $\sigma,\beta$ as above at this choice of $d$. Take the best of the ordinary, mean and patched candidates before signed repair. Its weight is at least both $\alpha H$ and $\alpha H+(\mu-\theta_n H)/4$.

The finite differential guarantee is
$$r=\frac{\alpha(1-\sigma)-\theta_n\beta}{1-\theta_n\beta}.$$
Use the formula when $n\ge21$, $d>0$, $n>3+2d$, $\theta_n\beta<1$, $0\le r\le1$, and $(1-\sigma)/4\ge(1-r)\beta$. These tests hold at all sufficiently large orders, so exact enumeration completes the polynomial algorithm for each fixed $\eta$.

Indeed $rM_s+(1-r)m_s\le rH+(1-r)\beta\mu$. At $\mu=\theta_n H$ this upper bound equals $(1-\sigma)\alpha H$, the ordinary repaired guarantee. For smaller means the same ordinary candidate suffices. For larger means the patched candidate pays $(1-\sigma)/4$ for each additional unit of $\mu$, covering the required slope $(1-r)\beta$. This argument includes $H=0$ without division.

The exact deficit is $[\alpha\sigma+(1-\alpha)\theta_n\beta]/(1-\theta_n\beta)$. Substituting $d$ and expanding yields
$$\alpha-r=\frac{4\sqrt{\alpha(1-\alpha)\theta}}{\sqrt n}+O_\eta(1/n).$$
Here $\theta=1/5+3\eta$ at $\alpha=4/5$. Choosing a sufficiently small fixed $\eta$ gives the asserted coefficient for each $\delta$. A run with $\eta=1/1000$ has coefficient approximately $0.720888$. For $n=10^6$ it uses $d=450$, $\theta_n=101563/500000$, and certifies $r=452903676723740289/566642085507490289$. [Exact arithmetic check](check_patching.py) · [Lean comparison and million-city fraction](Patching.lean)

## Verification

Run the following command at the repository root with Python 3.10+ and Lean 4.14.0 on PATH.

```sh
python3 -B lower-bound/4-5-mean-tour-all-values/verify_record.py
```

The Python checks enumerate prefix completions, retain the larger candidate and check the guarantee with exact fractions. The Lean lemma verifies the signed comparison in denominator-cleared form. The rotation and repair results are inherited. [Finite checker and runner](verify_record.py) · [Lean comparison](MeanTour.lean)

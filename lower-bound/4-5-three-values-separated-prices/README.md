# Four-fifths for three prices with a small adjacent gap

Let the three edge prices of a complete undirected graph be rational numbers $a<b<c$. Put $t=\min(b-a,c-b)/(c-a)$. For **every** placement of these prices, a deterministic polynomial-time algorithm attains differential ratio at least $4/5$ whenever

$$t\le \frac{5}{2784},\qquad\text{equivalently}\qquad
\frac{\min(b-a,c-b)}{\max(b-a,c-b)}\le\frac{5}{2779}.$$

At a smaller positive $t$ the proved guarantee is strictly greater than four-fifths. With prices $0,1,2000$, for instance, it is $3095/3756$, approximately **82.4015%**. The hypothesis concerns the three numerical prices alone. A second result below applies to equally spaced prices under a condition on the variation of the middle-price count. The algorithm uses the [binary differential $5/6$ bound](../5-6-two-values/README.md). With unrestricted weights the [mean-tour result](../4-5-mean-tour-all-values/README.md) instead approaches four-fifths from below.

## Combining two binary objectives

Normalize the edge weights by subtracting $a$ and dividing by $c-a$. Up to a constant on every tour the objective becomes $B+tC$ for two binary edge masks. If $b-a\le c-b$, use $B=\mathbf1_{w=c}$ and $C=\mathbf1_{w=b}$. Otherwise use $B=\mathbf1_{w\ne a}$ and $C=\mathbf1_{w\ne b}$ and subtract $t$ per edge. The following argument applies to any two binary masks.

Write $u=\max B-\min B$ for the range over tours. Greedily pack vertex-disjoint quartets whose three opposite edge-pair sums in $B$ are unequal. Let $X$ be their union. Each quartet can be ordered $i,j,k,l$ so that the paths $i,j,k,l$ and $i,k,j,l$ have different integral scores and common endpoints. Concatenate the blocks and the remaining singleton cities into a cycle, comparing the higher and lower choice in every block with exactly the same joining edges. This proves $|X|\le4u$.

Outside $X$, all quartet comparisons are equal. Therefore $B_{ij}=p_i+p_j$ on this remainder. To verify this, solve the charges on a base triangle $a_0,b_0,c_0$, and set $p_i=B_{a_0i}-p_{a_0}$. Quartet equalities with the base triangle give the correct prices to $b_0,c_0$, and a quartet using $a_0,b_0,i,j$ gives every remaining pair. At most two remaining cities present at most one equation.

For any tours $T_1,T_2$ one can preserve the $B$-score of $T_1$ while changing the $C$-score of $T_2$ by at most $4|X|$. Freeze the edges of $T_1$ meeting $X$, at most $2|X|$ edges. If these form the entire cycle, return $T_1$. Otherwise break $T_1$ at any unfrozen edge and consider its remaining frozen edges in path order. Install each missing edge $xy$ in the current tour, starting with $T_2$. At this step at most one previously installed edge meets $x$ and none meets $y$. Orient the current cycle with an unfrozen edge leaving $x$; cut the arcs leaving $x$ and $y$, join $x$ to $y$ and join their former successors. This reverses an intervening segment of the cycle. No previously installed edge is lost. At most two original edges of $T_2$ are lost per installation, so at most $4|X|$ original edges are removed in total. The same number are added. The binary $C$-score changes in absolute value by at most this number. Edges meeting $X$ now agree with $T_1$, and the $B$-sum on the remaining edges is determined by the residual degrees and the charges $p_i$. This proves the claimed preservation. [Splicing and quartet procedure](splice.py)

## Quantitative guarantee

Suppose a deterministic binary solver has differential ratio $\alpha$. Run it on each mask. Return the better of its leading-mask tour and the splice preserving that tour's $B$-score and the secondary tour's $C$-score up to the loss just proved. The algorithm takes two binary solver calls, polynomially many quartet checks and at most $n$ path reversals. Neither extremal tour is an input.

Subtract the separate minima $\min B+t\min C$ from all scores for the analysis. Denote the shifted output by $A$, the true shifted extrema by $l,h$, the scaled secondary range by $v=t(\max C-\min C)$, and the loss allowance by $D=16tu$. We have

$$A\ge\alpha u,\qquad A\ge\alpha(u+v)-D,\qquad h\le u+v,\qquad l\le D.$$

For the last inequality, splice hypothetical minimizers of the two objectives by the same construction. For $r=(\alpha-16t)/(1+(1/\alpha-1)16t)$ in $[0,\alpha]$, give the second lower bound on $A$ coefficient $r/\alpha$ and the first coefficient $1-r/\alpha$. This yields $A\ge\alpha u+rv-(r/\alpha)D$. Since $(\alpha-r)u=(1-r+r/\alpha)D$, it follows that $A\ge r(u+v)+(1-r)D\ge rh+(1-r)l$. No division by a tour range is needed. With $\alpha=5/6$, the condition $r\ge4/5$ is exactly $t\le5/2784$.

## Equally spaced prices with a controlled middle count

Normalize the prices to $0,1,2$. Let $M,m$ be the true extrema and $R$ the range, over tours, of the number of price-one edges. Independently of the preceding spacing bound, a deterministic polynomial-time algorithm attains

$$A\ge\frac{5M+m}{6}-\frac{7R}{12}.$$

In particular $A\ge(4M+m)/5$ whenever **$35R\le2(M-m)$**, even if $R$ grows linearly with the number of cities. The algorithm does not need to compute $R$, $M$ or $m$.

For a tour let $H$ count twos, $K$ count positive edges and $Z$ count ones. Its score is $W=H+K=2H+Z=2K-Z$. Return the higher-scoring tour from the binary $5/6$ algorithms for $H$ and $K$. Write subscripts $+$ and $-$ for separate maxima and minima. The two candidate scores give

$$
12A\ge10(H_++K_+)+2(H_-+K_-)-6R.
$$

Here $H_++K_+\ge M$. A tour minimizing $H$ satisfies $m\le2H_-+Z_+$, and one minimizing $K$ satisfies $m\le2K_- - Z_-$. Adding gives $2m\le2(H_-+K_-)+R$, proving the inequality. The stated endpoint follows by clearing denominators.

For example, take $100k$ cities with a distinguished set $X$ of $40k$ cities and a disjoint set $Y$ of $k$ cities. Give price two to all edges meeting $X$, one inside $Y$ and zero elsewhere. For $k\ge2$ the middle count ranges from zero to $k-1$, by interleaving or grouping $Y$. Grouping $X$ and interleaving $Y$ gives score $2(40k+1)$; separating the $X$ cities gives at least $160k$. Consequently $M-m\ge80k-2$ and the middle-count condition holds for every $k$.

## Verification

Run `python3 -B verify_record.py` with Lean 4.14.0 on `PATH` or its executable in `LEAN`. The finite checks exhaust the five-city binary masks and the five-city splicing incidence cases, then test both gap orientations and the equal-spacing estimate on larger instances using exact fractions. The Lean file checks the denominator-cleared splicing comparison, the spacing threshold, the interpolation step, and the two equal-spacing inequalities. The combinatorial construction and the binary oracle guarantees use their written proofs. [Verifier](verify_record.py) · [Lean certificate](Separated.lean)

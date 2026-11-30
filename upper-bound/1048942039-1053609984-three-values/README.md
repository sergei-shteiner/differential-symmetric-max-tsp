# A three-price ceiling of 1048942039/1053609984

If $P\ne NP$, no deterministic polynomial-time algorithm on the fixed three prices $0,158,255$ guarantees a differential ratio strictly greater than **$1048942039/1053609984$ (99.55695703%)**. Adding 255 to every edge gives the metric palette $255,413,510$ and adds the same constant to every tour. The previous ceiling for the class of all three-price instances was $2011564369/2020515840$ (99.55697101%) on $0,101,163$. The 252-contact graph and its certified pin sets are common to both reductions. [Previous record](../2011564369-2020515840-three-values/README.md) · [Word-by-word graph certificate](../8494602451-8530329600-two-values/CrossWordWitness.lean)

## Coupling two costs to the same boundary count

The two consistency circles have one marked gap in seven. Their terminal expansion increases from $163/101$ to $255/158$ at the same density of $7/2$ checkers per contact. Terminal expansion $\lambda$ means every cut crosses at least $\lambda$ wires per contact on its smaller side. We keep the cut selection, four-state circular word enumeration, bounds for zero-colored checkers, and small-cut argument of the earlier proof. The change concerns the number $A$ of ordinary crossing gaps on the first circle. [Period-seven cut argument](../87177447-87556096-three-values/README.md) · [Hypergeometric estimate and small cuts](../14520871599-14581760000-two-values/circles.md)

Write $s$ for the number of one-colored checkers on each circle, $y=A/s$, and $x=s/q$, where $q$ is the circle length. Consider a box $x\in[a,b]$, $y\in[l,h]$ in the earlier cover. The first circle uses a positive auxiliary price $u$ per ordinary boundary, so extracting a fixed value of $A$ contributes $u^{-sy}$. Let $A_2$ count ordinary crossings on the second circle. Given compatibility of the checker colors, its $A_2$ distinguished one-colored positions must avoid the first circle's $A$ such positions under a uniform bijection. Put $p=1-r$ for $0<r\le1-l$. The probability of avoidance is at most

$$ (s+1)\,r^{A_2}\exp\{s D_+(y,p)\},\qquad
D_+(y,p)=\begin{cases}
y\log(y/p)+(1-y)\log((1-y)/(1-p)),&y<p,\\
0,&y\ge p.
\end{cases} $$

For $y<p$, condition independent Bernoulli($p$) marks on having exactly $sy$ marks. Under Bernoulli($y$) this integer count is a mode and has probability at least $1/(s+1)$. The likelihood ratio at that count gives the displayed entropy term. For $y\ge p$, expose the images without replacement. Each allowed draw has conditional success probability at most $1-y\le r$. At $l=0$ the checker takes $r=1$. All uses of the logarithms below have positive arguments.

Both costs involve **the same $y$**. Their joint exponent per one-colored checker is $g(y)=D_+(y,p)-y\log u$. The entropy branch has second derivative $1/[y(1-y)]$ on its interior and derivative zero at $p$ before the linear term is added. The constant branch meets it with the same derivative. Thus $g$ is convex and its maximum on $[l,h]$ occurs at $l$ or $h$. This retains the correlation that was lost when the two terms were bounded separately.

The third coordinate $B/A\in[L,U]$ counts first-circle double zeros as in the previous certificate. With $f=la/(1-a)$ the second-circle discounts for a raw single and double are $1-Lf$ and $1-(1-U)f$. For a supplied tilt $\theta$, the first circle gives $\theta$ to each ordinary double zero and $u\theta^{-v}$ to each ordinary boundary, with $v=U$ if $\theta\le1$ and $v=L$ otherwise. This also works when $A=B=0$. Write $C$ for the two log spectral-radius bounds and the common cut tilt, already divided by seven. The remaining exponent is bounded throughout the box by checking its four endpoint pairs in

$$ C+x\,[g(y)-\log(z_1z_2)]+x\log x+(1-x)\log(1-x). $$

For each fixed endpoint $y$ this is convex in $x$. The certificate starts with all 10,808 leaves of the earlier cover. Some leaves use new rational parameters or a midpoint split in one coordinate. The 10,947 resulting closed boxes cover the domain. All 43,788 endpoint pairs have an upper bound of at most $-8432959/10^{15}$. The verifier also checks the separate small-cut inequality at $x\le10^{-7}$. The previous first-moment argument therefore gives the new expansion for all sufficiently large admissible sizes. At any fixed source accuracy the requisite finite templates can be found deterministically by enumeration. [Supplementary split and parameter data](circle_witnesses.txt) · [Rational interval verifier](verify_coupled.py)

## From the cut bound to every tour

Let $D=255$, $R=158$. Count rewards at twice the input prices so the local incidence charges are integers. A block on one sheet has 252 contacts and 882 checkers. Its honest budget is $H=252(9D+63R)=3086748$. Over $b$ blocks and $h$ sheets, any Hamiltonian tour of doubled reward $W$ supplies the local device observations. If $U$ counts odd signal hubs and $J$ counts inconsistent rails before majority rounding, the local device and incidence inequalities give $W+DU+RJ\le Hhb$. Rounding changes $c$ contacts, with $Dc\le RJ$ by the new expansion. Each changed contact affects at most one member of the independent pin set, so the total base pins $P$ under the one rounded assignment satisfy $hP\le U+c$. This bounds every tour by $W+DhP\le Hhb$. [Device accounting](../85145831-85524480-mixed-ports-three-values/wiring_budget.lean) · [Generic finite transfer](parametric_mixed.lean)

In a NO instance, $32768P\ge1757344 b-e$ with $e/b$ arbitrarily small at fixed source accuracy. In YES the same signed-source construction and high-girth assembly yield some tour of weight at least $(H-\xi)hb$ for any fixed $\xi>0$. The rational prices are constants, so opening the bounded number of short components and the vanishing fraction of long components still incurs arbitrarily small fractional loss. The minimum tour has nonnegative reward. A fixed differential ratio strictly above the limit below therefore separates YES and NO for sufficiently small positive source and assembly errors. [Source, gluing and strict separation](../2011564369-2020515840-three-values/README.md)

$$1-\frac{255\cdot1757344}{32768\cdot3086748}
=1-\frac{54917/258048}{9+63(158/255)}
=\frac{1048942039}{1053609984}.$$

## Reproduction

Run `python3 -B verify_record.py` in this directory with Python 3.10+ and Lean 4.14.0. The runner checks the rational cover, pin witnesses, finite transfer, physical tour sample, and axiom dependencies. The cut-counting and limiting complexity arguments use the written proofs above. [Reproduction](verify_record.py) · [Exact ceiling](coupled_bound.lean)

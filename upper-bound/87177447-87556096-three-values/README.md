# A three-weight ceiling of 87177447/87556096

Assuming $P\ne NP$, every fixed deterministic polynomial-time differential guarantee strictly above **$87177447/87556096$ (99.56753554%)** is impossible for symmetric Max-TSP with the three weights **$0,101,163$**. These instances also give the same upper bound for unrestricted weights. Adding 163 to every edge gives the metric palette $163,264,326$ and shifts every tour by the same total. The previous ceiling was $679671907/682622976$ (99.56768683%). The difference is 0.00015130 percentage points. The question of hardness below 99% remains open. [Previous three-weight result](../679671907-682622976-three-values/README.md)

Two parameters contribute to the improvement. The 336-edge parity graph gives 2,341,584 certified pins over 32,768 sign words, or $p=6969/32768$ per word and contact. The two consistency circles have one marked gap in seven as before. The terminal expansion rises from $121/75$ to **$163/101$**. The target uses middle-price fraction $101/163$ so that the cost of inconsistent contacts pays for the changed signs in the NO case. [336-edge parity graph](../696997416973-699924480000-two-values/README.md)

## Terminal expansion

Write $q$ for the number of checker vertices on each circle. For a violating cut maximizing $\lambda c-J$, choose a witness with a minimum number $s$ of one-checkers. Here $c$ is the smaller of the two contact colour classes and $J$ is the number of crossing wires. The local flip arguments hold for every $\lambda<2$. Set $x=s/q$. Count ordinary crossings in the first circle by $A$, and zero positions there incident to two ordinary crossings by $B$. Then $0\le2B\le A$. With $A>0$ the three coordinates to bound are $x,A/s,B/A$. At $A=0$ also $B=0$ and one may select the interval containing zero for the third coordinate. The case $s=0$ is covered by the isolated-contact argument. [Local flip proof](../90612209-91004928-three-values/README.md) · [Original circle proof](../14520871599-14581760000-two-values/circles.md)

Begin with each of the 1,119 original rectangles in the first two coordinates and the four previously certified $B/A$ intervals. Each refinement splits one coordinate interval at its exact midpoint. The two children cover the full parent, including the split point. For each leaf write $[a,b]$, $[l,h]$ and $[L,U]$ for its three intervals. The number of distinct first-circle zeros incident to an ordinary crossing is $Z=A-B$. Hence $Z\ge(1-U)A$ and $B\ge LA$. With $f=la/(1-a)$, each raw double in the second circle gets the old conditional discount $1-(1-U)f$, and each raw single gets $1-Lf$. [Original rectangles](../90612209-91004928-three-values/expansion_low.txt) · [Four intervals](../679671907-682622976-three-values/README.md)

For the first-circle transfer, let $\theta>0$ be the leaf's rational tilt and set $v=U$ for $\theta\le1$, $v=L$ otherwise. In both cases

$$
\theta^{B-vA}\ge1.
$$

This gives a factor $\theta$ at each first-circle zero with two ordinary crossings, and multiplies the former boundary price $u$ at each first-circle one with an ordinary crossing by $\theta^{-v}$. Using the lower endpoint $L$ when $\theta>1$ lets the same argument control leaves where many double positions are present. When refining $[l,h]$, replace the inherited second-circle boundary price $r$ by $r_0=\min(r,1-l)$ for $l>0$ and use $r_0=1$ for $l=0$. These values satisfy the hypotheses of the hypergeometric bound for the one-checkers. [Hypergeometric estimate](../14520871599-14581760000-two-values/circles.md#hypergeometric-estimate)

The transfer and probability argument now proceeds separately on each leaf. Both rational matrix bounds use one-sided enclosures of positive powers and logarithms. For a positive vector $w$ the checker proves $Pw\le Rw$ by rational arithmetic. For fixed leaf parameters the exponent is convex in $x$, so checking $a$ and $b$ bounds the whole interval. There are 10,808 leaves and 21,616 endpoints. The largest certified exponent is at most $-7104325/10^{15}$. This covers $10^{-7}\le x\le1/2$. The separate small-set estimate passes at $\lambda=163/101$ for $0<x\le10^{-7}$. The preceding random-bijection existence argument gives the expansion at all sufficiently large admissible sizes. Its finite-template search is deterministic for fixed source accuracy.

## Hardness calculation

The scaled honest budget per sheet and block is

$$
 H=336(12\cdot163+60\cdot101)=2{,}693{,}376.
$$

The weighted selector and the signed parity construction give the same all-tour loss implication. If $U$ counts odd hubs, $C$ changed contacts and $J$ disagreeing rails, the respective inequalities are $\text{sheets}\cdot\text{pins}\le U+C$, $163 C\le101 J$, and $163 U+101 J\le\text{loss}$. [Selector proof](../1621736621-1628741632-three-values/README.md) · [Signed parity construction](../696997416973-699924480000-two-values/README.md)

The limiting separation in normalized units is therefore

$$
  1-\frac{p}{12+60/(163/101)}
  =1-\frac{6969/32768}{12+6060/163}
  =\frac{87177447}{87556096}.
$$

For any claimed fixed ratio strictly above this value, choose the source and high-girth completeness errors sufficiently small relative to the strict margin. The reduction separates the corresponding hard YES and NO promises. Attainment of the displayed endpoint remains open. [Promise transfer](../679671907-682622976-three-values/README.md)

## Reproduction and proof scope

Run with Python 3 and Lean 4.14.0. Set the environment variable `LEAN` to the compiler executable if it is outside `PATH`.

~~~sh
python3 -B verify_record.py
python3 -B verify_record.py --circles-only
~~~

The refinement file lists a preorder tree only for root boxes that differ from the four original cases. Its header defines the rational leaf tilts. The circle verifier rejects gaps in the original coverage, missing children, unknown tilts, unused input trees, or any nonnegative endpoint bound. Floating-point work only proposes vectors for subsequent rational certification. [Refinement trees](circle_refinements.txt) · [Circle verifier](verify_circles.py)

The combined runner recomputes every pin count, the binary ceiling, the refined expansion and the combined fraction. It builds the Lean transfer together with the graph, weighted selector, joint flips and their dependencies, and checks the explicitly named public theorems for unapproved axioms. Lean verifies the rational tilt inequality in both endpoint cases after clearing denominators. It also verifies the numerical NO bound under the stated source, damage, expansion and physical hypotheses. The finite interval and matrix certificates run in exact Python arithmetic. The counting argument, template existence and complexity implication use the written proofs linked above. [Combined runner](verify_record.py) · [Lean transfer](refined_ternary.lean)

The combined run checked 21,616 ternary interval endpoints and audited 83 named Lean theorems across 12 modules. Of these, 21 use `Lean.ofReduceBool` transitively through native evaluation. All 83 passed the check for absence of `sorryAx`.

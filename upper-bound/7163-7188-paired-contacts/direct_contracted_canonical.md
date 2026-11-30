# Contracted unit-weight circles with alternating gaps four and five

There are two Hamiltonian orders on the same $q=9d/4$ checkers, with $d/2$ contacts placed on each circle, such that every cut crosses at least as many circle edges as there are contacts on the smaller contact side. This holds for all sufficiently large $d$ divisible by four. Using the [binary tour construction](marked_triangles.md), the differential ceiling is **$311/312$**. Using the marked three-price construction it is **$299/300$**.

Use the [two-circle model and small-set bound](direct_contracted.md). Each circle repeats gaps $4,5$ between marked edges. Continue to write $J$ for the number of transitions in the two underlying checker words, $T$ for the number of marked gaps touching a one-checker, $s$ for the number of one-checkers and $x=s/q$. Any counterexample has $J<d/2$ and $J<T$. The small-set proof still applies since gaps are at least four apart.

## A canonical witness

Among all cuts, including their assignments to the subdivision contacts, maximize the number of contacts on the smaller side minus the number of cut edges. Then minimize $s$. Complementing all labels preserves the first quantity, so $s\le q/2$. If any checker of colour one has at least two cut edges among its four incident circle edges, flip it to zero, keeping *all contact labels fixed*. The contact counts stay the same, its boundary size cannot grow, and $s$ decreases. This contradicts the choice of cut. Thus each one-checker sees at most one boundary edge. The edges adjacent to subdivision contacts are included in that argument.

In a single unmodified checker circle, call a transition ordinary if its gap has no contact. A one-checker cannot have two incident ordinary transitions. Let $A_i$ denote the number of one-checkers in circle $i$ with one incident ordinary transition. After identification, these two sets must be disjoint. Given the two checker words, their identical one-colour subsets have size $s$, and the random bijection of this colour is uniform. If $A_1/s\ge l$, the probability of disjointness is at most $(1-l)^{A_2}$. This follows by exposing the second set's partners without replacement. The conditioning only fixes the two words; canonicality is an extra necessary event charged by the displayed factor.

## Four-state transfer and finite certificate

Use states $(a,b)\in\{0,1\}^2$ for two consecutive core spins. A step to $(b,c)$ has weight zero if $b=1$ and both adjacent gaps are ordinary transitions. Otherwise it receives these factors:

* $z^c$ for the incoming bit, and $(\ell\mu)^{-[b\ne c]}$ for an underlying transition;
* $\mu$ if the new gap is marked and at least one of $b,c$ is one;
* $t$ if $b=1$ and exactly one adjacent ordinary gap changes colour.

Here $z,t>0$ and $\ell,\mu\ge1$. The weighted trace for a whole circle counts its canonical candidate words. Let $R_1,R_2$ bound the spectral radii of the nine-step products, using $(z_1,t)$ on circle one and $(z_2,1-l)$ on circle two. Cover the ratio $A_1/s$ by intervals $[l,h]$. Set $g=l$ if $t\ge1$ and $g=h$ otherwise. Then $t^{A_1}\ge t^{gs}$. The factor $(1-l)^{A_2}$ pays for disjointness. The earlier $\ell^{d/2-J}\mu^{T-J}$ tilt and $\binom qs$ denominator are unchanged. For fixed $x$ the expected number of these candidates is bounded by a polynomial in $q$ times $\exp(qF(x))$, where

$$F(x)=\frac{\log R_1+\log R_2}{9}+\frac29\log\ell-x\log(z_1z_2)-xg\log t-h_{\rm bin}(x).$$

For a nonnegative square matrix $P$, a positive vector $v$ satisfying $Pv\le Rv$ bounds every eigenvalue in modulus by $R$ using its weighted maximum norm. Its trace over a repeated block is at most $4R^{q/9}$. The [checker](direct_contracted_canonical.py) constructs both matrices with rational coefficients, checks positive bounding vectors, and verifies the nine-step trace directly against all $2^9$ checker words at test parameters. Its [29 rectangles](direct_contracted_rows.py) cover $[1/1000,1/2]\times[0,1]$. Since $F$ is convex in $x$, its endpoint values bound the whole rectangle. The largest upper bound over all 58 endpoints is at most $-3420/10^6$. The logarithm enclosures use a rational series with an explicit geometric remainder. Summing over the checker sizes and the finite list of ratio intervals proves the requisite probability $o(1)$ of any violating cut. The existence and polynomial uniformity argument is the same as in the linked two-circle proof.

With $3m$ source contacts there are $27m/4$ checker pairs. The binary compiler has $(27/4+3)8m=78m$ cities and asymptotic NO loss at least $m/4$. The marked three-price compiler has $2(8\cdot27/4+7\cdot3)m=150m$ reward slots and asymptotic NO loss at least $m/2$. These give the stated strict ceilings, independently of the random weighted bi-wheel premise.

There is a local size obstruction for the binary contact in this compiler. Assume four distinct ports, spanning paths with endpoints 01 and 23 in the two modes, a free clique at port 3, the triangle at port 2, and the binary half-edge deficit paying nearest-profile Hamming distance on only bits 0,1,2. The [enumerator](direct_binary_contact.py) excludes every such device on four through seven cities. Removing edges outside the two spanning paths can only decrease the set of applicable internal forests. Every spanning path joining a mixed top/bottom endpoint pair violates the zero-deficit inequality. After this filter there are only two surviving six-city path unions and ten seven-city unions; each fails the restricted inequality on a compatible forest. The result limits this local lemma and the specified ports.

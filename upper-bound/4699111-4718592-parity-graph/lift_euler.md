# Deterministic occurrence circles by successive replacements

There is an elementary deterministic construction with one occurrence circle per source variable and no checker variables. For every nearly satisfiable versus half-unsatisfiable regular three-variable parity gap, it produces a new regular repeated list of ternary tests with the following property. In YES every circle can be constant, with at most $\epsilon$ fraction of failed tests. In NO, every collection of occurrence words satisfies
$$
 C+J/2 \ \ge\ (1/22528-o(1))M,
$$
where $M$ is the final number of tests, $C$ counts failed tests and $J$ counts circle transitions. The error tends to zero with the input promise error. The bound is weaker than the [deterministic information-theoretic construction](chunks.md). Its separate benefit is an exact, inexpensive-in-soundness replacement for a *single* role, and identification of the penalty incurred by the next two replacements. The method does not establish the gap of the instance-wide random ordering.

## Putting the source in three parts

Start with regular Max-E3-LIN2 with distinct variables in each equation. YES has failure fraction at most $\epsilon$. NO has failure fraction at least $1/2-\epsilon$ for every assignment. In the signed notation let $P(x)=\sum_e b_e x_{e_1}x_{e_2}x_{e_3}$, with $x_i,b_e\in\{-1,1\}$. The assignment $-x$ reverses the sign of $P(x)$, hence $|P(x)|\le2\epsilon m$ in NO. The bound extends to $[-1,1]^V$ by multilinearity and independent random sign rounding. Regular sources with arbitrarily large fixed degree can be used. [Chlebík and Chlebíková, Theorem 1](https://link.springer.com/article/10.1007/s10878-020-00659-0)

Put a separate copy of the variable set in each of three parts. Replace each equation by all six assignments of its three variables to the three parts, keeping its right-hand side. Completeness is unchanged. The normalized score is the symmetric trilinear form $T(x,y,z)$ with $T(x,x,x)=P(x)$. The signed polarization identity
$$
 48 T(x,y,z)=\sum_{\eta\in\{-1,1\}^3}\eta_1\eta_2\eta_3
     P(\eta_1x+\eta_2y+\eta_3z)
$$
implies $|T(x,y,z)|\le(27/6)2\epsilon m$: divide each argument of $P$ by three before applying the cube bound. Therefore the tripartite failure fraction in NO is at least $g=1/2-9\epsilon/2$. Each variable copy has the same degree $d$. In the following, $m$ denotes the number of *tripartite* equations.

## One role without any random choice

First allow only the occurrences of the first part to have varying bits. For each first-part variable take its $d$ incident clause slots as vertices of a complete directed graph with a loop at every vertex. An Euler circuit produces a circle of $d^2$ slots: each original slot occurs $d$ times and every ordered pair of slots occurs as a successive pair exactly once. Repeat every clause $d$ times and attach its first occurrence to these $d$ positions. The other two parts still use one bit per original variable throughout all copies.

Once the other two parts have fixed labels, each slot $e$ at a first-part variable has a target bit $t_e$ to satisfy its equation. Let $p$ be the fraction of ones in these $d$ targets. The target sequence on the Euler circle has exactly $2d^2p(1-p)$ switches. For any actual local tape with $f$ mismatches and $j$ switches, the target has at most $j+2f$ switches, by the triangle inequality at both edges incident to each mismatched position. Consequently $f+j/2\ge d^2p(1-p)$. A single globally consistent bit for this variable can achieve exactly $d\min(p,1-p)$ errors in the original slots. Since $p(1-p)\ge\min(p,1-p)/2$, some global assignment to this part has original error at most $2(C+J/2)/d$, with the other two fixed. In particular the resulting NO gap is at least $g/2$ per repeated clause. The local value at $1/2$ switch price is tight for a fixed target tape: choosing the target tape itself attains half its switch count.

This result works without expanding either of the two other parts. If their local CSP representations have already been rounded to fixed bits, it works conditional on those rounded labels as well.

## Equal-copy Euler replacement for the other roles

Fix $D=32$. On the $n$ incident clause slots of each variable of a new part, choose a balanced directed multigraph with in/out degree $D$ such that every cut crosses at least $(D/2)\min(s,n-s)$ arcs in both directions combined. A deterministic constant precomputation for all required $n$ is justified below. It has an Euler circuit and each slot occurs $D$ times in the induced cyclic order. Repeat each current ternary equation $D$ times. Replace every previously created occurrence slot in a circle by a contiguous group of $D$ slots, one for each equation copy. Global variables of parts not yet processed continue to have one bit.

To map an arbitrary resulting assignment back one step, set every group in a previously created circle to its majority. A nonconstant group has at least one internal transition, so the total changed positions are at most $(D/2)J_{\rm old}$, where $J_{\rm old}$ is their total circle variation **before** resetting them. Choosing one occurrence of the majority in every group gives a subsequence of the old-role words, hence the previous instance's variation $J_{\rm prev}$ on those circles is at most $J_{\rm old}$. Write $C^*$ for the number of failed tests after the resets; then $C^*\le C+(D/2) J_{\rm old}$.

At each new-part variable, every repeated slot now has a fixed target bit from the other two parts. Write $f_{\rm prev}$ for the least number of original tests a single bit can fail. The Euler target tape's variation is at least $(D/2)f_{\rm prev}$ by the cut property. Again it is at most $j_{\rm new}+2f^*$. Summing produces a previous-stage assignment satisfying
$$
 (D/4) C_{\rm prev} \le C+(D/2)J_{\rm old}+J_{\rm new}/2.
$$
For any previous-stage coefficient $B$, this implies
$$
 (D/4)(C_{\rm prev}+B J_{\rm prev})
 \le C+(D/2+(D/4)B)J_{\rm old}+J_{\rm new}/2 .
$$
The test count increased by exactly $D$. Thus the gap fraction for this potential loses a factor of four at each of the last two steps. The coefficients progress from $B_1=1/2$ to $B_2=20$ and $B_3=176$. The final NO inequality is $C+176J\ge(g/32)M$. As $C+J/2\ge(C+176J)/352$, this gives $g/11264$ and the claimed limiting $1/22528$. All choices preserve a globally constant YES assignment and the original failed-test fraction.

## Uniform existence of the finite Euler graphs

Use $D$ independent uniformly random permutations as arc layers. For a fixed set $S$ of size $s\le n/2$, put $x=s/n$. A violating cut requires more than $3Ds/4$ arcs with tail in $S$ to have head in $S$: outgoing and incoming cut sizes are equal. Each permutation samples $s$ heads without replacement. The probability that any prescribed $j$ distinct heads land in $S$ is at most $x^j$. Expanding the moment generating function as a sum over subsets of successes therefore bounds it by $(1-x+xe^t)^{Ds}$ for $t\ge0$. At $x\le1/2$ take $e^t=3$ to bound the per-set probability by $(2/3^{3/4})^{Ds}$.

If $n/16\le s\le n/2$, $\binom ns\le(16e)^s$. The product decays geometrically in $s$, since $16e(2/3^{3/4})^{32}<1$ (even $e<3$ suffices). If $s<n/16$, the union bound over subsets of internally landing heads instead gives a bound $[e2^{32}x^{23}]^s$ after summing over all sets of size $s$. At $x\le1/16$ its base is below one, and the bound tends to zero for each fixed $s$. Dominated convergence proves that the probability of any violating cut tends to zero. A suitable graph exists for all sufficiently large $n$. Its positive cut lower bound and balanced degrees imply the existence of a single Euler circuit.

At each fixed promise accuracy, all pre-replacement variable degrees and copy counts are constants independent of input length. Choose the regular source sufficiently large initially, enumerate permutations and check all cuts at the finitely many sizes, and use the first successful template deterministically. Large fixed preprocessing time suffices.

## Extent of the result

The obstruction to retaining the one-class value is the treatment of earlier roles during later splitting. For example a contiguous group of $32$ copies can have sixteen zeros followed by sixteen ones with one internal transition. Thus the rounding coefficient $16$ is attained by a single group. A solution retaining the randomized quantitative gap must avoid this local worst-case conversion or offset it with joint consistency information. The existence of a gap for a random sequence alone supplies a randomized reduction with one-sided error; the deterministic constructions above and in the linked block method do not use that inference.

[Lean 4.14 verification](lift_euler.lean) covers the switch inequality on every finite nonempty cyclic tape, the conditional Euler cut estimate, and the two numerical recurrence steps. The existence of the templates, the tripartite gap transfer and the attachment of clause copies are proved above. [The finite checker](lift_euler.py) also checks representative Euler circuits, the polarization formula and the constants.

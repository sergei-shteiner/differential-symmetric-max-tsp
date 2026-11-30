# A quarter-distance barrier for a weighted one-socket matching test

Let $k$ optional terminal vertices encode a word $S\subseteq[k]$. A graph can have any number of private vertices $P$ that must be covered. On the subgraph induced by $P\cup S$, score a word by its maximum perfect-matching weight; infeasible words have score $-\infty$. Edge rewards may be arbitrary rationals, and a credit for selecting a terminal can be included on each of its incident edges. Let $H$ be the greatest score over all words and $\mathcal D$ the set of words earning $H$.

**Theorem.** If $\mathcal D$ supports a distribution in which each coordinate is one with probability $1/2$, then for a uniform word $U$,
\[
                   \mathbb E\,d_H(U,\mathcal D)\le k/4 .
\]
The number of private vertices and the size of their edge weights are unrestricted. No independence between pairs of honest coordinates is required. The constant is tight for balanced distributions: disjoint terminal pairs joined by edges, with no private vertices and all rewards zero, realize all unions of pairs. A fair pair costs $1/2$ in expectation to repair.

### Reduction to transversal rank

First arrange that the zero word earns $H$. One may translate by any optimal word. To complement inclusion of a particular graph terminal, turn it into a private vertex and introduce its replacement optional terminal with a single weight-zero edge to it. Presence of the new terminal deactivates the original one, whereas absence forces the original terminal to participate exactly as before. This preserves the optimized scores under translation, the balanced law, and uniform Hamming distance.

Multiply weights by a common denominator. Form the Tutte skew matrix $T(t)$ with independent edge indeterminate $x_e$ times $t^{w_e}$ at edge $e$, using opposite signs in opposite positions. Work over rational functions in the $x_e$ and $t$. In the Pfaffian of a principal submatrix the different perfect matchings have distinct $x$-monomials. Consequently its highest $t$-degree equals the optimum matching weight on those vertices, and it vanishes precisely when there is no matching. [Tutte, The Factorization of Linear Graphs](https://web.eecs.umich.edu/~pettie/matching/Tutte-factorization-of-linear-graphs.pdf)

Because the zero word is optimal, $T[P]$ is invertible and its Pfaffian has degree $H$. Let $A(t)$ be the skew-symmetric Schur complement of this private block. For even $S$,
\[
 \operatorname{Pf} A(t)[S]
  =\pm\operatorname{Pf} T(t)[P\cup S]/\operatorname{Pf}T(t)[P].
\]
This follows by eliminating the private block with a unit determinant block-triangular congruence. The quotient has degree at most zero, and degree zero exactly on the optimal signatures. Applying this to $S=\{i,j\}$ shows that every entry of $A(t)$ has a finite limit at $t=\infty$ in the rational function field of the edge indeterminates. Set $A=\lim A(t)$. Pfaffians are polynomials in the entries, so $S\in\mathcal D$ exactly when $A[S]$ is nonsingular. Odd $S$ are singular and infeasible by parity.

Consider the linear matroid of the $2k$ columns of $[I\mid A]$. A word $S$ chooses the $A$ column of each index in $S$ and the identity column of each other index. Write $R(S)$ for the rank of this transversal. Eliminating the chosen identity columns gives
\[
                 k-R(S)=|S|-\operatorname{rank}A[S]=d_H(S,\mathcal D).
\]
For the last equality note that a skew-symmetric matrix of rank $r$ contains a nonsingular principal submatrix of order $r$: pivot on a nonzero skew $2\times2$ principal block and apply induction to its skew Schur complement. Deleting $|S|-r$ coordinates therefore reaches an optimal word. Conversely changing one selected column changes transversal rank by at most one.

### Uniform transversal rank

Let $X$ be a basis sampled from the balanced optimal-word distribution. Each ground element belongs to $X$ with probability $1/2$. Thus every subset $B$ of the $2k$ columns satisfies $|B|/2=\mathbb E|B\cap X|\le\operatorname{rank}B$. Edmonds's matroid partition theorem gives a partition into two independent sets. Both are bases because the total size is $2k$ and the matroid rank is $k$. [Edmonds, Minimum Partition of a Matroid Into Independent Subsets, Theorem 1](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf)

First retain every one of the $2k$ ground elements independently with probability $1/2$. The retained subset $Y$ of the first basis has mean size $k/2$. Conditional on $Y$, choose $k-|Y|$ elements of the second basis extending it to a basis. Half of this extension survives in expectation, independently of $Y$. Hence expected rank is at least $3k/4$.

Independently at each socket pair replace the two independent coin flips by selection of exactly one of its columns with equal probabilities. Conditional on all choices outside that pair, the change in expected rank is
\[
 [r(B+e)+r(B+f)-r(B)-r(B+e+f)]/4\ge0
\]
by rank submodularity. After all replacements the selected columns form a uniformly random transversal. Its expected rank is at least $3k/4$, proving the theorem.

### Consequences for local cut-code designs

For the cut space of the complete graph on $n$ labels, $k=\binom n2$ and there are $2^{n-1}$ codewords. A uniform word has mean distance $(1/2-o(1))k$ to this code. For example for fixed $\delta>0$ the probability that any codeword is within $(1/2-\delta)k$ is at most $2^{n-1}\exp(-2\delta^2 k)$. In contrast, the theorem bounds the mean distance to the optimal signatures of any one-socket weighted matching test accepting all cut words at its ceiling by $k/4$. Consequently any robustness functional bounded above by the cost of changing input symbols at unit price cannot inherit the full cut-code distance through such a test. Exact matching recognition also fails independently of private size for $n\ge4$: with even maximum-weight signatures, the rank argument gives a feasible weight-two principal submatrix whenever there is a nonempty feasible set, whereas a nonempty cut in $K_n$ has weight at least $n-1$.

A fixed-degree or degree-two factor test is included if internal cycles are permitted and each active input consumes one degree slot. Give a city of required degree $b$ exactly $b$ private clone vertices. For each internal edge $uv$ create two paired placeholders, one adjacent to all clones at $u$ and the other to all clones at $v$. Matching the placeholders to each other omits the original edge. Matching them to clones selects it; assign its reward to one end's clone edges. An active optional terminal consumes one clone at its city. This is an exact weighted matching encoding of the stated factor problem.

For upper bounds on degrees instead of exact degrees, add a dedicated zero-reward filler for each clone allowed to remain unused; make all fillers mutually adjacent at zero reward. An unused clone consumes its own filler. All remaining fillers can be paired after adjoining one optional parity socket to the filler clique when needed. For a binary linear honest code, the required extra parity (an affine function of the word parity) is constant or balanced. In the constant case fix that choice; the $k/4$ bound applies to a subset of the original optimal signatures. In the balanced case apply the theorem on $k+1$ coordinates and project back: projecting cannot increase distance, so the bound is $(k+1)/4$. This reasoning assumes all honest words attain the common global score ceiling, including after the factor-to-matching translation. A forest test capable of charging a completed internal cycle can evade the argument.

The [finite checker](cut_code.py) independently optimizes all matchings on small graphs, identifies their maximum-score terminal support and measures exact distances on the cube. Its examples include genuinely different edge prices.

If dropping a no-cycle condition preserves both the ceiling $H$ and the honesty of the codewords, the theorem bounds the cost of restoring this condition as well. Suppose all counted internal and external credits are nonnegative and the positive internal graph has girth $g$. For a nearest optimal relaxed word remove a minimum-priced edge from each cycle of its internal degree-two witness. This leaves a compatible forest without changing its terminals and costs at most $H/g$. A local soft loss bounded by unit-price input changes plus this forest deficit is therefore at most $k/4+H/g$ in expectation (or $(k+1)/4+H/g$ in the parity-socket case). This statement concerns the local certificate and requires a separate global completeness/assembly argument for any proposed tour construction.

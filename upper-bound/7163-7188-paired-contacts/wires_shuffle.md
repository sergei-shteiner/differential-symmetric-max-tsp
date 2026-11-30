# A randomly ordered occurrence circle

One circle per variable suffices for a weaker complexity implication with a concrete threshold. For each fixed $\alpha>127043/127500\approx99.64157\%$, a deterministic differential $\alpha$-algorithm for symmetric three-weight Max-TSP would put SAT in coRP and imply $NP=coNP$. The reduction below samples instance-wide occurrence orders. A deterministic choice with this guarantee is open. This does not yield a $P=NP$ hardness theorem. Random degree reduction in related CSPs also leads to a randomized complexity premise. [Trevisan, STOC 2001](https://lucatrevisan.github.io/pubs/stoc01.pdf)

## Compiler with unsigned variable activity

Begin with a bounded-occurrence three-variable XOR instance in the standard YES/NO half-gap. Retain its original bits on the occurrence circles. The equations may have either right-hand side. If necessary interchange both right-hand sides and complement all variable values, so that at most half of the equations have right-hand side zero. Repeat every equation the same large constant number of times. Write $m$ for the number of equations after repetition, $v$ for the number of variables occurring, and $d_i$ for the occurrence counts. Repetition makes both $v/m$ and $m^{-1}\sum_i\log(d_i+1)$ arbitrarily small for fixed source accuracy. Place the occurrences of each variable in independently uniformly random order around its own circle. [Håstad gap as stated by Karpinski, Lampis and Schmied, Theorem 2](https://arxiv.org/pdf/1303.6437#page=8)

Make one six-city weighted contact for each of the $3m$ occurrences. Its active mode uses its two circle legs; its idle mode uses a signal socket and a free terminal. Each is a local device of budget eight. Circle edges pay one. In a right-hand-side-one clause, put the ordinary reward-two triangle on its three signal sockets. [Contact and local certificates](transfer_weighted.md)

For a right-hand-side-zero clause add a fourth socket $u$ with a private leaf $w$. Give $uw$ reward two, and make the four clause sockets a clique of reward-two edges. Credit one unit of each used clique edge to each endpoint's device. The private two-city device observing $z$ clique edges at $u$ earns $2[uw]+z$. If $uw$ is used, $z$ is at most one; otherwise $z$ is at most two. In all cases
\[
 2[uw]+z+[z\text{ even}]\le3.
\]
It thus supplies a stably odd extra signal at budget three. The total ceiling $H$ is known from the instance, and $H\le(24+3/2)m$.

With coherent global bits a satisfied clause has even many idle signals including the additional dummy when present. Pair them with clique edges. In each failed clause all but one can be paired. Use the private $uw$ edge in every possible case. The active circles close into at most $v$ cycles. Cut one unit circle edge from each and join all paths by arbitrary edges. Thus YES always has reward at least $H-\epsilon m-v$ for every sampled order. For an arbitrary tour the weighted contact decoder gives occurrence bits. If $C$ clauses fail and $J$ adjacent occurrence bits disagree, the local Hamming accounting, with the dummy inequality above when appropriate, gives
\[
                      H-W\ge C+J/2.
\]
Indeed a failed clause has odd predicted parity across its clique sockets, whose actual parities sum to even. Its distinct erroneous signal or dummy supplies one unit. A circle disagreement consumes an erroneous circle port of weight $1/2$.

## Entropy bound using the original NO promise

Fix a binary word on each occurrence circle, and let $p_i$ be its one-fraction. Under the random placements the labels seen by the distinct occurrences have the distribution of independent Bernoulli variables with site parameters $p_i$, conditioned on exactly $d_i p_i$ ones at variable $i$. For each variable this conditioning event is the modal outcome of the binomial law, hence has probability at least $1/(d_i+1)$. Before conditioning, different clauses use disjoint occurrence variables and are independent.

Let $q_e$ be each clause's failure probability in the independent law. The same clause marginal arises when one independent Bernoulli bit is drawn per original variable and shared across its occurrences: a clause has three distinct variables. Hence the NO promise implies $m^{-1}\sum_e q_e\ge1/2-\epsilon$. For $a>1$, by independence and concavity of $\log$,
\[
 \mathbb E[a^{-C}]\le \prod_i(d_i+1)\,[1-(1/2-\epsilon)(1-a^{-1})]^m
\]
in the conditioned random-placement law. This bound applies to every fixed word profile without enumerating its type counts.

For a cyclic word its first bit and choice of the locations at which the bit changes determine it. Thus the sum of $a^{-J/2}$ over all profiles is at most $2^v(1+a^{-1/2})^{3m}$. A union bound with the preceding exponential moment gives
\[
 \Pr\{\exists\text{ profile with } C+J/2\le\kappa m\}
 \le 2^v\prod_i(d_i+1)
 \left[a^\kappa(1+a^{-1/2})^3
 (1-(1/2-\epsilon)(1-a^{-1}))\right]^m.
\]
For $a=256$ and $\kappa=457/5000$, the bracket at $\epsilon=0$ is strictly below one. The [integer checker](wires_shuffle.py) raises the exact rational expression to power 5000. Choose sufficiently small source error and sufficiently large fixed repetition to absorb both prefactors. With probability tending to one, a NO instance then has every tour below $H-\kappa m$.

The strict comparison $\alpha>1-\kappa/(51/2)=127043/127500$ separates the rewards for small enough $\epsilon$ and $v/m$. Random NO error can be bounded by $1/2$, while YES always succeeds. Composing a hypothetical approximation algorithm with the deterministic SAT-to-gap reduction and this random ordering would therefore put SAT in coRP. Since coRP is contained in coNP this implies $NP=coNP$, and by complementation also $RP=NP$. These consequences do not establish $P=NP$.

## A deterministic grouped lift and its obstruction

For each original variable create $n$ clone labels. Replace every clause with the $n^3$ triples of clone labels. Put each clone's occurrences contiguously on its variable's circle. For assignments constant on each clone block the NO gap is preserved exactly by the independent-marginal argument: the lift evaluates the full product of the three empirical marginals. For arbitrary occurrence profiles the block length of variable $i$ is $d_i n^2$ if $d_i$ denotes its degree before this lift. Rounding a nonconstant block to its majority may cost half its length while encountering a single internal transition. This elementary estimate deteriorates with the lift size.

When the positions inside each clone block are grouped by original clause, the proposed deterministic replacement has an explicit failure. Use $x\oplus y\oplus z=0$ and $x\oplus y\oplus z=1$. Any global or block-constant assignment fails half the $2n^3$ lifted equations. Put $y=z=0$ and, at each occurrence of $x$, use the bit requested by its own equation. This passes every lifted equation. Its sole nonconstant variable has $n$ blocks with one zero-run and one one-run each, hence only $2n$ circle transitions. Use the canonical contact paths for these occurrence bits and join all compatible circle legs. Each transition omits credit $1/2$ at its active endpoint, and every clause can be paired. After joining the paths the reward is at least $H-n-O(1)$. The enumeration is in the same [checker](wires_shuffle.py). This example also works after taking disjoint copies of the two-equation system. It rules out grouping the local types in this manner; it leaves interleaved deterministic orders open.

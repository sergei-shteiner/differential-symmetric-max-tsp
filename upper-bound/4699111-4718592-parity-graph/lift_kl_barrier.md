# A layout-independent obstruction for affine KL bounds

Consider the following proof strategy for checker-free occurrence circles. Each original equation is reproduced equally often. For any actual occurrence tape, $Q_e$ records the empirical three-bit joint law over the copies of equation $e$. The comparison law $P_e$ is the product of the three whole-variable circle marginals. Write $M$ for the number of copied tests, $J$ for all circle transitions, and $\bar D$ for the mean of $D(Q_e\Vert P_e)$ over original tests. A universal affine information estimate of the form
$$
\bar D\le A+\lambda J/(2M)
$$
followed by one exponential tilt of the failure indicator is used in the [interleaved-block proof](chunks.md). The bound here applies to any order of occurrences, any clause permutations, and any choice of the two constants in that proof form.

## Tapes that depend only on the original slot

Assign an independent $\operatorname{Ber}(p)$ bit to each original incidence $(v,e)$ and use this bit at all of its copies. For each $e$, $Q_e$ is a point mass. If $\widehat p_v$ is the fraction of ones among the original slots of $v$, summing the divergence contributions from those slots gives exactly $d_v h(\widehat p_v)$, where $h$ is natural binary entropy and $d_v$ is the original occurrence count. Summing over variables gives $\bar D=\sum_v d_v h(\widehat p_v)/m$, with $m$ the number of base clauses.

For a degree $d$ variable,
$$
 h(p)-\mathbb E h(\widehat p)=\mathbb E D(\mathrm{Ber}(\widehat p)\Vert\mathrm{Ber}(p))
 \le \frac{\mathbb E(\widehat p-p)^2}{p(1-p)}=\frac1d.
$$
The inequality is the elementary bound of relative entropy by chi-squared divergence obtained from $\log t\le t-1$. Two consecutive physical positions using distinct original slots disagree with probability $2p(1-p)$. If their original slot is the same they never disagree. There are $3M$ circle adjacencies in total. For average original degree $\bar d=3m/v$ this forces
$$
 A \ge \max\{0,\;3(h(p)-1/\bar d)-3\lambda p(1-p)\}.
$$
The zero lower bound follows separately from constant tapes. For unbounded average degree the $1/\bar d$ term vanishes.

## Quantitative ceiling on this proof strategy

For the NO failure threshold approaching $1/2$, the exponential tilt of the failure indicator estimates the potential $C/M+J/(2M)$ from below by
$$
 \frac{\log(2/(1+e^{-\lambda}))-A}{\lambda}.
$$
Even replacing the logarithm by its larger limit $\log2$, combining the two necessary bounds on $A$ gives
$$
 \kappa \le \frac{\log 2\,p(1-p)}{h(p)-1/\bar d},\qquad 3(h(p)-1/\bar d)>\log2 .
$$
Indeed the resulting upper bound on $\kappa$ increases up to $\lambda=(h(p)-1/\bar d)/(p(1-p))$ and decreases thereafter. In the large-degree limit $p=1/16$ yields $\kappa<7/40$. Already for $\bar d\ge32$, $p=1/8$ yields $\kappa<9/40$. The [integer checks](lift_kl_barrier.py) verify both strict comparisons. Consequently an affine-KL-plus-single-tilt certificate cannot yield the necessary $\kappa>0.24$ for a sub-99% result in the standard compiler with $H\ge24M$, including on arbitrary high-degree regular source families. This concerns the proof method. It leaves open smaller gains, right-hand-side-sensitive estimates, and different bounded-degree sources or compilers.

## Degree-one clause lifts

A perfect matching of three clone clouds cannot replace the universal mixing premise used in the proof. If the common cloud size is a multiple of four, partition its matched tuples into four equally large classes indexed by independent bits $a,b$. Give the matched vertices values $a$, $b$, and $a\mathbin{\mathsf{xor}}b$, respectively. Each cloud marginal is balanced while the joint parity is always zero, an additive discrepancy of exactly $1/2$ from the product distribution. The number of circle transitions of this construction depends on the ordering and must be accounted for globally. Expander relations provide mixing for arbitrary coordinate subsets, but allow multiple incidences of a clone, which would have to represent a single consistent bit at all those tour sockets. [Kun, Definition 5 and Lemma 13](https://arxiv.org/pdf/0706.1701)

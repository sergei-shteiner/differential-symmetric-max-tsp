# A three-price hardness ceiling of 283815437/285078528

If $P\ne NP$, every fixed deterministic polynomial-time differential guarantee strictly greater than **$283815437/285078528$ (99.55693226%)** is impossible for symmetric Max-TSP on the fixed prices $0,57,92$. This gives the same ceiling for the class of all three-weight inputs and for unrestricted symmetric rational weights. Adding 92 to every off-diagonal weight gives the metric prices $92,149,184$ and adds $92n$ to every tour on $n$ cities. The previous ceiling was $1048942039/1053609984$ (99.55695703%) for the three-weight class. [Previous proof](../1048942039-1053609984-three-values/README.md)

## A sharper certificate for the same circles

The two consistency circles each have one contact in every seven gaps and share checkers under a bijection. The density is $7/2$ checkers per contact. The terminal expansion increases from $255/158$ to $92/57$. The difference is $1/9006$. This step uses the preceding convexity argument coupling the entropy cost of avoiding a boundary and the cost of extracting its count. The counts, discounts, four-endpoint test on each box, and asymptotic first-moment implication are proved there. [Coupled cut bound](../1048942039-1053609984-three-values/README.md#coupling-two-costs-to-the-same-boundary-count)

The certificate starts with the same 10,808 original leaves. It uses 2,044 rational parameter vectors and 7,739 binary splits, for 18,547 final boxes. For each box the verifier bounds two positive matrix products and uses directed rational intervals for logarithms and powers. Across all 74,188 endpoint pairs the exponent is at most $-3767680/10^{15}$. It also verifies the small-cut bound below $x=10^{-7}$. The strict negative exponent and the separate small-cut bound give the claimed expansion for sufficiently large admissible sizes. [Certificate](circle_witnesses.txt) · [Exact verifier](../1048942039-1053609984-three-values/verify_coupled.py)

## Transfer to arbitrary Hamiltonian tours

Use $D=92$ for a signal and $R=57$ for a rail in the doubled-reward accounting. A sheet has 252 contacts and 882 checkers per block. The honest reward budget per block is $H=252(9D+63R)=1113588$. For $h$ sheets and $b$ blocks a tour of doubled reward $W$ and its local counts obey $W+DU+RJ\le Hhb$, where $U$ counts odd hubs and $J$ counts rail disagreements. Majority rounding changes $c$ contacts with $Dc\le RJ$. For the independent pins of the resulting source assignment, $hP\le U+c$, so $W+DhP\le Hhb$ for every tour. The signed-source NO bound gives $32768P\ge1757344b-e$, for arbitrarily small fixed $e/b$. In YES, assembly gives a tour of reward at least $(H-\xi)hb$ for arbitrarily small fixed $\xi>0$. The minimum tour reward is nonnegative. Choosing both errors sufficiently small for the proposed fixed ratio gives the strict exclusion above. [Every-tour accounting and YES assembly](../1048942039-1053609984-three-values/README.md#from-the-cut-bound-to-every-tour) · [Physical and source hypotheses in Lean](../1048942039-1053609984-three-values/parametric_mixed.lean)

$$
1-\frac{92\cdot1757344}{32768\cdot1113588}
=\frac{36328375936}{36490051584}
=\frac{283815437}{285078528}.
$$

## Reproduction

From this directory run the following command with Python 3.10+ and Lean 4.14.0. The environment variable `LEAN` can select the compiler.

```sh
python3 -B verify_record.py
```

The runner checks the rational circle cover, the 32,768 signed words, selector and wiring samples on 145,152 physical cities, and the Lean specialization of the conditional NO theorem. The source hardness, probabilistic existence of the circles, assembly of the YES tour, and the complexity implication have written proofs. The certificate file has SHA-256 digest `b11e9d36d01e08963b1798a9f0e4bbcfe23b89f0e6c1eded158b92382a356072`. Use `--circles-only` to check the circle certificate separately. [Runner](verify_record.py) · [Lean bound](refined_bound.lean)

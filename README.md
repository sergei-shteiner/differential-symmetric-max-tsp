# Differential approximation bounds for symmetric Max-TSP

How far from the shortest tour toward the longest can a polynomial-time algorithm guarantee to travel? This repository gives written proofs of **every fixed differential guarantee below 80% for arbitrary rational edge weights**, and **$5/6$ (about 83.33%) for two weights**, including the endpoint. In the other direction, a reduction using only weights 0, 96 and 155 gives a conditional hardness ceiling of **$7648544581/7682605056$**, approximately **99.55665%**, assuming $P\ne NP$.

[Read the four-page research note (PDF)](overview.pdf) · [Algorithmic records](lower-bound/README.md) · [Hardness records](upper-bound/README.md)

## A 75.1% guarantee verified end to end in Lean

For arbitrary symmetric rational weights, one deterministic algorithm returns a Hamiltonian tour of weight at least $m+0.751(M-m)$, where $m$ and $M$ are the minimum and maximum tour weights. Lean proves both this inequality and a polynomial bound on the same computation in the stated bit, word, and list cost model. This exceeds the published $3/4$ differential guarantee of Amano and Makino by **0.1 percentage points**. The proof includes its own factor solver and works for any number of distinct weights. [Amano and Makino (2025)](https://doi.org/10.1016/j.tcs.2025.115435) · [Lean theorem](lower-bound/4-5-minus-epsilon-all-values/Differential751Verified.lean)

The implementation enumerates tours below a fixed cutoff of approximately $2.35\times10^{53}$ cities, so that branch is practical only for very small inputs. The research note explains the algorithm, its cost model, and how to reproduce the kernel audit and executable tests. [Research note and verification command](lower-bound/4-5-minus-epsilon-all-values/OrdinaryFallbackLocal.md)

## Problem and current results

The input is a complete undirected graph on at least three cities with a rational weight on every edge. Every feasible solution is a Hamiltonian cycle, visiting each city once and returning to its start. Write $m$ and $M$ for the least and greatest weights of these cycles. A deterministic algorithm achieves differential ratio $\rho$ if its output $T$ satisfies, on **every** input,

$$ w(T)\ \ge\ m+\rho(M-m). $$

If the shortest tour weighs 100 and the longest 200, a 79.9% guarantee promises at least 179.9. When $M=m$ every tour qualifies. Adding the same constant to every edge preserves the differential guarantee.

| Input class | Deterministic polynomial-time guarantee | Conditional hardness ceiling |
| --- | --- | --- |
| Exactly two distinct weights | **$5/6$**, including the endpoint | **$52274218043/52494336000$** ≈ 99.58068% |
| Exactly three distinct weights | **Every fixed $\rho<4/5$** | **$7648544581/7682605056$** ≈ 99.55665% |
| Arbitrary rational weights | **Every fixed $\rho<4/5$** | **$7648544581/7682605056$** ≈ 99.55665% |

The constructive statements include 79%, 79.9% and 79.99% on unrestricted inputs. Each target has its own fixed parameters. The exact fractions in the last column exclude every **strictly larger** ratio under $P\ne NP$. The three-weight reduction uses a fixed palette, so it also establishes the unrestricted ceiling. Adding 155 to each edge makes that palette metric. The binary ceiling also extends to the equally spaced metric palette $2,3,4$. [Binary algorithm](lower-bound/5-6-two-values/README.md) · [General algorithm](lower-bound/4-5-minus-epsilon-all-values/README.md) · [Binary hardness](upper-bound/52274218043-52494336000-two-values/README.md) · [Three-weight hardness](upper-bound/7648544581-7682605056-three-values/README.md) · [Palette embedding](upper-bound/485-486-three-price-embedding/hardness.md)

## Results against the literature

| Source | Result and comparison |
| --- | --- |
| [Monnot, Paschos and Toulouse (2003)](https://doi.org/10.1016/S0377-2217(02)00222-9) | Differential $3/4$ for binary weights. A positive affine transformation covers any pair of rational values. |
| [Amano and Makino (2025)](https://doi.org/10.1016/j.tcs.2025.115435) | Differential $3/4$ for general symmetric weights. This is the strongest published general differential guarantee we found in the literature reviewed through 30 November 2026. |
| [Berman and Karpinski, Theorem 2](https://eccc.weizmann.ac.il/report/2005/069/revision/1/download/) | Ordinary $6/7$ on zero–one Max-TSP. The binary $5/6$ and three-price clique results use this algorithm. |
| [Dudycz, Marcinkowski, Paluch and Rybicki](https://arxiv.org/abs/1512.09236) | Ordinary $4/5$ for nonnegative symmetric Max-TSP, meaning $w(T)\ge (4/5)M$. This algorithm is an input to the transfer theorem here. |
| [Monnot (2002), Proposition 3.4](https://doi.org/10.1016/S0020-0190(01)00287-3) | Differential hardness ceilings of $649/650$ on six consecutive values and $741/742$ for binary weights. |
| [Liu, Spalding-Jamieson and Zheng (2026 preprint), Theorem 1.1](https://arxiv.org/html/2611.09421v1) | Ordinary $(1,2)$-Min-TSP hardness $2639/2634$. Reversing the binary objective gives the comparable **derived** differential ceiling $2629/2634$ ≈ 99.81017%. |

For the last conversion, complementing binary rewards turns a differential maximization guarantee $\rho$ into a minimization tour of cost at most $m+(1-\rho)(M-m)$. On costs 1 and 2, $M-m\le n\le m$, giving an ordinary minimization factor of at most $2-\rho$. The cited preprint uses an earlier tour-normalization argument. Frei et al. identify a connectivity issue in related TSP hardness proofs. The comparison above reports the preprint's theorem with that dependency. [Preprint, Appendix A](https://arxiv.org/html/2611.09421v1#A1) · [Frei et al., discussion of prior work](https://arxiv.org/html/2502.18541v1#S1)

## Reading the record

**Algorithmic progress.** The first binary algorithm attained $4/5$. The $5/6$ result decomposes the closed graph using a minimum bipartite vertex cover. It compares a tour constructed around a high-price clique with a tour that inserts the clique into selected gaps of a core tour. For arbitrary weights the successive thresholds were $7/9$, $32/41$, and $4/5$, each approached from below. The first two proofs use a weighted triangle-free 2-matching approximation scheme. The final proof uses a capacitated linear program, a random layered path cover to bound the shortest centered tour, and a deterministic repair of the ordinary algorithm's output. It proves more generally that ordinary and differential symmetric Max-TSP have the same **supremum** of deterministic polynomial-time approximation ratios. The worst-case running times grow quickly as the target approaches $4/5$. [Chronology with proofs](lower-bound/README.md) · [Transfer theorem and finite parameters](lower-bound/4-5-minus-epsilon-all-values/README.md) · [Triangle-free 2-matching scheme](https://arxiv.org/abs/2603.09144)

**How close one algorithm gets to 80%.** The guaranteed deficit for one polynomial algorithm fell first from $O(n^{-1/6})$ to $8/(5\sqrt n)+O(1/n)$, then to $16/(5\sqrt{5n})+O(1/n)$. A further comparison with a tour from the weighted triangle-free 2-matching scheme brings the leading coefficient below **0.721** for a fixed choice of precision. At one million cities its finite guarantee is **79.9276%**, rounded down. A second algorithm attains **exactly 80%** on all rational inputs in $2^{O(\sqrt n\log n)}$ times a polynomial in their bit length. [Square-root rate and exact subexponential algorithm](lower-bound/4-5-inverse-square-root-all-values/README.md) · [Sharper finite formula](lower-bound/4-5-mean-tour-all-values/README.md)

**Three-weight subclasses.** If the larger of the two adjacent price gaps is at least $2779/5=555.8$ times the smaller, $4/5$ is guaranteed for every placement of the three prices. For example, on prices $0,1,2000$ the guarantee is $3095/3756$, about 82.40%. A separate $6/7$ guarantee applies when the lower price gap is at least the upper one and a clique component of the minimum-price edges contains at least half the cities, up to a fixed additive deficit. These are restrictions on different features of the input. [Price-spacing theorem](lower-bound/4-5-three-values-separated-prices/README.md) · [Large-clique theorem](lower-bound/6-7-three-values-large-minimum-clique/README.md)

**An exact endpoint with unboundedly many prices.** If the cities split into two equal parts with every crossing price at least every within-part price, the ratio $4/5$ is attained for arbitrary rational prices. A polynomial test finds such a partition if it exists. With three prices, if all high edges cross and all low edges stay within a part, the same proof reaches $6/7$ for every spacing of those prices. Both statements allow a fixed additive imbalance. [Exact transfer on a separated cut](lower-bound/4-5-all-values-separated-cut/README.md)

**An exact endpoint after LP centering.** A second polynomial-time test applies to arbitrary rational prices. Subtract the vertex prices of a capped degree-two linear program and clip negative edges to zero. The algorithm attains $4/5$ if the remaining positive edge weights can be approximated by sums of nonnegative vertex charges within an explicit error budget. It also attains $4/5$ if every positive 2-matching leaves sufficiently many edge slots unused. The first test accepts a family with arbitrarily large cliques of negative centered edges and unbounded ratios between positive prices. [Both tests, the family and the proof](lower-bound/4-5-all-values-positive-incidence-costs/README.md)

**Hardness progress.** The reduction maps a signed Boolean constraint problem to a tour instance. A nearly satisfying assignment yields a long tour. Conversely, every tour decodes to local choices, and inconsistent choices cost tour weight. The chronological records improve the efficiency of enforcing consistency and the number of discrepancies that can be charged independently. The latest construction joins two 504-contact tests. Across 2,048 parity patterns, the two separate copies certify a total of 439,432 independently chargeable odd vertices. Joining the copies raises the count to 439,441. Fourteen further endpoint exchanges raise it to 439,490. The higher count lowers both hardness ceilings. [Chronology with exact constants](upper-bound/README.md) · [Final gap calculation](upper-bound/7648544581-7682605056-three-values/README.md)

Can a polynomial algorithm attain **exactly 80%** on arbitrary weights? Can a three-weight reduction give a ceiling **strictly below 99%**? Both questions remain open here. The project claims are research manuscripts with partial formalizations.

## Reproducing the results

Use **Python 3.10+ and Lean 4.14.0**. The root `lean-toolchain` pins Lean for `elan`. From a checkout, put the matching `lean` on `PATH` and run the following commands. The commands below use only Python's standard library and Lean core/Std. The upper-bound runners can take several minutes while verifying rational interval certificates and compiling Lean.

```sh
python3 -B lower-bound/4-5-minus-epsilon-all-values/verify_record.py
python3 -B lower-bound/4-5-inverse-square-root-all-values/verify_record.py
python3 -B lower-bound/4-5-mean-tour-all-values/verify_record.py
python3 -B lower-bound/4-5-all-values-separated-cut/verify_record.py
python3 -B lower-bound/4-5-all-values-positive-incidence-costs/verify_record.py
python3 -B lower-bound/4-5-three-values-separated-prices/verify_record.py
python3 -B lower-bound/6-7-three-values-large-minimum-clique/verify_record.py
python3 -B lower-bound/5-6-two-values/check.py
python3 -B lower-bound/5-6-two-values/check_refined.py
python3 -B lower-bound/5-6-two-values/check_majority.py
lean --trust=0 lower-bound/5-6-two-values/BinaryClique.lean
python3 -B upper-bound/52274218043-52494336000-two-values/verify_record.py
python3 -B upper-bound/7648544581-7682605056-three-values/verify_record.py
```

For the earlier exact binary $4/5$ algorithm, the finite test uses **NumPy and NetworkX**. Its formal graph proof uses a built Mathlib `v4.14.0` checkout at commit `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`. With `lake` and `lean` on `PATH`, run these from the repository root. Each historical result links its own reproduction procedure. [Mathlib setup](upper-bound/2449-2454-wheel/README.md#reproducing-the-verification)

```sh
python3 -B lower-bound/4-5-two-values/algorithm_binary_check.py
python3 -B upper-bound/2449-2454-wheel/check.py /path/to/mathlib4 --target algorithm_ore
```

| Check | What it establishes |
| --- | --- |
| General lower bound | Lean checks the capped dual, finite layer moments, endpoint inequalities and final error budget. Python checks 100 exact LP certificates, 80,628 tour shifts and the path joins and repairs. The full tour construction, oracle use and polynomial runtime also rely on written arguments. |
| Inverse-square-root rate | The checkers exercise 7,876 minimum forests and both tour repairs. Lean verifies weighted counting, endpoint charges and the finite guarantee. The extension of the rotation argument to fractional edge weights and the subexponential algorithm use written proofs. |
| Earlier exact binary $4/5$ | The Lean modules verify the graph-closure and exchange arguments. Finite tests exercise the reconstruction of tours. The ordinary solver and the full contraction procedure are used through their mathematical specifications. |
| New binary and three-price lower bounds | Each record gives its finite tests, Lean statements, and external dependencies. The binary $5/6$ proof also gives $9/10$ when its computed clique contains at least half the cities. The binary $5/6$ and the three-price clique $6/7$ proofs use published ordinary approximation algorithms. The price-spacing theorem uses the new binary differential guarantee. |
| Positive-incidence endpoint | Lean checks the degree-charge bounds, the two endpoint comparisons and the budget for an infinite family. Python checks the inequalities, path joins and family parameters. LP support, path rotations and the ordinary approximation use the written proofs. |
| Latest upper bounds | The runners check witnesses for all 32,768 signed words, the finite circle estimates and the numerical threshold inequalities. The three-weight runner also checks 5,303 local observations and explicit tours on 580,608 cities. The combined Lean audit covers 140 public theorems. Twenty historical statements rely on native evaluation. The 27 key graph, word and reduction declarations in the final audit pass with kernel checking and no native-evaluation dependency. Source hardness, existence of consistency templates, YES construction and the final complexity implication use the written proofs. |

The two top-level directories contain the histories, manuscript proofs, Lean modules and finite checkers. Result directory names give the fraction and the weight class or construction. Early families group related strict improvements under the strongest record in that family. The directory indexes give their order and point to each underlying proof. The note can be rebuilt with `latexmk -pdf overview.tex` using TeX Live. [LaTeX source](overview.tex)

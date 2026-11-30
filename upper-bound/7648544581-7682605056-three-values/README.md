# A three-price ceiling of 7648544581/7682605056

For symmetric Max-TSP with edge weights $0,96,155$, every fixed deterministic polynomial-time differential guarantee strictly above **7648544581/7682605056 (99.55665461453%)** implies $P=NP$. This lowers the previous ceiling by 0.00005850880 percentage points and also applies to arbitrary rational weights. Adding 155 to every edge gives metric prices $155,251,310$ and preserves the differential guarantee. [Previous ceiling](../273162467-274378752-three-values/README.md)

## The 1,008-contact block

The binary companion constructs a connected graph with 336 parity checks per side, starting from two relabelled copies of the previous graph. Each of its 1,008 contacts joins two checks. Summed over the 2,048 syndromes, the maximum number of independent odd checks rises from 439,432 for separate copies to 439,490. Since each syndrome occurs sixteen times, the uniform pin mass is 7,031,840 over all 32,768 words. Each pin counts an odd check whose error can be charged independently of the other chosen pins. [Graph and matching witnesses](../52274218043-52494336000-two-values/README.md) · [All 21 strict improvements and exact three-price ceilings](../52274218043-52494336000-two-values/HISTORY.md)

## Why the estimate applies to every tour

Use the period-seven wiring and the mixed-contact construction. In doubled accounting units each contact contributes $9D+7R$ to the honest reference and each checker contributes $16R$, with $D=155$ and $R=96$. There are 1,008 contacts and 3,528 checkers per block per sheet, hence a reference of $H=1008(9D+63R)=7,502,544$. For an arbitrary tour let $U$ count odd local predictions and $J$ count rail disagreements. At least $DU+RJ$ is lost from the reference. Majority rounding changes $c$ contacts and $Dc\le RJ$ by the certified terminal expansion. One changed contact touches at most one independently selected odd check, so the loss covers $D$ times the rounded pin count. The signed NO promise bounds that count below by its uniform mean up to the source error. [Physical charge](../85145831-85524480-mixed-ports-three-values/README.md) · [Expansion certificate](../1912139129-1920651264-three-values/README.md)

The YES tour approaches the honest reference and the minimum tour reward is nonnegative. For each fixed ratio strictly above the displayed quotient there is a positive gap, allowing all error parameters to be fixed before the input size varies. This yields the conditional hardness statement. [Source reduction and choice of parameters](../1048942039-1053609984-three-values/README.md)

$$1-\frac{155\cdot7{,}031{,}840}{32{,}768\cdot7{,}502{,}544}=\frac{7648544581}{7682605056}.$$

## Verification

Run `python3 -B verify_record.py` with Lean 4.14.0 on `PATH` or in `LEAN`. The runner checks the graph chronology and pin witnesses, replays the period-seven rational interval certificate and verifies the local charge on 5,303 possible contact observations. It also checks 25 explicit Hamiltonian tours on 580,608 cities. The general every-tour argument uses degree and parity inequalities, with its inventory and finite numerical specialization in Lean. The conversion of an arbitrary physical tour into the formal observation, the source theorem, template existence and YES construction rely on the written proofs. [Runner](verify_record.py) · [Inventory and tour bound](paired_mixed_1008.lean) · [Finite-error specialization](lifted_ternary.lean)

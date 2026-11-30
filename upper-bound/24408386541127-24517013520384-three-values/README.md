# A three-price hardness ceiling of 24408386541127/24517013520384

If $P\ne NP$, no deterministic polynomial-time algorithm for symmetric Max-TSP with edge prices $0,1225513,1978021$ has a fixed differential guarantee strictly above **$24408386541127/24517013520384$ (99.55693225373194%)**. This ceiling also applies to the three-weight and unrestricted rational-weight classes. Adding 1978021 to every edge gives metric prices $1978021,3203534,3956042$ and preserves the differential ratio. The decrease from the previous three-weight ceiling is $54917/1719693376929792$, about $3.19\times10^{-9}$ percentage points. [Previous ceiling](../283815437-285078528-three-values/README.md)

## Reusing the circle certificate

The period-seven terminal expansion increases from $92/57$ to $1978021/1225513$, a difference of $1/69854241$. The certificate reuses every split and numerical witness from the preceding round. The verifier evaluates the matrix products, powers and logarithms at the new expansion. On 18,547 boxes covering the 10,808 starting leaves, all 74,188 endpoint pairs have exponent at most $-190729/10^{15}$. For $x_{\min}=10^{-7}$ and $s=2\lambda/(12-5\lambda)$, the small-cut inequality follows from the separate rational upper bound

$$\log\frac{8}{5(1-x_{\min})}+(1-s)\log x_{\min}+s\log(6/s)<-0.77484.$$

Together these checks imply the claimed terminal expansion at sufficiently large admissible sizes by the period-seven counting argument. [Numerical table](../283815437-285078528-three-values/circle_witnesses.txt) · [Circle argument](../1048942039-1053609984-three-values/README.md)

## Transfer to tours

Put $D=1978021$ and $R=1225513$. The 252-contact block has honest doubled-reward budget $H=252(9D+63R)=23942396016$. The every-tour inequality, majority rounding with $Dc\le RJ$, and the signed-source pin moment give the ceiling below.

$$1-\frac{D\cdot1757344}{32768H}
=\frac{781068369316064}{784544432652288}
=\frac{24408386541127}{24517013520384}.$$

The source error and YES tour assembly loss can both be made arbitrarily small for each proposed fixed ratio above this value. The generic reduction gives the complexity conclusion. The specialization in Lean proves the finite NO inequality, the ratio arithmetic and strict improvement. [Every-tour reduction](../1048942039-1053609984-three-values/README.md) · [Lean specialization](retuned_bound.lean)

## Reproduction

Run `python3 -B verify_record.py` with Python 3.10+ and Lean 4.14.0. Set `LEAN` to select the compiler. The runner verifies the inherited table's SHA-256, rechecks every box and the small cuts, enumerates the signed-word and pin witnesses, tests physical wiring at the new prices on 145,152 cities and rebuilds the Lean dependencies in a fresh directory. It audits both generic and all five specialized theorems. Use `--circles-only` for the rational circle verification. [Runner](verify_record.py) · [Directed logarithm bounds](fixed_log.py)

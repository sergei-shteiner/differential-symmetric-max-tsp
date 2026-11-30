# A three-price hardness ceiling of 579833237/582414336

Assuming $P\ne NP$, every differential guarantee strictly above **$579833237/582414336$ (99.556827701439%)** is impossible for a deterministic polynomial-time symmetric Max-TSP algorithm on prices $0,262,423$. The ceiling applies to three-valued and unrestricted symmetric instances. Shifting every price by 423 gives the metric palette $423,685,846$. Compared with the [preceding ceiling](../826590001-830269440-three-values/README.md), the decrease is 54917/535405178880 in differential ratio.

The 252-contact graph and the tour reduction are inherited. The same ordinary-single penalty works with finer intervals for the marked fraction. The certificate uses 325 additional midpoint splits. The strengthened argument certifies terminal expansion $423/262$. The rational checker covers 18,872 final boxes and 75,488 endpoint pairs. It uses the correction on 13,845 boxes and finds a uniform upper bound $-468032/10^{15}$ on the exponent. The small-cut argument covers the region below $10^{-7}$. [Three-stage depletion proof](../826590001-830269440-three-values/ordinary-singles.md) · [Certificate](marker_423_262.txt)

For the signal half-price $D=423$ and rail half-price $R=262$ the per-sheet honest budget is $252(9D+63R)=5118876$. The unchanged uniform witness sum is 1,757,344 pins over 32,768 words. Hence the limiting ceiling is $1-D\cdot1757344/(32768\cdot5118876)=579833237/582414336$. The strict threshold allows the source error and YES cycle-opening loss to fit within the required separation. [Every-tour transfer](../1048942039-1053609984-three-values/README.md) · [Lean price specialization](marked_bound.lean)

## Reproduction

Run `python3 -B verify_record.py --circles-only` for the rational expansion proof or `python3 -B verify_record.py` for the full check with Lean 4.14. A full run checks the pin witnesses, 5,303 local contact states, and 25 physical tours on 145,152 cities. The finite-population sampling proof, source reduction, and assembly use the linked combinatorial arguments. [Runner](verify_record.py)

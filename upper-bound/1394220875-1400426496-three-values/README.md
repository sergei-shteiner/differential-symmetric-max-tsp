# A three-price hardness ceiling of 1394220875/1400426496

Assuming $P\ne NP$, every fixed deterministic polynomial-time differential guarantee strictly above **$1394220875/1400426496$ (99.55687635033%)** is impossible for symmetric Max-TSP on the prices $0,70,113$. This also bounds the full three-weight and unrestricted rational-weight classes. The shift by 113 gives metric prices $113,183,226$ with the same differential ratio. The preceding ceiling was $135731273/136335360$. The decrease is $54917/158548285440$ in the ratio, about 0.0000346374 percentage points. [Previous ceiling](../135731273-136335360-three-values/README.md)

## Two ranges of the marked crossing count

Let $N$ be the number of zero checkers on each circle and $C$ the set of first-circle zeros incident to two raw crossings, exactly one ordinary. In the lower range $|C|/N\le471/500000$, apply the extraction factor with tilt $33/50$ in the first circle. In the upper range $|C|/N\ge471/500000$, every second-circle single ordinary crossing at a zero must avoid these extra positions under the checker bijection. The two ranges cover every pair of words. The positive transfer matrices sum the two cases with their respective factors. This specializes the proof of the preceding record to a different cutoff and tilt. [Marked-crossing proof](../135731273-136335360-three-values/marked-zeros.md) · [Rule file](marker_113_70.txt)

At terminal expansion $113/70$ the rational calculation checks all 18,547 boxes of the inherited period-seven table. It evaluates the extra rule in 12,825 boxes. The maximum over 74,188 distinct endpoint pairs is at most $-25477346/10^{15}$. The separate small-cut estimate covers $0<x<10^{-7}$, with logarithmic upper bound below $-0.76817$. Together the strict bounds imply the claimed expansion for sufficiently large admissible circles. [Inherited table](../283815437-285078528-three-values/circle_witnesses.txt) · [Exact verifier](../135731273-136335360-three-values/verify_marked.py)

## Every-tour bound and reproduction

The block has 252 contacts, 882 checkers, and honest doubled-reward budget $H=252(9\cdot113+63\cdot70)=1367604$. Every tour gives the local incidence and pin inequalities of the period-seven reduction. With expansion $113/70$, each majority change is paid for by rail disagreements. The signed-word pin moment gives the limiting ceiling

$$1-\frac{113\cdot1757344}{32768H}=\frac{1394220875}{1400426496}.$$

For any fixed ratio strictly above this fraction the source and YES assembly errors can be made small enough to separate the two cases deterministically in polynomial time. The physical construction, source theorem and assembly use the written proof. Lean verifies the finite conditional NO inequality, the specialized fraction, and its strict improvement over the previous bound. [Every-tour transfer](../1048942039-1053609984-three-values/README.md) · [Lean specialization](marked_bound.lean)

## Reproduction

Run `python3 -B verify_record.py` here with Python 3.10+ and Lean 4.14.0. The runner verifies the circle table, the 32,768 signed words, physical wiring at the new prices on 145,152 cities and the Lean dependencies. Use `--circles-only` for the rational cut checks or set `LEAN` to choose the compiler. [Runner](verify_record.py)

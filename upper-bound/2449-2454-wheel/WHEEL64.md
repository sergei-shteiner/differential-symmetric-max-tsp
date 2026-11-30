# A single-cycle amplifier of density 32/5

For the complete symmetric maximum TSP, a polynomial algorithm guaranteeing any fixed differential ratio above **2449/2454** implies P=NP. The input weights in the reduction are binary. The corresponding ordinary symmetric (1,2)-TSP minimisation bound is **2459/2454**. This is a computer-assisted research proof using the fixed-occurrence PCP and tour gadget interface in [Liu, Spalding-Jamieson and Zheng, Appendix A](https://arxiv.org/html/2611.09421#A1). See the [literature audit](priority.md) for the comparison.

## The new restriction on witnesses

Put $m=27r$ checkers on one circle and subdivide five gaps per period, with successive spacings $(6,5,6,5,5)$. Each subdivision introduces a contact, hence $d=5r$ contacts and $32r$ vertices. Take even $r$ and add a uniformly random perfect matching on the checkers. A matching edge parallel to a circle edge counts separately until simplicity is imposed.

If there is a cut with fewer crossing edges than the number of contacts on either side, hold its contact colours fixed and choose checker colours minimizing its boundary. This remains a violating cut. Each checker has three incident edges. A checker with at least two crossing edges could switch colour and strictly reduce the boundary, so every checker has at most one crossing incident edge. Complement all colours if needed so that the number $s$ of selected checkers is at most $m/2$.

Let $j$ denote the number of ordinary (unsubdivided) circle edges with differently coloured endpoints. In a minimizing cut these $j$ edges have distinct endpoints on each side, and none of those endpoints can also lie on a crossing matching edge. The condition only uses checker colours. If the ordinary crossing edges share an endpoint the witness is impossible. This argument needs no tie-breaking rule. Related minimal-cut arguments for wheel amplifiers appear in [Chlebík and Chlebíková, Section 3](https://pure.port.ac.uk/ws/portalfiles/portal/15622588/Small_Occurrence_post_print.pdf).

For a fixed checker subset of size $s$, condition the random matching on having $b$ crossing edges. Their two sets of endpoints are independent uniform $b$-subsets of the two sides. For any chosen sets of endpoints the number of completions is $b!(s-b-1)!!(m-s-b-1)!!$, including the convention $(-1)!!=1$. Each side avoids its $j$ forbidden endpoints with probability at most $(1-b/s)^j$ or $(1-b/(m-s))^j$. To see this, expose the forbidden endpoints successively; conditional on avoiding all previous endpoints, the fraction of eligible positions that are safe can only decrease. Impossible selections have probability zero. In the following application both side sizes are positive.

Set $\beta=1/64$. For $b\ge\beta m$ the two factors per ordinary crossing multiply to at most
$$
1-\frac{b(m-b)}{s(m-s)}\ \le\ (1-2b/m)^2\ \le\ (1-2\beta)^2=961/1024.
$$
Here $b\le s\le m/2$ and $s(m-s)\le m^2/4$. Thus a high-crossing matching that can witness a minimum cut gains a factor $\gamma^j$ in the first moment, with $\gamma=961/1024$. In the other regime $b<\beta m$ multiply the matching moment by the upper bound $v^{b-\beta m}\ge1$, where $0<v\le1$.

## Bounding all cut sizes

When $s=0$ there is no violation. For $0<s/m\le10^{-4}$ the entire [small-set counting proof for the previous wheel](../497-498-alternating-wheel/WHEEL.md#small-checker-sets) applies verbatim: it uses only the total number of checkers and a spacing of at least five. Its total failure probability tends to zero.

For the remaining sizes write $x=s/m$. Choose $u=t^4\in(0,1)$, $h=k/4$ with $k\in\{0,1,2,3,4\}$, and $y,z>0$. In the plain regime take $v=\gamma=1$. For a low-matching row take $v\le1$ and $\gamma=1$; for a high-matching row take $v=1$ and $\gamma=961/1024$. As in the [original derivation](../497-498-alternating-wheel/WHEEL.md#remaining-checker-sets), a deficient cut contributes more than one to the tilted sum since $\min(c,d-c)\le hc+(1-h)d/2$ for any contact count $c$. Maximising the circle factor over contact colours and attaching the extra high-regime factor to ordinary crossings gives
$$
A=\begin{pmatrix}1&zu\gamma\\u\gamma&z\end{pmatrix},\quad
B=\begin{pmatrix}1&zt^{4-k}\\t^{4-k}&zt^{-k}\end{pmatrix},\quad
P=\prod_{g\in(6,5,6,5,5)} BA^{g-1}.
$$
In the high regime the probability penalty applies conditional on $b$. Thus it multiplies the matching moment before summing over $b$; dropping the remaining restriction on $b$ gives an upper bound. In the low regime the tilted matching polynomial is $(1+2uvy+y^2)^{m/2}$ and the prefactor is $v^{-\beta m}$. The original derivation yields the exponent
$$
F(x)=\frac{\log L}{27}-\frac{5(4-k)}{216}\log u
       +\tfrac12\log(1+2uvy+y^2)-x\log(zy)
       +x\log x+(1-x)\log(1-x)-\beta\log v ,
$$
where a positive vector $a$ certifies $Pa\le La$. The probability at each size in a given regime is at most $2(m+1)\exp(mF(x))$. At fixed parameters $F$ is convex in $x$. Thirteen rational rows cover both matching regimes throughout $[10^{-4},1/2]$. The largest certified endpoint upper bound, rounded upwards, is $-228/10^6$. Summing at most two regime bounds at each size proves that the probability of any macroscopic witness tends to zero. The [rational Python checker](wheel64.py) and [Lean integer certificate](Wheel64.lean) independently verify the numbers. Lean checks both complete interval coverings and strict negativity at all 26 endpoints.

Simplicity holds simultaneously with expansion for some matching for every sufficiently large even $r$. Only $m-d$ ordinary circle edges can be duplicated. A particular such edge occurs in the matching with probability $1/(m-1)$, so the probability of simplicity is at least $(d-1)/(m-1)$, which tends to $5/27>0$. The fixed wheel can be found by finite search independently of the source instance size.

## The threshold

Use the fixed-occurrence MAX-E3-LIN-2 gap and the symmetric tour gadgets in the cited Appendix A. Choose the occurrence count $d$ a sufficiently large multiple of ten. The $3E$ occurrences of $E$ ternary equations need $3E/d$ wheels. A wheel has $32r$ circle equalities and $27r/2$ matching equalities per $5r$ contacts. Thus $m_2=273E/10$, and the number of cities is
$$
N=8m_2+27E+3(3E/d)+1=(1227/5+9/d)E+1.
$$
The cut property makes majority rounding repair at least as many equalities as there are changed contacts. Each occurrence belongs to precisely one ternary constraint. Hence the number of violated equations cannot increase during rounding. The tour encoding sends $u$ violations to cost at most $N+u$; a tour of cost $N+u$ decodes with at most $u$ violations. Change the edge costs $c$ into nonnegative rewards $2-c$. On a YES instance some tour earns at least $N-e$. On a NO instance every tour earns at most $N-E/2+e$, for the source error allowance $e$.

For a fixed rational $p/q>2449/2454$, a differential solver earns at least $(p/q)(N-e)$ in the YES case. This lies strictly above the NO ceiling as soon as $2(q-p)N+2(p+q)e<qE$. Choose $d\ge360q$ above the PCP and wheel size thresholds, $E\ge40q$, and source error fraction at most $1/(80q)$. The strict integer margin $5q-2454(q-p)\ge1$ and these choices imply the required separation. Finitely many smaller inputs can be solved exactly. A real guarantee strictly above the threshold also gives a rational guarantee strictly above it. For ordinary minimisation the limiting gap is $1+(1/2)/(1227/5)=2459/2454$.

The decision inequality, explicit slack and city count are checked in [GapDecision.lean](GapDecision.lean). The statement about all finite collections of clauses and wheels given expansion is checked in [HybridRounding.lean](HybridRounding.lean). The [final Lean theorem](MainTheorem.lean) constructs the wheel with no expansion assumption and verifies the promised-gap decision for every regular XOR input, using the cited tour-gadget size and encode/decode interface. The formal construction takes periods divisible by 64 so that the matching cutoff is an integer. This supplies all sufficiently large multiples of 320 as occurrence counts. The final theorem chooses a source error of $1/(160q)$ and at least $480q$ occurrences, which discharges the integer error and minimum-size requirements automatically for each nonempty input. See the [verification status and reproduction commands](README.md) for the precise boundary between this result and the external PCP, gadget and complexity theorems.

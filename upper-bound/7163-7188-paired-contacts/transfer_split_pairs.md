# Binary rewards attain the same 7163/7188 hardness ceiling

For all fixed $\alpha>7163/7188$, a deterministic polynomial-time differential $\alpha$-approximation for symmetric Max-TSP with binary rewards implies $P=NP$. For ordinary symmetric metric $(1,2)$-Min-TSP this construction excludes every ratio strictly below $1+25/7188$ under $P\ne NP$. It uses the [independently certified eight-gap contracted-circle source, $c=599/1000$](transfer_split_medium.md).

## Two ternary occurrences per contact

Take an instance of the regular signed parity gap with $M$ original equations, global right-hand side one, and $k$ positive and $k$ negative occurrences of each variable. Fix a sufficiently large odd constant $t$. For each original equation create $2t$ indexed copies $A_i,B_i$, with $i\in\mathbb Z/t\mathbb Z$. All copies use the original variables and signs. Let $m=2tM$. For each position $j\in\{0,1,2\}$ of each original equation and each $i$, the two occurrence slots $(A_i,j)$ and $(B_{i+j},j)$ now share one contact on the appropriate signed circle of their variable. The contact ports leading to these two clauses will be called 2 and 3, respectively. This pairs every occurrence precisely once and gives $3m/2$ contacts. Each original variable has $kt$ contacts of each sign, so its contracted amplifier at spacing eight has $8kt$ checker sites. Over all variables there are $6m$ checker sites.

Use the [eight-city selector](transfer_rails.md) with all nine internal edges of reward one for every contact and every checker site. A checker has the two rail pairs $(0,1)$ and $(2,3)$ for complementary occurrences. At a contact, $(0,1)$ is the rail pair, and $(2,3)$ are the two separate clause signals. Each rail connection between adjacent sites has reward one. Each indexed equation gives one rewarded triangle on its three assigned signal ports. Every remaining edge in the complete graph has reward zero. There are $8(6m+3m/2)=60m$ cities.

## Completeness

An honest variable assignment chooses the usual spanning selector path in each device. Its active circle closes up and its idle contacts each have a path from signal 2 to signal 3. For a fixed original equation the set of idle positions is identical in all $2t$ copies. For zero or one idle positions, use no triangle edges. For two or three, pick the same two positions $j,k$ in every copy and use their triangle edge there. If the original clause is satisfied, there are zero or two idle positions and every signal receives its required edge. If it fails, one signal per indexed copy remains unpaired. In each gadget the spanning path has seven rewarded edges. A potential extra unit per device comes from two incident external rewarded edges, each counted with half its reward. Thus an unsatisfied indexed equation costs exactly $1/2$ of this budget at its unpaired signal.

For two chosen positions $j,k$, follow the lifted signal connections from $A_i$ along $j$ to $B_{i+j}$, then along $k$ to $A_{i+j-k}$. Since $j-k$ is $\pm1$ or $\pm2$ and $t$ is odd, this single orbit covers all $2t$ copies, giving at most one idle cycle per original equation. Any third idle position in a failing equation gives separate paths. There is also one active circle cycle per source variable. Consequently breaking at most $v+M$ rewarded edges leaves a spanning collection of disjoint paths. They can be joined into a tour of the complete graph. If at most $\epsilon M$ original clauses fail, the resulting tour has reward at least $60m-v-M-\epsilon m/2$. Here $M/m=1/(2t)$ and $v/m=3/(4kt)$ can be made arbitrarily small with fixed constants.

## Soundness

Split each external reward equally between its ends. At a checker, the external degree vector $s$ is binary. At a contact, the two circle ports count zero or one edge and each signal can independently use zero, one or two edges in its own triangle. Write $b_i=s_i\bmod2$. If the internal rewarded forest is $F$, its local score is $S=|F|+\sum s_i/2$. The [selector enumeration and Lean theorem](transfer_rails.lean) cover all 81 degree vectors in $\{0,1,2\}^4$ and give a canonical profile with Hamming error at most $16-2|F|-\sum s_i=2(8-S)$. At a checker it decodes opposite values for the two rails. At a contact it predicts both clause signals idle or both active. Both predicted signals are now genuinely used by their respective clauses.

Let $J$ be the number of local circle disagreements and $f$ the number of failing indexed equations. Each failed circle equality consumes a discrepancy at one of the two rail ports. Each failed parity equation consumes a distinct signal discrepancy since the three actual degree parities of its own triangle have even sum. Therefore $f+J\le 2(60m-W)$ for any tour of reward $W$.

For each variable, rounding its contacts to a common spin in the signed gauge changes at most $cJ$ contacts in aggregate by the contracted cut theorem. Each changed contact affects at most two indexed equations. If the source is NO, every consistent assignment fails at least $(1/2-\epsilon)m$ of the copied equations, so
$$
(1/2-\epsilon)m\le f+2cJ\le 2c(f+J)\le 4c(60m-W).
$$
Hence the limiting shortfall per equation is at least $1/(8c)$, and the limiting NO-to-YES ratio is $1-1/(480c)=7163/7188$. The additive YES terms vanish relative to $m$ as the fixed source accuracy and the two fixed occurrence parameters are chosen for any prescribed strict gap. On the complete graph the ordinary minimization price $2-\text{reward}$ gives YES cost $60m+o(m)$ and NO cost $60m+(1/(8c)-o(1))m$, in the same parameter sense. This gives the stated ratio $1+25/7188$.

The [copy checker](transfer_split_pairs.py) verifies port ownership and counts all price losses and connected components of the copy construction on representative odd $t$. The orbit and incidence arguments above apply to every odd $t$.

The [Lean file](transfer_split_pairs.lean) proves the majority decoding inequality with each contact used exactly twice, the step-two orbit on every odd cyclic layer count, and the exact finite NO threshold before taking parameter limits.

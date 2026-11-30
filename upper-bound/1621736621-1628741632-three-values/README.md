# A three-price ceiling of 1621736621/1628741632

On the fixed palette $\{0,500,767\}$, any deterministic polynomial-time guarantee strictly above **$1621736621/1628741632$ (99.56991269%)** for symmetric differential Max-TSP implies $P=NP$. This limits what can be guaranteed on every exactly three-weight instance, and on every unrestricted rational-weight instance. Adding 767 to each off-diagonal edge gives the metric palette $\{767,1267,1534\}$ and shifts all tours equally. The preceding ceiling for exactly three prices was $14520871599/14581760000$ (99.58243449%) via the binary embedding. The earlier nonuniform three-price construction gave 99.58485161%. The status of a 99% guarantee remains open. [Preceding ceiling and shared graph](../14520871599-14581760000-two-values/README.md) · [Earlier nonuniform palette](../37622936419-37779778560-three-values/README.md)

## Paying for consistency with the middle price

Use the 42-edge parity test, signed source and high-girth cover of the binary construction. The new consistency circle has repeated checker spacings $(6,7,7)$, $10/3$ checkers per physical contact, and expansion $\lambda=767/500$. Each sufficiently large contact count divisible by six is admissible. Uniform block repetition achieves these sizes while keeping degrees bounded at each fixed accuracy. If $c$ contacts change in rounding every variable to a majority, the physical rail disagreement count satisfies $J\ge\lambda c$. [Existence and deterministic template selection](../14520871599-14581760000-two-values/circles.md) · [Exact circle certificate](expansion_certificate.txt)

Normalize the two positive edge prices to $2r$ and $2$, where $r=1/\lambda=500/767$. Each of the eight-city devices uses internal edges 04, 06, 15, 17, 25, 26, 34, 37 and 45. Checker edges cost $2r$. In a contact, edges 15 and 17 cost $2r$ and the other seven cost two. Positive rail connections cost $2r$ and hub edges cost two. The remaining edges have price zero. Each of the two paths through an honest device, together with its incident exterior halves, earns $12+4r$ per contact or $16r$ per checker. All three prices occur. The honest total per block per sheet is

$$ H=42\left(12+(4+16\cdot10/3)\frac{500}{767}\right)=\frac{1590568}{767}. $$

Fix an arbitrary tour. Its internal positive edges in a device form a linear forest, since a proper cycle would disconnect that device from the rest of the Hamiltonian tour. Observe these edges and the exterior positive degrees at the four ports. Choose the profile 01 or 23 minimizing signal parity discrepancies, breaking ties by rail parity discrepancies. Local reward plus one unit per signal discrepancy and $r$ per rail discrepancy is bounded by the honest budget. Lean checks both endpoints $r=0,1$ with the same chosen profile in every feasible state. All coefficients are affine in $r$ for a fixed profile, giving the inequality for every rational $r\in[0,1]$. Summing the local accounts counts each actual positive exterior edge once. [Parametric selector proof](uniform_selector.lean)

Write $U$ for the number of locally odd hubs and $W$ for the reward of the tour. Each such hub uses a distinct signal discrepancy, and each broken rail uses a distinct rail discrepancy. For $h$ sheets and $m$ blocks, $Hhm-W\ge U+rJ\ge U+c$. Lifting the independent odd hubs of the decoded signed words gives a total $P$ with $P\le U+c$, since changing one edge can affect at most one independent pin. The average number of base pins on a uniform word is $9133/1024$ and the largest is at most 14. In NO this gives, for **every** tour,

$$ W\le (H-9133/1024+14\eta)hm. $$

In YES the same canonical paths form one variable cycle per variable and at most $42h/g$ cycles per satisfied block at girth $g$. In each failed block up to $42h$ idle contacts may lack two signal halves of value one. Breaking any cycle costs at most two. The complete graph allows all remaining paths to be joined at nonnegative cost in reward. A YES tour therefore earns at least $Hhm-2v-84hm/g-84h\epsilon m$, for $v$ variables and failed block fraction at most $\epsilon$. The girth, source tolerance and uniform repetition make this at least $(H-\xi)hm$ for any chosen $\xi>0$. [Base graph and signed-word guarantee](../14520871599-14581760000-two-values/README.md#the-parity-test-and-its-source)

For a fixed $\alpha>1-(9133/1024)/H$, take $\xi,\eta$ so that $\alpha\xi+14\eta < H(\alpha-1)+(9133/1024)$. Nonnegative minimum tour reward means that a differential $\alpha$-algorithm in YES earns at least $\alpha(H-\xi)hm$, strictly above the NO threshold. The fraction in the title equals $1-(9133/1024)/H$. A strict inequality leaves its endpoint open. [Conditional NO transfer](../14520871599-14581760000-two-values/moment_transfer.lean) · [Exact arithmetic](ternary_arithmetic.lean)

## Verification scope

From this directory, run the combined check with Python 3.10+ and Lean 4.14.0 on the command path.

~~~sh
python3 -B verify_record.py
~~~

It independently computes the pin counts on all 32,768 words, checks both circle certificates, and builds the graph, moment, selector and rational-ceiling proofs in a fresh temporary directory. The ternary certificate covers 237 rectangles, with all 474 endpoint exponents at most $-351024903/10^{15}$. Lean checks 5,304 feasible contact observations and 3,968 checker observations. The probabilistic circle proof, the PCP gap, the high-girth YES tour and the end-to-end polynomial-time reduction rely on the written arguments. [Verification runner](verify_record.py)

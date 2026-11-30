# A three-price ceiling of 6794901749/6824337408

Assuming $P\ne NP$, no deterministic polynomial-time algorithm achieves a fixed differential guarantee above **$6794901749/6824337408$ (99.56866642%)** on every symmetric Max-TSP instance with exactly three rational edge weights. The hard instances already use prices $0,2000,3223$. They also bound the unrestricted class. Adding 3223 to all off-diagonal weights gives the metric palette $3223,5223,6446$. The endpoint and 99% remain open. [Previous ceiling of 99.56991269%](../1621736621-1628741632-three-values/README.md)

## Periodic checker spacing

Place one contact in every seventh gap around each of two consistency circles. The circles share their checker sites, giving $s=7/2$ checkers per contact. For every sufficiently large even contact count, the circle construction supplies a checker identification with terminal expansion $\lambda=3223/2000$. The exact certificate checks the run bound for small checker sets and the transfer-matrix exponents on 1,070 rectangles for larger sets. Each exponent is convex in the horizontal coordinate. The largest certified upper bound over all 2,140 endpoints is $-12988107/10^{15}$. These strict inequalities establish the expansion hypothesis in the circle counting proof. At fixed accuracy a finite search for templates of the required sizes is polynomial in the source instance. [Counting proof](../14520871599-14581760000-two-values/circles.md#terminal-expansion) · [Certificate](expansion_certificate.txt)

## From every tour to a violated predicate

Use the 42-edge parity test with its 15 signed source coordinates, an $h$-sheet cover of girth at least $g$ for each of $m$ blocks, and the two canonical paths of each eight-city device. After normalization to prices $0,2r,2$, take $r=1/\lambda$. Each contact contributes $12+4r$ and each checker $16r$ to the budget. The reward per block per sheet is

$$H=42\,[12+(4+16s)r]=6664392/3223.$$

The higher expansion reduces the normalized rail price enough to lower the per-block budget from $1590568/767$ to $6664392/3223$. The mean pin loss per block stays the same.

For an arbitrary Hamiltonian tour of weight $W$, let $U$ count locally odd hubs and $J$ the inconsistent rail connections after local decoding. The selector inequality on every feasible internal forest and exterior degree profile gives $Hhm-W\ge U+rJ$. If $c$ contacts differ from the global majority assignment of their source variables, expansion gives $J\ge\lambda c$. Changing one contact reaches at most one independent odd hub, so the number $P$ of independent pins, counted in all sheets for this same global assignment, satisfies

$$P\le U+c\le Hhm-W.$$

This applies also to a tour that traverses a device several times. [Local selector theorem](../1621736621-1628741632-three-values/uniform_selector.lean) · [Source, graph and projection to the common assignment](../14520871599-14581760000-two-values/README.md#the-parity-test-and-its-source)

A uniform word has $9133/1024$ independent pins on average. Every word has at most 14. Thus in NO, signed-word total-variation error $\eta$ gives $W\le(H-9133/1024+14\eta)hm$ for every tour. In YES, use a witnessing assignment. The $v$ variable cycles and at most $42hm/g$ signal cycles cost at most two units each to open; a failed block costs at most $84h$ additional units. By choosing the source error, cover girth and repetition, there exists a tour of weight at least $(H-\xi)hm$ for each fixed $\xi>0$. An algorithm guaranteeing $\alpha$ returns at least $\alpha(H-\xi)hm$ in YES since all weights are nonnegative. For any fixed $\alpha>1-(9133/1024)/H$, choose $\xi,\eta>0$ with $\alpha\xi+14\eta<\alpha H-H+9133/1024$. Its returned tour now distinguishes the two cases. [Tour assembly](../1621736621-1628741632-three-values/README.md#paying-for-consistency-with-the-middle-price) · [Conditional budget inequality](../14520871599-14581760000-two-values/moment_transfer.lean)

## Verification scope

Run `python3 -B verify_record.py` with Python 3.10+ and Lean 4.14.0 on the command path (or set `LEAN` to its executable). The runner recomputes the base moments by matching on all 32,768 words, checks the binary and ternary circle certificates with rational arithmetic, and builds the graph, selector, conditional transfer and threshold lemmas in a fresh directory. The source hardness, circle existence proof and tour assembly are written arguments. [Runner](verify_record.py) · [Exact threshold and strict improvement in Lean](ternary_arithmetic.lean)

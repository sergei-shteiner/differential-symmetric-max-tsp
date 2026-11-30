# A density-13/2 wheel and a differential TSP hardness bound

The original wheel family and the decision reduction at $497/498$ now have a [Lean proof](../2449-2454-wheel/OriginalThreshold.lean). The [stronger reduction](../2449-2454-wheel/WHEEL64.md) reaches $2449/2454$. The [verification guide](../2449-2454-wheel/README.md) identifies the published external results used by both proofs.

**Research result.** For each fixed $497/498<\alpha\le 1$, finding an $\alpha$-differential tour for the complete undirected maximum TSP is NP-hard. The argument already applies to weights 0 and 1, or equivalently 1 and 2 after a common shift. It also gives ordinary minimising $(1,2)$-TSP hardness for every fixed factor below $499/498$. The published unrestricted algorithmic benchmark is $3/4$. The subsequent project result achieves every fixed ratio below $4/5$. [Algorithmic history](../../lower-bound/README.md)

This note gives a computer-assisted proof, using a published TSP gadget interface as an external theorem. Our contribution to the reduction is the density and expansion proof of the one-cycle wheel. The November 2026 preprint obtains ordinary hardness $2639/2634$ using an amplifier of density $69/10$. Priority for the stronger constant has not been established. [Liu, Spalding-Jamieson and Zheng, Theorem 1.1 and Appendix A](https://arxiv.org/html/2611.09421#A1) · [Karpinski and Schmied, original reduction](https://arxiv.org/abs/1201.5821) · [Chlebík and Chlebíková, amplifier background](https://link.springer.com/article/10.1007/s10878-020-00659-0)

## The wheel

Take an even integer $r$, and put $m=11r$ checker vertices on a cycle. Mark two gaps per period of eleven edges. Consecutive marked gaps are alternately six and five edges apart. Insert a contact vertex in each marked gap, so the number of contacts is $d=2r$. Add a uniform random perfect matching on the checkers. The total number of vertices per contact is $(m+d)/d=13/2$.

We show that, for every sufficiently large even $r$, a choice of matching makes the graph simple and gives this property for every cut:

$$|\partial S|\ \ge\ \min(c,d-c),\qquad c=|S\cap\{\text{contacts}\}|.$$

Complement $S$ if necessary so its number $s$ of checkers is at most $m/2$. All probabilities below refer only to the matching. Contact colours on a cut may be chosen adversarially.

### Small checker sets

Put $x=s/m$. When $s=0$, every selected contact has two crossing edges. For $0<x\le10^{-4}$, let $q$ be the number of consecutive runs of selected checkers on the original circle. Without contact subdivisions its cut has $2q$ crossing edges. Minimising “circle crossings minus selected contacts” over the contacts gives exactly $2q-a$, where $a$ is the number of marked gaps touching the selected checkers. Indeed a marked gap with at least one selected endpoint can save exactly one unit, and a gap with neither endpoint selected saves zero.

A run of length $j$ touches at most $1+\lfloor j/5\rfloor$ marked gaps. Therefore $a\le q+s/5$. A deficient cut would have fewer than $c$ crossings in the full graph. If $b$ matching edges cross, this forces $b+q<s/5$. Thus $q<s/5$ and there are at least $h=\lceil 2s/5+q/2\rceil$ internal matching pairs among the selected checkers. If $2h>s$, that event is empty.

At fixed $s,q$, the number of checker subsets is at most $\binom mq\binom{s-1}{q-1}\le(e^2ms/q^2)^q$: choose run starts and lengths in cyclic order, with a fixed starting convention. For each such subset, union-bound over its possible $2h$ internal endpoints and their pairings. The chance is at most

$$\binom{s}{2h}\frac{(2h-1)!!}{(m-1)(m-3)\cdots(m-2h+1)}
\ \le\ 2^s\left(\frac{s}{m-s}\right)^h.$$

Let $v=q/s<1/5$. Multiplying the bounds and taking the $s$-th root gives at most
$2(e^2/v^2)^v(1-x)^{-(2/5+v/2)}x^{2/5-v/2}\le 6.01x^{3/10}$.
Here $(e^2/v^2)^v$ is increasing up to $v=1/5$ and $(25e^2)^{1/5}<3$.
After summing over $q$ the bound is at most $s(6.01x^{3/10})^s$. It converges to zero for each fixed $s$ and is dominated by the summable sequence $s(0.4)^s$. Summing over all small $s$ gives failure probability $o(1)$.

### Remaining checker sets

For $10^{-4}\le x\le 1/2$ use $0<u<1$, $y,z>0$ and $0\le h\le1$. Since $\min(c,d-c)\le hc+(1-h)d/2$, a deficient choice of the contact labels has $u^{|\partial S|-hc-(1-h)d/2}>1$. We upper-bound the expected number of checker sets that allow such a choice.

For a fixed checker set the matching moment is

$$\mathbb E[u^b]=\frac{[y^s](1+2uy+y^2)^{m/2}}{\binom ms}.$$

By symmetry one may fix the matching and choose the checker subset uniformly. Each pair supplies zero, one or two selected endpoints. The moment depends only on $s$.

For the circle, maximise over each contact label independently. A transition whose destination is a selected checker also receives a factor $z$. The transfer matrices for an ordinary and a marked gap are respectively

$$A=\begin{pmatrix}1&zu\\ u&z\end{pmatrix},\qquad
B=\begin{pmatrix}1&zu^{1-h}\\u^{1-h}&zu^{-h}\end{pmatrix}.$$

The period matrix is $P=BA^5BA^4$. The sum over checker patterns of size $s$ of their maximum circle weights is bounded by $z^{-s}\operatorname{tr}(P^r)$. A positive vector with $P v\le L v$ gives $\operatorname{tr}(P^r)\le2L^r$. For the binomial denominator use $\binom ms\ge e^{mH(x)}/(m+1)$, where $H(x)=-x\log x-(1-x)\log(1-x)$. This follows from the modal probability of a binomial distribution of mean $s$. All generating-function coefficients are nonnegative.

Combining these bounds gives probability at most $2(m+1)\exp(mF(x))$ at size $s$, with

$$F(x)=\frac{\log L}{11}-\frac{1-h}{11}\log u
+\tfrac12\log(1+2uy+y^2)-x\log(zy)-H(x).$$

At fixed parameters this function is convex in $x$, so its endpoints bound it throughout a closed interval. The script uses $u=t^2$ and $k=2h\in\{0,1,2\}$ to keep all matrix entries rational. Its eight intervals cover $[10^{-4},1/2]$, with $F(x)<-10^{-4}$ throughout. Each logarithm is enclosed by an atanh series with a geometric tail bound. The greatest certified upper bound over all eight rows, rounded up to a multiple of $10^{-6}$, is $-299/10^6$. Summing over at most $m$ sizes gives failure probability $o(1)$. [Exact certificate](gap_wheel65.py) · [Rational arithmetic routines](gap_wheel_certificate.py)

Finally, only $m-d$ existing checker-to-checker edges are forbidden to the matching. Each occurs with probability $1/(m-1)$. By a union bound, the probability of avoiding all of them is at least $(d-1)/(m-1)$, bounded away from zero. Hence simplicity and the expansion property hold simultaneously for some matching.

## Transfer to symmetric TSP

We use the fixed-occurrence MAX-E3-LIN-2 hardness statement and the symmetric $(1,2)$-TSP gadget interface in Appendix A of Liu, Spalding-Jamieson and Zheng. In the former, for any sufficiently small fixed $\delta>0$ and every sufficiently large constant $d$, it is NP-hard to distinguish $E$ equations with at most $\delta E$ unsatisfied from instances with at least $(1/2-\delta)E$ unsatisfied under every assignment. Choose a sufficiently large multiple of four for $d$ to use the wheel above. A suitable fixed wheel can be hardwired, or found by a finite search independent of the source input size. [External hardness and precise gadget assumptions](https://arxiv.org/html/2611.09421#A1)

Replace each occurrence of a variable by a distinct contact on its wheel, and each wheel edge by a binary equality. A consistent assignment violates only original equations. Conversely, set each wheel to the majority value of its contacts. This repairs at least as many violated equalities as there are minority contacts. Changing those contacts creates at most that many new violated original equations. Thus majority rounding never increases the number of violations.

The matching on checkers, the one circle of equalities per original variable, and the contact and checker degrees meet the reduction's interface. Contacts are separated by at least five checkers, and one can designate an edge incident to a contact as the circle-border equation. There is no splice. With $3E/d$ wheels, the hybrid has $m_3=E$ ternary equations, $n_\circ=3E/d$ circles, and $m_2=111E/4$ equalities. Indeed there are $13r$ circle edges and $11r/2$ matching edges per $2r$ contacts. The cited interface produces

$$N=8m_2+27m_3+3n_\circ+1=(249+9/d)E+1$$

cities. Every assignment with $u$ violations gives a tour of cost at most $N+u$. Every tour of cost $N+u$ decodes to an assignment with at most $u$ violations.

Give a tour reward $2N$ minus its cost by changing every edge cost $c_e$ to $2-c_e$. Then its reward is $N-u$. On YES instances some tour has reward at least $N-\delta E$. On NO instances all rewards are at most $N-(1/2-\delta)E$. Rewards are nonnegative, so a differential $\alpha$ algorithm also returns at least $\alpha$ times the maximum reward. It separates YES and NO as soon as

$$ (1-\alpha)N < \bigl(1/2-(1+\alpha)\delta\bigr)E. $$

For every fixed $\alpha>497/498$, we have $249(1-\alpha)<1/2$. Choose $\delta$ small, then $d$ large and then $E$ large enough to retain strict separation. Bounded-size inputs can be decided exactly. This proves the claimed NP-hardness. The same min-cost gap tends to $(249+1/2)/249=499/498$, yielding the ordinary minimisation bound. The binary instances and this source gap leave the threshold at $3/4$ unresolved.

### A limit of changing the wheel alone

For a wheel of density $\rho$ (all vertices divided by contacts), the same counting argument gives $N/E=36\rho+15+9/d+1/E$. The limiting source gap per equation is $1/2$. Using the zero lower bound on tour reward, the resulting threshold is $1-1/[2(36\rho+15)]$. Even the optimistic value $\rho=1$, counting the contacts alone, gives $101/102$. Thus shrinking only this wheel while keeping the same black box and reward bound cannot prove hardness at $3/4$. To separate every factor above $3/4$, one sufficient target for a different reduction is a YES maximum of at least $H$, a YES minimum of at least $b<H$, and a NO maximum of at most $T$, with $H-T\ge (H-b)/4$.

## Reproducing the checks

Run these commands from the project root.

```sh
python3 -B upper-bound/497-498-alternating-wheel/gap_wheel65.py
sh upper-bound/support/check_wheel.sh
```

The Python checker verifies the eight rational interval certificates above. A separate [Lean certificate](WheelEntropy.lean) checks all eight matrix bounds and all sixteen endpoint signs via integer products after clearing rational exponents. Further [Lean lemmas](WheelArithmetic.lean) check the city count, the strict threshold arithmetic, the contact contributions to the transfer matrix and polynomial identities for an [alternative small-cut argument](lean_tiny_cuts.md). The original probabilistic existence argument is given above and now checked in [Amplifier65.lean](../2449-2454-wheel/Amplifier65.lean). The reduction from an original XOR formula to a promised decision about a tour is checked relative to the external TSP gadget in [OriginalThreshold.lean](../2449-2454-wheel/OriginalThreshold.lean). The project uses Lean 4.14.0.

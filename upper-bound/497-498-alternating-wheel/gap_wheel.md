# A wheel of density 6.8 for differential Max-TSP hardness

The alternating wheel of density $6.5$ gives the stronger bound $497/498$. This note records the first construction, whose entropy certificate also supplies the logarithm and matrix routines for the stronger result. [Alternating-wheel proof](WHEEL.md).

**Claim.** A wheel amplifier with one circle, $d$ contacts and $(34/5)d$ vertices exists for every sufficiently large $d$ divisible by ten. In the Karpinski–Schmied reduction this implies that a polynomial-time differential Max-TSP approximation of any fixed ratio $\alpha>2593/2598$ would imply P = NP. The threshold remains above $4/5$ and $3/4$. The primary comparison is the ordinary $(1,2)$-TSP bound $1+5/2634$, which implies the differential ceiling $1-5/2634$. [Liu, Spalding-Jamieson and Zheng, Theorem 1.1 and Appendix A](https://arxiv.org/html/2611.09421).

## Wheel construction

Take an even positive integer $r$, and cyclically arrange $m=29r$ checkers. Mark five edges per block, with cyclic steps $6,6,6,6,5$ between successive marked edges. Subdivide each marked edge with one contact. This makes $d=5r$ contacts. Add a uniform random perfect matching on the checkers. Write $\delta(S)$ for the edge boundary of a vertex set $S$, counting multiplicities before requiring a simple graph. We prove that with probability tending to one,

$$|\delta(S)|\ge\min(c,d-c)\quad\text{for every }S,\qquad c=|S\cap\{\text{contacts}\}|.$$

Complementing the cut preserves the inequality, so take the number $k$ of checkers in $S$ to be at most $m/2$. If $k=0$, every selected contact contributes two boundary edges. For $k>0$ put $x=k/m$.

## Bounding the probability of a deficient cut

For $u\in(0,1)$, $z,y>0$, and $0\le h\le1$, use $\min(c,d-c)\le hc+(1-h)d/2$. A deficient cut has $u^{|\delta(S)|-hc-(1-h)d/2}>1$. Fix the checker colouring and maximize its moment over all assignments of contacts. Contacts live on different edges, so this maximization factors. Give a factor $z$ to each checker in $S$. With row index the old checker bit $a$ and column index the next bit $b$, the transfer matrices for ordinary and subdivided edges are respectively

$$A=\begin{pmatrix}1&zu\\u&z\end{pmatrix},\qquad B=\begin{pmatrix}1&zu^{1-h}\\u^{1-h}&zu^{-h}\end{pmatrix}.$$

The subdivision formula follows by minimizing $|a-j|+|j-b|-hj$ over the contact bit $j$. The resulting exponents for $00$, a disagreement, and $11$ are $0$, $1-h$, and $-h$. Let $P=(BA^5)^4BA^4$. Summing all cyclic checker words, with their weights, gives $\operatorname{tr}(P^r)$. If $Pv\le Lv$ coordinatewise for a strictly positive vector $v$, then $(P^r)_{ii}\le L^r$, hence the trace is at most $2L^r$.

For any fixed $k$-checker subset, the independent matching contributes the expected factor

$$\frac{[y^k](1+2uy+y^2)^{m/2}}{\binom{m}{k}}.$$

Indeed, symmetry allows fixing the matching and choosing a uniform subset of size $k$. The three terms record how many endpoints of a pair are chosen. Bounding each coefficient by evaluation at positive $z,y$ divided by $z^k,y^k$ respectively, and using Markov's inequality followed by the union bound on checker patterns, gives

$$\Pr(\text{a deficient cut at size }k)\le\frac{2L^r\,u^{-(1-h)d/2}(1+2uy+y^2)^{m/2}}{(zy)^k\binom{m}{k}}.\tag{1}$$

For $10^{-4}\le x\le1/2$, use $\binom{m}{k}\ge e^{mH(x)}/(m+1)$, where $H(x)=-x\log x-(1-x)\log(1-x)$. This follows because $k$ is a mode of the binomial distribution with parameters $(m,x)$. Formula (1) is at most $2(m+1)e^{mF(x)}$, with

$$F(x)=\frac{\log L}{29}-\frac{5(1-h)}{58}\log u+\frac{1}{2}\log(1+2uy+y^2)-x\log(zy)-H(x).$$

For each row of the following table, $h,u,y,z$ are constant and $F$ is convex in $x$. It suffices to bound both endpoints. All decimal inputs in the table denote exact rational numbers. The last column rounds the larger of the two certified upper bounds upward.

| Interval for $x$ | $h$ | $u$ | $y$ | $z$ | Upper bound on $10^6 F$ |
|---|---:|---:|---:|---:|---:|
| $[.0001,.001]$ | 1 | $1/6000$ | .018 | .19 | −235 |
| $[.001,.01]$ | 1 | .001 | .056 | .26 | −1658 |
| $[.01,.1]$ | 1 | .0055 | .18 | .36 | −8096 |
| $[.1,.25]$ | 1 | .02 | .45 | .47 | −47574 |
| $[.25,.4]$ | 1 | .033 | .69 | .53 | −13801 |
| $[.4,.5]$ | 0 | .061 | .90 | .99 | −5233 |

The script `python3 gap_wheel_certificate.py` computes $v=P^6(1,1)^T$, checks $Pv\le Lv$ using rational arithmetic and encloses each logarithm by range reduction and the Taylor expansion of $2\operatorname{atanh}$. Thus $F<-10^{-4}$ throughout. Summing over at most $m+1$ relevant values of $k$ gives $2(m+1)^2e^{-m/10000}=o(1)$. [Exact certificate](gap_wheel_certificate.py).

For $0<x\le10^{-4}$ choose $t=x^{1/6}$, $u=t^4$, $z=t^2$, $y=t^3$, $h=1$. Then $t\le11/50$. Exact Laurent-polynomial multiplication gives $\operatorname{tr}(P)\le1+(2/5)29t^6$. Both matrices have positive determinants here, so the two eigenvalues of the positive $2\times2$ matrix $P$ are real and positive. Consequently $\operatorname{tr}(P^r)\le2\operatorname{tr}(P)^r$. Substitution into (1) with $L=\operatorname{tr}(P)$ and $\binom mk\ge(m/k)^k$ bounds the probability by

$$2\left[e^{2/5+1/2+t}(k/m)^{1/6}\right]^k.$$

For $k\le\sqrt m$ the sum tends to zero by a geometric series of ratio $e^{28/25}m^{-1/12}$. For larger $k$ the ratio is at most $e^{28/25}(11/50)<1$, and the tail starts above $\sqrt m$. This proves the amplifier inequality with probability $1-o(1)$. The exact polynomial computation and the derivation of this small-cut estimate are included separately. [Derivation](lean_tiny_cuts.md) · [Exact polynomial certificate](lean_tiny_cut_trace.py).

Exactly $m-d$ original checker-to-checker circle edges could be duplicated by the matching. Each has matching probability $1/(m-1)$. The probability of a simple graph is consequently at least $(d-1)/(m-1)$, bounded away from zero. Its intersection with the amplifier event is nonempty for sufficiently large even $r$. One such graph can be hardwired for every fixed reduction accuracy, or found by a finite search independent of input size.

## Transfer to a global hardness statement

For each $\varepsilon>0$ and sufficiently large fixed occurrence count $d$, it is NP-hard to distinguish $E$ three-variable parity equations with at most $\varepsilon E$ unsatisfied from instances in which every assignment violates at least $(1/2-\varepsilon)E$. Choose $d$ divisible by ten and large enough for both the hardness theorem and the wheel construction. Replace the $d$ occurrences of each variable with the $d$ contacts of its wheel and place equality constraints on all wheel edges. A consistent assignment satisfies all equalities. Rounding a wheel to the contact majority changes at most $\min(c,d-c)$ external equations and repairs at least this many equalities. Consequently the minimum number of violated equations is preserved. [Chlebík and Chlebíková, Theorem 2](https://pure.port.ac.uk/ws/portalfiles/portal/15622588/Small_Occurrence_post_print.pdf).

Use the $(1,2)$-TSP construction for Hybrid instances whose checkers have circle and matching equations, and whose contacts participate in an original parity equation. The single circle in each wheel already provides the requisite circle-border edge. The construction has $N=8m_2+27E+3n_\circ+1$ vertices, with a tour of length $N+j$ equivalent, in optimum, to $j$ violations. Here $n_\circ=3E/d$, the wheel density is $\rho=34/5$, and $m_2=(9\rho-3)E/2$. Thus

$$N=(36\rho+15+9/d)E+1=(1299/5+9/d)E+1.$$

The YES case has a tour of length at most $N+\varepsilon E$, and every NO tour has length at least $N+(1/2-\varepsilon)E$. [Karpinski and Schmied, Theorem 6(i) and §7](https://arxiv.org/pdf/1201.5821) · [Liu, Spalding-Jamieson and Zheng, Appendix A, equation (4) and its application](https://arxiv.org/html/2611.09421#A1).

On a complete $(1,2)$-weighted graph every tour has length in $[N,2N]$. Apply a differential maximization algorithm to the complemented weights $3-w$. If $b$ and $B$ are the minimum and maximum original lengths, the resulting tour has original length at most $b+(1-\alpha)(B-b)\le b+(1-\alpha)N$. It distinguishes the two cases whenever

$$\varepsilon+(1-\alpha)(1299/5+9/d+1/E)<1/2-\varepsilon.$$

For each fixed $\alpha>1-5/2598$, first choose $\varepsilon$ sufficiently small, then $d$ sufficiently large, and finally $E$ sufficiently large. Disjoint repetitions of an equation instance increase $E$ while preserving both the promise and every variable's occurrence count. The resulting gap therefore applies to unrestricted symmetric differential Max-TSP, already with binary metric weights.

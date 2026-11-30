# Small cuts in the wheels of densities 6.5 and 6.8

This argument proves that the probability of any deficient cut with at most
$10^{-4}m$ vertices on the smaller checker side tends to zero. Let $g$ be
the sequence of successive contact gaps in one period of the checker circle.
For density 6.5 take $g=(6,5)$, and for 6.8 take $g=(6,6,6,6,5)$.
Write $L=\sum_i g_i$, $m=Lr$ for the number of checkers and $d=|g|r$
for the number of contacts. Take $r$ even.
Complete the circle with a uniform random perfect matching of its checkers.

Put $k$ for the number of checkers on the smaller checker side, $x=k/m$,
and $c$ for the number of contacts on this side. A deficient cut has fewer
crossing edges than $\min(c,d-c)$, hence fewer than $c$. When $k=0$,
each chosen contact contributes two crossing edges and the cut is safe.

For $k>0$, choose $t=x^{1/6}$, $u=t^4$, $z=t^2$, and $y=t^3$. Each crossing
edge contributes $u$ to the exponential moment, and a contact on the selected
side contributes $u^{-1}$. For each fixed checker pattern it suffices to
maximize over contact memberships. This gives two symmetric transfer matrices,
including a factor $\sqrt z$ at each endpoint carrying checker label one:

$$
A=\begin{pmatrix}1&t^5\\t^5&t^2\end{pmatrix},
\qquad B=\begin{pmatrix}1&t\\t&t^{-2}\end{pmatrix}.
$$

Here $A$ represents a direct checker edge; $B$ represents a contact between
its two checker neighbors. For the period $P=\prod_i A^{g_i-1}B$, the sum over all
circle checker patterns carrying the factor $z^k$ is $\operatorname{tr}(P^r)$.
All entries are positive and the two eigenvalues are real. Their moduli
are at most the Perron eigenvalue $\rho$. Both determinants are nonnegative
for $0<t<1$. Therefore $\operatorname{tr}(P^r)\le 2\rho^r$ and
$\rho\le\operatorname{tr}(P)$.

The accompanying exact script multiplies all monomial matrices in each period. The trace
polynomial has constant coefficient one, no negative powers and no terms of
degrees one through five. All coefficients are nonnegative. Evaluating
$(\operatorname{tr}(P)-1)/(Lt^6)$ at $t=11/50$ gives a number below $2/5$
in both cases. For density 6.5 it is below 0.394 and for 6.8 it is below 0.374.
Consequently $\log\rho/L\le (2/5)x$ throughout $0<x\le10^{-4}$.

For a uniform matching, the moment of $u$ to the number of matching
crossings, for a fixed checker pattern of size $k$, is

$$
\frac{[y^k](1+2uy+y^2)^{m/2}}{\binom mk}.
$$

Indeed, one may fix the matching and uniformly choose the checker subset.
The three polynomial terms encode the three possible cardinalities of the
intersection with a matched pair. Use positive-coefficient upper bounds for
both generating functions. Also $\binom mk\ge (m/k)^k$, by multiplying
$(m-i)/(k-i)\ge m/k$ over $0\le i<k$. Markov's inequality and the sum over
checker patterns give

$$
\Pr(\text{a deficient cut with }k\text{ checkers})
\le 2\rho^{m/L}(1+2uy+y^2)^{m/2}(zy)^{-k}x^k
\le 2\left[e^{2/5+1/2+t}(k/m)^{1/6}\right]^k .
$$

The second inequality uses $\log(1+2t^7+t^6)\le(1+2t)t^6$.
For $1\le k\le\sqrt m$ the sum is $O(m^{-1/12})$, by a geometric series.
For $\sqrt m<k\le10^{-4}m$ the bracket is at most
$e^{28/25}(11/50)<1$, so this tail also tends to zero.

Together with an independent rigorous certificate for the remaining cut sizes
this establishes the full, zero-defect amplifier condition. The random
matching can be required to avoid the existing checker–checker cycle edges
at the same time. There are exactly $m-d$ of those edges, each present in
the matching with probability $1/(m-1)$. The probability of avoiding all
of them is at least $(d-1)/(m-1)$ by the union bound.

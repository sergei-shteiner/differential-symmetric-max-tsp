# Marked crossing endpoints sampled without replacement

Start with a uniformly random \(b\)-subset of \(N\) slots. Condition on avoiding \(j\) specified slots. The available population has size \(S=N-j\). Assume \(b\le S\), so the condition has positive probability. Designate another \(k\) slots within this population, and let \(H\) be the number selected among them. For \(S>0\) and \(0\le t\le1\),
\[
                 \mathbb E[t^H]\le (1-(1-t)b/S)^k .
\]
If \(S=0\), both \(b\) and \(k\) are zero and the expectation is one.

For each designated slot \(u\), its contribution to \(t^H\) is \(t+(1-t)\mathbf1_{u\text{ absent}}\). Expand the product over all designated slots. A fixed \(h\)-subset is absent with probability
\[
 \binom{S-h}{b}/\binom Sb\le (1-b/S)^h .
\]
This follows by revealing the \(h\) forbidden slots in order. After each successful avoidance, the population shrinks while the number of selected slots remains \(b\). When further avoidance is impossible the probability is zero. Every expansion coefficient is nonnegative. Applying the bound term by term and multiplying the factors back gives the claim. The bound is strict for \(0<b<S\), \(k\ge2\), and \(t<1\). For \(0<t<1\) use the strictly smaller avoidance probability of a designated pair. For \(t=0\) use the probability that the full designated set is absent.

The distribution of \(H\) is invariant under swapping \(b\) and \(k\). One may therefore take the smaller of the displayed bound and \((1-(1-t)k/S)^b\). For any \(z>0\), an alternative that can improve the exponential rate is
\[
   \mathbb E[t^H]\le\frac{(1+zt)^k(1+z)^{S-k}}{z^b\binom Sb}.
\]
Indeed the coefficient of \(z^b\) in the numerator, divided by \(\binom Sb\), is the expectation. All coefficients are nonnegative when \(t\ge0\).

[Lean verification](MarkedPGF.lean) proves the first inequality for the actual finite uniform sample, including the explicit conditioning event, and the undivided coefficient bound. The strictness and symmetry observations are proved in prose.

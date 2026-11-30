# The finite-population cost of an ordinary single crossing

Let the second circle expose its zero positions in three stages. There are $d$ doubles, $o$ ordinary singles and $m$ marked singles. Put $e=d+o$, $t=e+m$ and write $N$ for the number of zero positions available. The forbidden sets in these stages are nested. Their fractional lower bounds on the current box and bin are $z$, $v+\alpha$ and $v$, respectively. These lower bounds come from the earlier definition of the marked set $C$ and the bin lower endpoint $\alpha\le |C|/N$. [Counting the marked crossings](../135731273-136335360-three-values/marked-zeros.md)

Write $k=z/(1-z)$ and $j=v/(1-v)$. Set

$$q=\min\{k-j,\;(v+\alpha)/(1-v-\alpha)-j\}.$$

At $v+\alpha=1$ only $o=0$ is possible and we use $q=k-j$. In particular $0\le q\le k-j$. After $i$ successful draws the entire current forbidden set still remains. For its lower fraction $w$ the next probability is at most $1-w/(1-i/N)$. On the interval of positive probability its log as a function of $i/N$ has derivative $-w/[(1-i/N)(1-i/N-w)]\le-w/(1-w)$. The corresponding lower bounds on the magnitude of the three slopes are $k,j+q,j$. Summation therefore gives an extra log penalty of at least

$$\frac{j\,t(t-1)+(k-j-q)\,d(d-1)+q\,e(e-1)}{2N}.$$

This identity follows by summing $i$ over the three nested prefixes of lengths $t,d,e$. The linear terms removed from the three ordinary squares total at most $k/2$ after division by $2N$, since all prefix lengths are at most $N$. The penalty is therefore at least the weighted sum of ordinary squares divided by $2N$, minus $k/2$. This gives a constant factor independent of the circle size. Keep the three intercepts $(1-z)^d(1-v-\alpha)^o(1-v)^m$.

For nonnegative tilts $t_A,t_D,t_E$ use $y^2\ge 2uy-u^2$ on the three normalized squared counts. The compensation per checker is $(1-x)[j t_A^2+(k-j-q)t_D^2+q t_E^2]/2$. Since $e^{-u}\le1/(1+u)$ for $u\ge0$, divide every single or double by $1+jt_A$, each double also by $1+(k-j-q)t_D$, and each double or ordinary single also by $1+q t_E$. Only the ordinary singles receive the existing intercept multiplier $(1-v-\alpha)/(1-v)$. The certification uses $t_E=21/200$, $t_D=1/250$ and $t_A=4/25$. The uncompensated boxes use the original estimate. Both the intercepts and the matrix multipliers are rational. The box endpoint and finite-bin arguments from the marked proof still apply. [Rational exposure factors](exposure.py) · [Transfer verifier](../135731273-136335360-three-values/verify_marked.py)

# The exact probability of avoiding a nested forbidden set

Fix a marked-crossing bin $\alpha\le |C|/N\le\beta$. Expose $D$ double crossings, $O$ ordinary singles and $M$ marked singles in this order in the uniform zero-checker bijection. The forbidden target sets are nested; their fractions have box-wise lower bounds $z,v+\alpha,v$. Put $w=\min(z,v+\alpha)$ so that $z\ge w\ge v$. A successful prefix leaves every forbidden target of the next stage in the pool. After $i$ successful draws in total, the next success probability for a stage with forbidden fraction at least $b$ is at most $1-b/(1-i/N)$. An impossible draw makes the whole probability zero. [Matched-zero restrictions](../135731273-136335360-three-values/marked-zeros.md)

Retain the three intercepts $1-z,1-v-\alpha,1-v$. The additional success factor is bounded by $L_b(i/N)$, where

$$L_b(t)=\frac{1-b-t}{(1-t)(1-b)}.$$

Use $b=z,w,v$ for the three stages. In the middle stage $L_{v+\alpha}(t)\le L_w(t)$ wherever success has positive probability. If $v+\alpha=1$ the ordinary stage must be empty. Write $T=D+O+M$ and $S=D+O$. The log of the additional factor decomposes into three prefix sums. Their ranges and summands are

| Prefix length | Summand at $t=i/N$ |
| --- | --- |
| $T$ | $\log L_v(t)$ |
| $S$ | $\log L_w(t)-\log L_v(t)$ |
| $D$ | $\log L_z(t)-\log L_w(t)$ |

For $0\le b\le a<1$, put $F(t)=\log L_a(t)-\log L_b(t)$. It decreases on $[0,1-a)$, since $F'(t)=-1/(1-a-t)+1/(1-b-t)\le0$, and $F(0)=0$. Fix any rational $t_0\in[0,1-a)$. For every feasible prefix length $l$,

$$\sum_{i=0}^{l-1} F(i/N)\le lF(t_0)+N[I_a(t_0)-I_b(t_0)]-F(t_0),\qquad I_b(t)=\log(1-t)-(1-b)\log(1-t/(1-b)).$$

Indeed, the excess over $lF(t_0)$ is bounded by a left Riemann sum of the decreasing function $\max(F(t)-F(t_0),0)$, extended by zero past $t_0$. Bounding its first term by $-F(t_0)$ and every later term by the integral over the preceding mesh interval proves the inequality. A direct integration gives the displayed difference of $I$ terms. Its discrete remainder is fixed on each certificate box and bin, independent of $N$. The proof covers $l=0$ and arbitrarily long feasible prefixes without a bound on the derivative at the right endpoint.

Use $t_A=4/25,t_O=21/200,t_D=1/250$ on the three prefixes. The checker verifies the domain at each evaluation. Put $m=L_v(t_A)$, $o=L_w(t_O)/L_v(t_O)$ and $d=L_z(t_D)/L_w(t_D)$. Then a marked single has weight $(1-v)m$, an ordinary single has weight $(1-v-\alpha)mo$, and a double has weight $(1-z)mod$. Add to the exponent per checker the compensation

$$(1-x)\{ I_v(t_A)-I_0(t_A)+I_w(t_O)-I_v(t_O)+I_z(t_D)-I_w(t_D)\}.$$

All transfer weights are rational. Each difference of $I$ terms is rounded upward using certified rational intervals for logarithms. For a fixed box and bin the compensation is affine in $x$, so the existing endpoint and cover arguments apply. When the fallback is unnecessary the original bound with zero tilts suffices. The input file of new positive seven-entry transfer price vectors specifies exactly where to use each vector. The checker consumes every declared address, validates all parameters and checks each resulting closed box on its endpoints. [Exposure factors](exposure.py) · [Shared transfer check](../135731273-136335360-three-values/verify_marked.py) · [Independent integer-population tests](check_sampling.py)

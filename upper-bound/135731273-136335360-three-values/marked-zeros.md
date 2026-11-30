# Conditioning on marked double crossings

Fix two period-seven checker words with the same $s$ ones. Conditional on the words agreeing under the checker identification, the bijection on their $N=q-s$ zeros is uniform and independent of the bijection on their ones. Let $x=s/q$. A raw crossing is a change of checker colour across a gap. An ordinary crossing is a change across an unmarked gap. Each circle has at most one marked gap at each checker.

In circle one let $A$ count ordinary crossings, $B$ be the set of zeros with two ordinary crossings, and $Z$ be the set with at least one ordinary crossing. Let $C$ be the set with two raw crossings of which exactly one is ordinary. The sets $B$ and $C$ are disjoint subsets of $Z$. We have $|Z|=A-|B|$. In circle two let $D$ be its zeros with two raw crossings, $E_o$ those with one raw crossing which is ordinary, and $E_m$ those with one raw crossing which is marked.

Every maximizing witness has the following three restrictions, by the local flip excluding two ordinary crossings and three raw crossings at any checker. Each position of $D$ has at least one ordinary crossing, so it avoids $Z$. Each position of $E_o$ avoids $B\cup C$, since either forbidden first-circle type has two raw crossings and at least one ordinary crossing. Each position of $E_m$ avoids $B$. Exposing their images in the order $D,E_o,E_m$ preserves every forbidden target needed at the next stage because $B\subseteq B\cup C\subseteq Z$. [Local flip](../90612209-91004928-three-values/README.md)

Consider one of the original closed boxes $x\in[a,b]$, $A/s\in[l,h]$, $|B|/A\in[L,U]$, with the earlier convention for $A=0$. Let $f=la/(1-a)$, $v=Lf$ and $z=(1-U)f$. The fractions $|B|/N$ and $|Z|/N$ are at least $v$ and $z$, respectively. Partition $[0,1]$ into finitely many closed bins, allowing shared endpoints. In one bin write $\alpha\le |C|/N\le\beta$ and choose $0<\psi\le1$. For any compatible bijection the sequential probabilities bound its zero-side event by

$$
 (1-z)^{|D|}(1-v-\alpha)^{|E_o|}(1-v)^{|E_m|}.
$$

Indeed each successful exposure in the current or any preceding stage avoided the current forbidden set, so its original cardinality is divided by a remaining population of size at most $N$. A bin with $\alpha>1-v$ is empty because $C$ is disjoint from $B$. At equality a factor with zero draws is one.

Relative to the original circle-two transfer, multiply each $E_o$ window by $(1-v-\alpha)/(1-v)$. In circle one multiply each $C$ window by $\psi$. To bound the restricted word sum from above, also multiply by $\psi^{-\beta N}$, since $\psi^{|C|-\beta N}\ge1$ throughout the bin. All matrix entries are nonnegative, so after inserting these factors we may sum over all words. The compensation adds $-(1-x)\beta\log\psi$ per checker to the old exponent. Both matrices are constant inside each box and the compensation is affine in $x$. The earlier four-endpoint argument therefore applies to each bin. Summing the resulting bounds over the fixed number of bins retains a negative exponential rate as soon as every bin exponent is strictly negative. [Endpoint and cover proof](../1048942039-1053609984-three-values/README.md)

## Optional finite-population factors

Put $k=z/(1-z)$ and $j=v/(1-v)$. After $i$ successful draws the bound on the next success probability for forbidden fraction $w$ is $1-w/(1-i/N)$. Its log derivative with respect to $i/N$ is at most $-w/(1-w)$ on the feasible region. Thus for $D$ the derivative is at most $-k$, and in each of $E_o,E_m$ it is at most $-j$. For $E_o$ retain the sharper intercept $\log(1-v-\alpha)$ as above. Summing over the three stages gives the extra log factor at most
$$
 -\frac{(k-j)|D|^2+j(|D|+|E_o|+|E_m|)^2}{2N}+\frac{k}{2}.
$$
The endpoint $v+\alpha=1$ allows only $|E_o|=0$ on success and the same bound follows by omitting that stage. For rational $t_D,t_A\ge0$, expand the two squared terms about $t_D N,t_A N$ using $(y-t)^2\ge0$. Bound each resulting $\exp(-u)$ by $1/(1+u)$ for $u\ge0$. This divides every second-circle single by $1+jt_A$ and every double by $(1+jt_A)(1+(k-j)t_D)$. It adds $(1-x)((k-j)t_D^2+jt_A^2)/2$ to the exponent per checker. The leftover factor $\exp(k/2)$ is bounded on each fixed box and does not change its exponential rate. The two-bin choice for $297/184$ takes $t_D=t_A=0$.

## Checking the two-bin rules

For $297/184$ use bins $[0,1/2000]$, $[1/2000,1]$ with tilts $3/10,1$. The original proof also gives a valid bound on every leaf. The verifier evaluates the binned alternative whenever the original bound is at least $-10^{-10}$ and takes the smaller of the two bounds. This cutoff only controls evaluation cost. A positive integer vector is proposed in floating point and checked through four rational component inequalities for the period-seven matrix product. Rounded powers and logarithms are verified by directed rational enclosures. The original observation and parameter trees are shared. [Checker](verify_marked.py)

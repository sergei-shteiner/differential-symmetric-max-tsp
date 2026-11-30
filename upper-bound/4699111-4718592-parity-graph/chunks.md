# A deterministic one-circle reduction using interleaved occurrence blocks

A complete undirected Max-TSP instance can implement one circle per original variable, with no checker pairs and no equality expanders. There is a deterministic polynomial-time construction on which every fixed differential approximation guarantee strictly above **$10249/10251$** implies $P=NP$. The ceiling is about 99.98049%, weaker than the [two-circle ceiling](../7163-7188-paired-contacts/wires_typed.md). This result derandomizes an occurrence-order mechanism with a smaller quantitative gap than its [instance-wide randomized version](../7163-7188-paired-contacts/wires_shuffle.md). The finite templates can be extremely large.

## Source and physical instance

Take bounded-occurrence, three-distinct-variable XOR with at most $\epsilon m$ failed equations in YES and at least $(1/2-\epsilon)m$ for every assignment in NO. Write $D$ for the fixed occurrence bound at this accuracy. Complementing every variable interchanges the two right-hand sides, so arrange that at most $m/2$ equations have right-hand side zero. Replace every equation by $k$ copies and write $M=km$. The constants $k$, divisible by eight, and the occurrence and clause orderings are specified below. [Source theorem](https://arxiv.org/pdf/1303.6437#page=8)

Use the unsigned one-circle tour compiler. Its six-city device of budget eight represents each literal occurrence; its two rail ports report the original unsigned bit, and the triangle signal reports its complement. An RHS-one clause uses a triangle of reward-two edges on three signals. An RHS-zero clause adds a fourth socket $u$ with a private leaf $w$, makes a four-clique of reward-two edges, and gives $uw$ reward two. The extra device has budget three because $2[uw]+z+[z\text{ even}]\le3$ for the $z$ clique incidences used at $u$. All rail edges pay one. The complete graph has weights in $\{0,1,2\}$ and known ceiling $H\le51M/2$. In YES there is a tour of weight at least $H-\epsilon M-v$, where $v$ is the number of original variables. Any tour of weight $W$ decodes to an occurrence-bit tape on each circle such that
\[
                          H-W\ge C+J/2.
\]
Here $C$ is the number of failed copied clauses and $J$ the total number of rail transitions. The local forest soundness and YES path assembly hold for every ordering used below. [Full compiler](../7163-7188-paired-contacts/wires_shuffle.md) · [Contact certificate](../7163-7188-paired-contacts/transfer_weighted.lean)

## Variable template

Use a block length $r=8$, local tilt $u=37$, and multiplicative tolerance $\tau=100001/100000$. For a variable of original degree $d$ there are $N=dk/r$ blocks. Choose a cyclic sequence of $d$ occurrence labels with each label repeated exactly $k/r$ times. Expand each label to $r$ consecutive positions. Each original occurrence has its $k$ slots indexed in their circle order; thus in its index list the runs from physical blocks have length $r$.

There exists a label sequence such that, for **every** binary word $w$ on the $N$ blocks with $b$ cyclic transitions, its empirical mutual information with the occurrence label $L$ satisfies
\[
 I(L;w)\le\log(1+u^{-1})+(b/N)\log u+\log\tau .
\]
To prove this, sample independent uniform labels and condition on all $d$ prescribed counts. Balanced counts form a mode, so the conditioning probability is at least $(N+1)^{-d}$. For fixed $w$ and a particular table of joint frequencies, the multinomial type bound gives unconditioned probability at most $\exp[-N D(P_{L,w}\Vert U_d\otimes P_w)]$. This follows by multiplying the corresponding multinomial coefficient within each value of $w$ by $d^{-N}$ and using $\binom{n}{n_1,\ldots,n_d}\le\exp(nh(n_i/n))$. For a balanced label table the divergence equals $I(L;w)$. There are at most $(N+1)^{2d}$ tables. Finally $\sum_w u^{-b(w)}\le2(1+u^{-1})^N$ since the starting bit and the change positions determine $w$. A union bound puts the probability of any failed inequality below or equal to $2(N+1)^{3d}\tau^{-N}$.

Now fix any full occurrence tape at this variable, with $B_i$ transitions and bit $Y$ at a uniformly random position. For each offset within a block, the $N$ bits read at that offset form a cyclic subsequence of the original tape. They have at most $B_i$ transitions. Their joint laws with $L$ average to the law of $(L,Y)$, with the same uniform $L$ marginal in each. Joint convexity of relative entropy therefore gives
\[
 I_i:=I(L;Y)\le \log(1+u^{-1})+
              r\frac{B_i}{d k}\log u+\log\tau .
\]
This incurs no cost for rounding a partly mixed block. If $p_i$ is the true fraction of ones of the variable and $p_{i,e}$ that among its $k$ slots at original occurrence $e$, the same information equals $d^{-1}\sum_e D(\mathrm{Ber}(p_{i,e})\Vert\mathrm{Ber}(p_i))$.

## One clause template for the entire instance

For each base clause align its three lists of $k$ indices with the rows of its $k$ copies by three permutations. A single triple of permutations can be used in every clause. Let $v_0=263$. For a binary length-$k$ string $z$, let $j(z)$ count switches *within* its aligned index blocks of length $r$, before applying the permutations. The $k/r$ initial bits are free. Therefore
\[
 \sum_z v_0^{-j(z)}=2^{k/r}(1+v_0^{-1})^{k-k/r}.
\]

There exist permutations satisfying the following for all triples of binary strings. Denote by $Q$ their joint row-frequency table after alignment, and by $Q_1,Q_2,Q_3$ the three empirical coordinate marginals. Then
\[
 D(Q\Vert Q_1\otimes Q_2\otimes Q_3)
 \le \tfrac3r\log 2+3(1-1/r)\log(1+v_0^{-1})
    +\tfrac{j_1+j_2+j_3}{k}\log v_0+\log\tau .
\]
For fixed strings, three independent uniform permutations give three independent Bernoulli columns with the appropriate parameters, conditioned on their respective counts. These counts have probability at least $(k+1)^{-3}$ before conditioning, including constant columns. The unconditioned rows are iid with the product law. Each particular joint table has probability at most $\exp[-kD(Q\Vert Q_1\otimes Q_2\otimes Q_3)]$ by the multinomial bound, and there are at most $(k+1)^8$ tables. Summing over strings using the exact tilted count above gives failure probability at most $(k+1)^{11}\tau^{-k}$.

Choose $k$ large enough for this last bound and for every variable-template failure bound at $1\le d\le D$ to be strictly below one. Choose it still larger as needed for $v/M$. Each template can be fixed by enumerating its finite possibilities and checking all local words. All checks can be performed with exact integers after exponentiating: for instance an empirical joint table on $k$ rows with counts $n_{abc}$ has $\exp(kD)=\prod_{abc:n_{abc}>0}[n_{abc}k^2/(n_a n_b n_c)]^{n_{abc}}$. The variable template uses its analogous two-dimensional formula. Every parameter and right-hand side of these exponentiated comparisons is rational. At each fixed reduction accuracy both $D$ and $k$ are constants. This gives deterministic polynomial running time in the input formula; no template is selected by inspecting a SAT answer.

## Combining the local bounds

Write $\beta=J/(3M)$ and $c=C/M$. For each base clause $e$ let $Q_e$ be the empirical joint table of its three bits and $P_e$ the product using the **whole-circle** marginals $p_i$ of its variables. By the KL chain identity,
\[
 D(Q_e\Vert P_e)=D(Q_e\Vert Q_{e,1}\otimes Q_{e,2}\otimes Q_{e,3})
       +\sum_{i\in e}D(\mathrm{Ber}(p_{i,e})\Vert\mathrm{Ber}(p_i)).
\]
Every within-block change in any projected string belongs to a distinct adjacent pair on its physical variable circle. Their total is at most $J$. Since $\sum_i d_i=3m$ and $\sum_i B_i=J$, the average divergence over base clauses is at most
\[
 U=3\log(1+u^{-1})+\tfrac3r\log2+
 3(1-1/r)\log(1+v_0^{-1})+4\log\tau
       +3\beta(r\log u+\log v_0).
\]

Let $q_e=P_e[e\text{ fails}]$. If one Bernoulli bit is chosen independently for each original variable with its full-circle marginal, the failure probability at $e$ is exactly $q_e$, by distinctness of its three variables. Thus $\bar q\ge1/2-\epsilon$ in NO. For $A=u^{2r}v_0^2$ apply the elementary inequality $D(Q\Vert P)\ge\mathbb E_Q f-\log\mathbb E_P e^f$ to $f=-[e\text{ fails}]\log A$; it follows by nonnegativity of KL relative to the exponentially tilted law. Averaging and applying concavity of the logarithm yields
\[
 U\ge -c\log A-\log(1-\bar q+\bar q/A).
\]
The last term of $U$ that is proportional to $\beta$ is $(J/(2M))\log A$. For $\kappa=1/201$ and $\epsilon\le1/100000$, the assumption $C+J/2\le\kappa M$ would therefore imply that the following product is at least one:
\[
 \tau^4(38/37)^3\,2^{3/8}(264/263)^{21/8}
 \ A^{1/201}\left[(1+1/A)/2+(1-1/A)/100000\right].
\]
Its actual value is strictly less than one. The [exact Python checker](chunks.py) and [Lean 4.14 arithmetic certificate](chunks.lean) independently compare the integer numerator and denominator of its 1608th power. Python also verifies 1,536 offset/mixture examples, 330 empirical clause tables, and the within-block counting identity. The template-existence and global KL arguments are given above.

Thus all NO tours have weight below $H-M/201$, whereas a YES tour has weight at least $H-\epsilon M-v$. Nonnegative weights make the YES reward returned by a differential $\alpha$-algorithm at least $\alpha(H-\epsilon M-v)$. When $\alpha>1-(1/201)/(51/2)=10249/10251$, choose the source error and then $v/M$ small enough to separate these two intervals strictly. Adding two to every edge yields the same differential result for the metric palette $\{2,3,4\}$. The endpoint remains open under this proof.

## Resolution of the constant in this counting argument

The value $1/201$ is within $1/40200$ of an upper bound on the normalized gap obtainable by the two uniform moment bounds above. In fact even $\kappa=1/200$ cannot satisfy the derived product comparison for any integer block length and any choices of tilts. This limitation applies to this pair of union bounds.

To see this, set the tolerances and source error to zero and even discard the factor $1+1/A$, which favors success. At $\kappa=1/200$ the necessary logarithmic test becomes
\[
 (3/r)\log2+3\log(1+1/u)+(r/100)\log u
 +3(1-1/r)\log(1+1/v_0)+(1/100)\log v_0<\log 2.
\]
For $r\le3$ the first term suffices to rule this out. The minimum of the two variable-template terms is nondecreasing with $r$ since $u\ge1$. At $r=20$ its minimum is $3h(1/15)>\log2$, with minimizer $u=14$, so this also rules out $r\ge20$. For $4\le r\le19$ the individual minimizers, obtained by differentiating in the logarithm of each tilt, are $u=(300-r)/r$ and $v_0=(299r-300)/r$. Raising the comparison to power $100r$ gives rational checks. All sixteen optimized left sides strictly exceed their thresholds in [the verifier](chunks.py).

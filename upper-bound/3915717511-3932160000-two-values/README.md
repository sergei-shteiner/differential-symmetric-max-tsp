# A binary ceiling of 3915717511/3932160000

If $P\ne NP$, no deterministic polynomial-time algorithm guarantees a fixed differential ratio strictly greater than **$3915717511/3932160000$ (99.58184588%)** for symmetric Max-TSP on two weights. The previous binary ceiling was 99.58212590%.

## The 168-edge parity graph

Start with two copies of the previous 84-edge graph in its stored edge order. Add 28 to each endpoint index in the second copy, and apply the linear bijection of $\mathbb F_2^4$ with basis images $(1,2,6,11)$ to its labels. Concatenate the lists. In order, exchange the right endpoints at these pairs of zero-based edge indices.

~~~
(0,84)   (100,74)   (113,42)   (123,83)    (126,29)
(129,63) (146,66)   (166,41)   (136,123)   (165,40)
~~~

Each exchange acts on two edges with the same label. Every hub retains three distinct labels whose XOR is zero. All 16 honest simplex words therefore have even degree at every hub. There are 56 hubs on each side. Before the exchanges, the two copies supply a total of $2\cdot584944=1169888$ independent odd hubs over all 32,768 signed words. The exchanges increase this sum by 784 at the same contact count. [Resulting graph](parity_edges.txt)

| Statistic | Sum over all words | Mean per block |
| --- | ---: | ---: |
| Independent odd hubs | 1,170,672 | $73167/2048$ |
| All odd hubs | 1,835,008 | 56 |

For every one of the 2,048 syndromes the witness specifies an independent subset of its odd hubs. A maximum bipartite matching on the induced odd hubs independently checks its optimality. All syndromes have multiplicity 16 under the uniform distribution. [Witnesses](pin_witnesses.txt) · [Lean graph certificate](rewired_graph.lean)

## Cost of an arbitrary tour

Use the previous Chan simplex source and deterministic high-girth construction, replacing its base graph by the listed graph. Adding each of the 16 honest words as an offset balances the signs of every label, including repeated labels. Every NO assignment has signed-word distribution within total variation $\eta$ of uniform. The source error, lift girth and repetitions are chosen at fixed accuracy before input size varies.

For the binary construction take checker density $61/28$ and circle expansion $1+\delta$, where $\delta=1/20000$. The honest reference per block per sheet is $H=8\cdot168(1+61/28)=4272$. The existing local selector argument applied to any tour of weight $W$ on $b$ blocks and $h$ sheets gives $U+J\le2(Hhb-W)$, where $U$ counts odd hubs and $J$ counts rail disagreements. A single majority assignment changes $c$ contacts with $(1+\delta)c\le J$. Its independent pins $P$ and its total odd hubs $O$ satisfy $P\le U+c$ and $O\le U+2c$. Thus $(1-\delta)P+\delta O\le 2(Hhb-W)$. Taking the uniform means in the table gives $S=(1-\delta)73167/2048+56\delta$. The per-word quantity is bounded by 112, so every NO tour has $W\le (H-S/2+56\eta)hb$.

In YES the old assembly loses at most $v+168hb/g+168h\epsilon b$ for $v$ variables, girth $g$ and failed block fraction $\epsilon$. These losses can be made less than any fixed $\xi hb$. Nonnegative weights imply a differential $\alpha$-algorithm then returns weight at least $\alpha(H-\xi)hb$. For fixed $\alpha>1-S/(2H)$, choose $\xi,\eta$ so that $\alpha\xi+56\eta<\alpha H-H+S/2$. The result separates the NP-hard source cases. The exact endpoint is $1-S/(2H)=3915717511/3932160000$. [Binary arithmetic](rewired_binary.lean)

## Reproduction and proof scope

Run the binary portion of the [combined verifier](../679671907-682622976-three-values/verify_record.py) from the repository root with Python 3.10+ and Lean 4.14.

~~~sh
python3 -B upper-bound/679671907-682622976-three-values/verify_record.py --binary-only
~~~

The graph, its independent sets, the mean statistics and their conversion to the binary ceiling are checked in Python and Lean. Source hardness, template existence and assembly of a single YES tour use the [earlier reduction](../11616661281-11665408000-two-values/README.md). The [three-price proof](../679671907-682622976-three-values/README.md) uses the same graph.

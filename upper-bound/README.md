# Upper bounds for differential symmetric Max-TSP

The smallest project ceiling is **$7648544581/7682605056$ (99.55665461453%)** for exactly three or unrestricted rational weights. It already holds for prices 0, 96, and 155. On binary inputs and on the evenly spaced metric palette $2,3,4$, the ceiling is **$52274218043/52494336000$ (99.58068246258%)**. A deterministic polynomial-time algorithm guaranteeing a fixed ratio strictly above the applicable ceiling would imply $P=NP$. Whether 99% can be excluded remains open. [Three-price proof](7648544581-7682605056-three-values/README.md) · [Binary proof](52274218043-52494336000-two-values/README.md)

## Hardness records

Each row lowers the ceiling on at least one whole input class. The binary results also apply to unrestricted weights and extend to three prices. A row using a fixed nonuniform three-price palette can improve the three-price and unrestricted ceilings independently of the binary record. The first column gives the preceding directory-level record for the class improved in that row. The intermediate-record tables below give the individual steps within the early directories. [Algorithmic history](../lower-bound/README.md)

| Previous ceiling | New ceiling | Proof and verification |
| ---: | ---: | --- |
| $2629/2634$ | $497/498$ | [Alternating consistency gaps](497-498-alternating-wheel/WHEEL.md) · [Lean entropy bound](497-498-alternating-wheel/WheelEntropy.lean) |
| $497/498$ | $2449/2454$ | [Counting crossing endpoints](2449-2454-wheel/WHEEL64.md) · [Lean theorem](2449-2454-wheel/MainTheorem.lean) |
| $2449/2454$ | $485/486$ | [Shorter consistency wheel](485-486-three-price-embedding/wheel19.md) · [Lean certificate](485-486-three-price-embedding/Wheel19.lean) |
| $485/486$ | $461/462$ | [Uniform wheel](461-462-uniform-wheel/direct_wheel6.md) · [Endpoint lemmas](461-462-uniform-wheel/direct_endpoints.lean) |
| $461/462$ | $7163/7188$ | [Three-price construction](7163-7188-paired-contacts/transfer_split_medium.md) · [Binary construction](7163-7188-paired-contacts/transfer_split_pairs.md) · [Lean](7163-7188-paired-contacts/transfer_split_pairs.lean) |
| $7163/7188$ | $4699111/4718592$ | [Graph with 45 labelled edges](4699111-4718592-parity-graph/rewired.md) · [Lean witnesses](4699111-4718592-parity-graph/rewired.lean) |
| $4699111/4718592$ | $1566361/1572864$ | [Improved graph at the same city count](1566361-1572864-parity-graph/parity_graph.md) · [Lean certificate](1566361-1572864-parity-graph/parity_graph.lean) |
| $1566361/1572864$ | **$2159/2168$** | [Shorter circles with expansion above one](2159-2168-consistency-circles/README.md) · [Exact certificate](2159-2168-consistency-circles/verify_expansion.py) · [Lean and Python runner](2159-2168-consistency-circles/verify.py) |
| $2159/2168$ | **$37622936419/37779778560$** | [Three-price selector rewards](37622936419-37779778560-three-values/README.md) · [All local states in Lean](37622936419-37779778560-three-values/weighted_selector.lean) · [Runner](37622936419-37779778560-three-values/verify_rewards.py) |
| $2159/2168$ (two prices) | **$14520871599/14581760000$** | [42-edge labelled graph and shorter circles](14520871599-14581760000-two-values/README.md) · [Lean graph certificate](14520871599-14581760000-two-values/graph_certificate.lean) |
| $14520871599/14581760000$ (by embedding) | **$1621736621/1628741632$** | [Three-price construction on 0, 500, 767](1621736621-1628741632-three-values/README.md) · [Uniform price proof in Lean](1621736621-1628741632-three-values/uniform_selector.lean) · [Combined runner](1621736621-1628741632-three-values/verify_record.py) |
| $1621736621/1628741632$ | **$6794901749/6824337408$** | [One contact every seven gaps](6794901749-6824337408-three-values/README.md) · [Circle certificate](6794901749-6824337408-three-values/expansion_certificate.txt) · [Lean threshold](6794901749-6824337408-three-values/ternary_arithmetic.lean) |
| $6794901749/6824337408$ | **$90612209/91004928$** | [Restrictions at both zero and one checkers](90612209-91004928-three-values/README.md) · [Exact two-case checker](90612209-91004928-three-values/verify_expansion.py) · [Lean threshold](90612209-91004928-three-values/ternary_arithmetic.lean) |
| $14520871599/14581760000$ (two prices) | **$11616661281/11665408000$** | [84-edge parity graph](11616661281-11665408000-two-values/README.md) · [Finite witnesses in Lean](11616661281-11665408000-two-values/glued_graph.lean) |
| $90612209/91004928$ (three prices) | **$362447675/364019712$** | [Weighted reduction for every tour](362447675-364019712-three-values/README.md) · [Combined verifier and axiom check](362447675-364019712-three-values/verify_record.py) |
| $11616661281/11665408000$ (two prices) | **$3915717511/3932160000$** | [168-edge graph and binary reduction](3915717511-3932160000-two-values/README.md) · [Witness certificate](3915717511-3932160000-two-values/rewired_graph.lean) |
| $362447675/364019712$ (three prices) | **$679671907/682622976$** | [Four ranges for the crossing count and the resulting tour gap](679671907-682622976-three-values/README.md) · [Combined verification](679671907-682622976-three-values/verify_record.py) |
| $3915717511/3932160000$ (two prices) | **$696997416973/699924480000$** | [336-edge graph and binary reduction](696997416973-699924480000-two-values/README.md) · [Lean pin certificate](696997416973-699924480000-two-values/doubled_graph.lean) |
| $679671907/682622976$ (three prices) | **$87177447/87556096$** | [Refined circle expansion and 336-edge graph](87177447-87556096-three-values/README.md) · [Combined verifier](87177447-87556096-three-values/verify_record.py) |
| $87177447/87556096$ (three prices) | **$85145831/85524480$** | [Contacts exposing one signal and one rail](85145831-85524480-mixed-ports-three-values/README.md) · [Lean local inequality](85145831-85524480-mixed-ports-three-values/contact_core.lean) · [Combined verifier](85145831-85524480-mixed-ports-three-values/verify_record.py) |
| $696997416973/699924480000$ (two prices) | **$21781137407/21872640000$** | [63-edge component and binary reduction](21781137407-21872640000-two-values/README.md) · [Lean graph certificate](21781137407-21872640000-two-values/component_graph.lean) |
| $85145831/85524480$ (three prices) | **$11175373/11225088$** | [Mixed contacts on the 63-edge component](11175373-11225088-three-values/README.md) · [Lean bound for arbitrary tour observations](11175373-11225088-three-values/component_mixed.lean) |
| $21781137407/21872640000$ (two prices) | **$130686684449/131235840000$** | [Two relabelled components joined into one binary test](130686684449-131235840000-two-values/README.md) · [Graph certificate](130686684449-131235840000-two-values/merged_graph.lean) |
| $11175373/11225088$ (three prices) | **$1005782429/1010257920$** | [Mixed contacts on the joined 126-edge test](1005782429-1010257920-three-values/README.md) · [Physical tour and majority check](1005782429-1010257920-three-values/check_physical.py) |
| $130686684449/131235840000$ (two prices) | **$4247302199/4265164800$** | [Zero-side crossing discounts for the binary circle period](4247302199-4265164800-two-values/README.md) · [Exact circle check and Lean transfer](4247302199-4265164800-two-values/verify_record.py) |
| $4247302199/4265164800$ (two prices) | **$8494602451/8530329600$** | [A 252-contact test with two crossed edges](8494602451-8530329600-two-values/README.md) · [Graph and circle verification](8494602451-8530329600-two-values/verify_binary.py) |
| $1005782429/1010257920$ (three prices) | **$2011564369/2020515840$** | [The 252-edge graph on the same three prices](2011564369-2020515840-three-values/README.md) · [Transfer for every tour](2011564369-2020515840-three-values/cross_mixed.lean) |
| $2011564369/2020515840$ (three prices) | **$1048942039/1053609984$** | [Two costs of the same boundary count](1048942039-1053609984-three-values/README.md) · [Exact circle and tour checks](1048942039-1053609984-three-values/verify_record.py) |
| $1048942039/1053609984$ (three prices) | **$283815437/285078528$** | [Period-seven expansion of $92/57$](283815437-285078528-three-values/README.md) · [Exact certificate and Lean transfer](283815437-285078528-three-values/verify_record.py) |
| $8494602451/8530329600$ (two prices) | **$580826189/583270400$** | [Coupled boundary counts on the original binary boxes](580826189-583270400-two-values/README.md) · [Circle and tour verification](580826189-583270400-two-values/verify_record.py) |
| $580826189/583270400$ (two prices) | **$13068573703/13123584000$** | [Refining the period-61 binary boxes](13068573703-13123584000-two-values/README.md) · [Circle and tour verification](13068573703-13123584000-two-values/verify_record.py) |
| $283815437/285078528$ (three prices) | **$24408386541127/24517013520384$** | [Evaluating the period-seven table at a larger expansion](24408386541127-24517013520384-three-values/README.md) · [Circle and tour verification](24408386541127-24517013520384-three-values/verify_record.py) |
| $24408386541127/24517013520384$ (three prices) | **$135731273/136335360$** | [Conditioning on a marked double crossing](135731273-136335360-three-values/README.md) · [Circle and tour verification](135731273-136335360-three-values/verify_record.py) |
| $135731273/136335360$ (three prices) | **$1394220875/1400426496$** | [Refining the two ranges of the marked crossing count](1394220875-1400426496-three-values/README.md) · [Circle and tour verification](1394220875-1400426496-three-values/verify_record.py) |
| $1394220875/1400426496$ (three prices) | **$3047400877/3060965376$** | [Five crossing-count ranges with finite-population sampling](3047400877-3060965376-three-values/README.md) · [Circle and tour verification](3047400877-3060965376-three-values/verify_record.py) |
| $3047400877/3060965376$ (three prices) | **$357782255/359374848$** | [Two partitions of marked crossings on 18,815 boxes](357782255-359374848-three-values/README.md) · [Circle and tour verification](357782255-359374848-three-values/verify_record.py) |
| $357782255/359374848$ (three prices) | **$826590001/830269440$** | [Three nested forbidden sets in the zero-checker matching](826590001-830269440-three-values/README.md) · [Circle and tour verification](826590001-830269440-three-values/verify_record.py) |
| $826590001/830269440$ (three prices) | **$579833237/582414336$** | [Finer intervals for the fraction of marked double crossings](579833237-582414336-three-values/README.md) · [Circle and tour verification](579833237-582414336-three-values/verify_record.py) |
| $579833237/582414336$ (three prices) | **$5761273697/5786919936$** | [Exact shrinking-pool probabilities for three nested prefixes](5761273697-5786919936-three-values/README.md) · [Circle and tour verification](5761273697-5786919936-three-values/verify_record.py) |
| $5761273697/5786919936$ (three prices) | **$1912139129/1920651264$** | [Refined prefix bounds with 21 additional transfer parameter vectors](1912139129-1920651264-three-values/README.md) · [Circle and tour verification](1912139129-1920651264-three-values/verify_record.py) |
| $13068573703/13123584000$ (two prices) | **$2904126271/2916352000$** | [Three labelled switches in the 252-edge graph](2904126271-2916352000-two-values/README.md) · [Independent odd sets and binary tour bound](2904126271-2916352000-two-values/verify_record.py) |
| $1912139129/1920651264$ (three prices) | **$424919617/426811392$** | [The switched graph with prices 0, 96, 155](424919617-426811392-three-values/README.md) · [Physical and circle verification](424919617-426811392-three-values/verify_record.py) |
| $2904126271/2916352000$ (two prices) | **$13068561739/13123584000$** | [Connected 504-contact test and nine endpoint exchanges](13068561739-13123584000-two-values/README.md) · [Graph and word witnesses](13068561739-13123584000-two-values/verify_record.py) |
| $424919617/426811392$ (three prices) | **$273162467/274378752$** | [The same graph at prices 0, 96 and 155](273162467-274378752-three-values/README.md) · [Every-tour inequality at the new size](273162467-274378752-three-values/paired_mixed_504.lean) |
| $13068561739/13123584000$ (two prices) | **$52274218043/52494336000$** | [The 1,008-contact test](52274218043-52494336000-two-values/README.md) · [All 21 strict improvements](52274218043-52494336000-two-values/HISTORY.md) · [Graph and word witnesses](52274218043-52494336000-two-values/verify_record.py) |
| $273162467/274378752$ (three prices) | **$7648544581/7682605056$** | [The 1,008-contact test at prices 0, 96 and 155](7648544581-7682605056-three-values/README.md) · [Every-tour inequality at the new size](7648544581-7682605056-three-values/paired_mixed_1008.lean) |

The starting benchmark, $2629/2634$, follows by reversing binary rewards in the ordinary Min-TSP hardness result $2639/2634$ of Liu, Spalding-Jamieson and Zheng. Monnot had earlier stated differential ceilings of $649/650$ for instances with prices drawn from $a,a+1,\ldots,a+5$ ($a\ge0$) and $741/742$ for two weights. [Liu et al., Theorem 1.1](https://arxiv.org/html/2611.09421v1) · [Monnot, Proposition 3.4](https://doi.org/10.1016/S0020-0190(01)00287-3) · [Benchmark derivation](../README.md#results-against-the-literature)

## Intermediate records

### Consistency wheels

| Wheel density | Ceiling | Change and verification |
| ---: | ---: | --- |
| $34/5$ | $2593/2598$ · 99.80754% | Four gaps of six checker steps and one of five per period. [Proof](497-498-alternating-wheel/gap_wheel.md) · [Exact certificate](497-498-alternating-wheel/gap_wheel_certificate.py) |
| $13/2$ | $497/498$ · 99.79920% | Alternate gaps of six and five. [Proof](497-498-alternating-wheel/WHEEL.md) · [Entropy in Lean](497-498-alternating-wheel/WheelEntropy.lean) · [Subsequent Lean decision reduction](2449-2454-wheel/OriginalThreshold.lean) |
| $32/5$ | $2449/2454$ · 99.79625% | Condition on the matching endpoints permitted by a minimum violating cut. [Proof](2449-2454-wheel/WHEEL64.md) · [Lean theorem for real ratios](2449-2454-wheel/MainTheorem.lean) |
| $19/3$ | $485/486$ · 99.79424% | Use gaps of five, five and six, with separate estimates for few or many crossing matching edges. [Proof](485-486-three-price-embedding/wheel19.md) · [Lean certificate](485-486-three-price-embedding/Wheel19.lean) · [Exponent estimate](485-486-three-price-embedding/Wheel19Exponent.lean) |
| $31/5$ | $2377/2382$ · 99.79009% | The choice of a canonical violating cut rules out additional short patterns. [Proof](461-462-uniform-wheel/wheel31.md) · [Lean certificate](461-462-uniform-wheel/Wheel31.lean) |
| $37/6$ | $473/474$ · 99.78903% | Apply the endpoint restriction at marked and ordinary crossings. [Six-contact certificate](461-462-uniform-wheel/all_boundaries.py) · [Matching argument](461-462-uniform-wheel/wheel73.md) |
| $73/12$ | $467/468$ · 99.78632% | Sampling without replacement sharpens the estimate at marked endpoints. [Proof](461-462-uniform-wheel/wheel73.md) · [Sampling lemma in Lean](461-462-uniform-wheel/MarkedPGF.lean) · [Strict margin](461-462-uniform-wheel/GapBudget.lean) |
| $6$ | $461/462$ · 99.78355% | One contact per five checkers gives a leading cost of 231 cities per equation and a limiting loss of half a unit. [Proof](461-462-uniform-wheel/direct_wheel6.md) · [Exact probability checks](461-462-uniform-wheel/direct_wheel6.py) · [Endpoint lemmas in Lean](461-462-uniform-wheel/direct_endpoints.lean) · [Strict margin](461-462-uniform-wheel/GapBudget.lean) |

### Paired contacts

Each row improves the binary ceiling or the three-price ceiling then available. The two sequences coincide again at $7163/7188$.

| Construction | Two prices | Exactly three prices | Proof and verification |
| ---: | ---: | --- |
| Eight-city selector and two clause cliques | $395/396$ | $395/396$ by embedding | 99 cities per source equation. [Proof](7163-7188-paired-contacts/transfer_rails.md) · [Local Lean verification](7163-7188-paired-contacts/transfer_rails.lean) |
| Clique on unused contact ports or marked reward-two edges | $383/384$ | $371/372$ | The binary graph saves three cities per equation. The ternary graph counts a half-unit of loss against 186 units of reward per equation. [Both constructions](7163-7188-paired-contacts/marked_triangles.md) · [Finite checks](7163-7188-paired-contacts/direct_triangle_check.py) |
| Contracted circles with $7/3$ checker pairs per contact | $319/320$ | $307/308$ | Fewer paid sites enforce consistency on both circles. [Proof](7163-7188-paired-contacts/direct_contracted.md) · [Exact cut certificates](7163-7188-paired-contacts/direct_contracted.py) |
| Alternating gaps of four and five | $311/312$ | $299/300$ | Canonical cuts permit $9/4$ checker pairs per contact. [Proof](7163-7188-paired-contacts/direct_contracted_canonical.md) · [Exact cut certificates](7163-7188-paired-contacts/direct_contracted_canonical.py) |
| Seven checker sites per marked interval | — | $7211/7236$ | An expansion bound with coefficient $67/100$ yields a 108-unit budget per equation. [Proof](7163-7188-paired-contacts/transfer_split_medium.md) · [Exact interval checks](7163-7188-paired-contacts/transfer_split_medium.py) |
| Eight sites with two checker types | — | $39861/40000$ | Type-preserving matchings give an independent 99.65250% ceiling. [Proof](7163-7188-paired-contacts/wires_typed.md) · [Exact certificates](7163-7188-paired-contacts/wires_typed.py) |
| Eight sites with sharper run counting | — | $7163/7188$ | With budget 120 and loss tending to $250/599$ per equation, the ceiling reaches 99.65220%. [Proof](7163-7188-paired-contacts/transfer_split_medium.md#eight-gap-improvement) · [Majority decoder in Lean](7163-7188-paired-contacts/transfer_split_medium.lean) |
| Two clause occurrences per binary contact | $7163/7188$ | Same by embedding | The binary construction halves both the limiting budget and the loss. [Proof](7163-7188-paired-contacts/transfer_split_pairs.md) · [Lean](7163-7188-paired-contacts/transfer_split_pairs.lean) |

### Parity graphs

| Construction | Ceiling | What changes |
| --- | ---: | --- |
| Count isolated odd vertices | $829/832$ · 99.63942% | An odd vertex with no odd neighbour cannot be paired in the matching on odd vertices. [Proof](4699111-4718592-parity-graph/vector_cycle.md) |
| Use the matching recurrence on the cubic tree | $1-(11/3-2\sqrt{3})/52$ · 99.61045% | The limiting matching calculation raises the expected loss for a random word. [Proof](4699111-4718592-parity-graph/vector_cycle.md) · [Tree recurrence in Lean](4699111-4718592-parity-graph/vector_matching.lean) |
| Lift the finite base $K_{3,3}$ | $1243/1248$ · 99.59936% | The mean independent-set size per base edge is $5/24$. [Finite-base argument](4699111-4718592-parity-graph/vector_lift.md) |
| Lift a ten-vertex cubic bipartite base | $132583/133120$ · 99.59660% | The 512 possible even sets of odd vertices have total certified loss 1,611. [Proof](4699111-4718592-parity-graph/vector_lift.md) · [Lean enumeration](4699111-4718592-parity-graph/vector_lift.lean) |
| Repeat each of fifteen simplex coordinates three times | $1193221/1198080$ · 99.59443% | The independent-set witnesses total 310,976 over the 32,768 possible words. [Proof](4699111-4718592-parity-graph/vector_label.md) · [Lean witnesses](4699111-4718592-parity-graph/vector_label.lean) |
| Put ten contacts on 22 checker sites | $1174789/1179648$ · 99.58810% | The cost per physical occurrence falls from 26 cities to $128/5$. [Proof](4699111-4718592-parity-graph/short_circle.md) · [Cut certificate](4699111-4718592-parity-graph/short_circle.py) · [Finite NO bound in Lean](4699111-4718592-parity-graph/short_circle.lean) |
| Rewire the 45 labelled edges | **$4699111/4718592$ · 99.58714%** | The cost stays fixed and the total witness size rises to 311,696. [Proof](4699111-4718592-parity-graph/rewired.md) · [Labelled graph](4699111-4718592-parity-graph/rewired_edges.txt) · [Lean witnesses](4699111-4718592-parity-graph/rewired.lean) |

### Improved 45-edge parity graph

The new graph raises the independent-set sum over all 32,768 input words from 311,696 to 312,144, with 1,152 cities per block per sheet in both constructions. Lean computes witnesses directly from the graph. The linked proof gives the reduction for arbitrary tours and identifies the parts formalized in Lean. [Written reduction](1566361-1572864-parity-graph/parity_graph.md) · [Python and Lean runner](1566361-1572864-parity-graph/verify_graph.py)

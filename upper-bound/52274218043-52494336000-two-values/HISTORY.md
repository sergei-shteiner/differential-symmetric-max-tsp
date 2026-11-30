# Strict intermediate records on 1,008 contacts

Every row has a higher sum of independent pins across the 2,048 syndrome representatives than the preceding row. The two ceilings follow with the same physical prices and expansion parameters as the final record. The starting comparison is two disjoint copies of the previous 504-contact graph, with pin sum 439,432. The final connected graph has 439,490. [Previous binary graph](../13068561739-13123584000-two-values/parity_edges.txt) · [Executable history](history.py)

In the first seven rows, each construction starts afresh from the previous 504-contact graph. The basis column lists the images of labels 1, 2, 4 and 8 in the second copy. The edge indices refer to the first and second copies separately. Subsequent exchanges act cumulatively on the concatenated 1,008-edge list, with indices starting at zero throughout.

| Pin sum | Basis | Exchanged indices | Binary ceiling | Three-price ceiling |
| ---: | --- | --- | ---: | ---: |
| 439,433 | 15,5,4,8 | 108, 10 | 20909698583/20997734400 | 15297097997/15365210112 |
| 439,436 | 15,5,4,8 | 68, 32 | 26137122481/26247168000 | 3824274383/3841302528 |
| 439,437 | 15,5,4,8 | 74, 40 | 34849496309/34996224000 | 5099032459/5121736704 |
| 439,438 | 13,6,2,3 | 40, 275 | 10454848793/10498867200 | 7648548611/7682605056 |
| 439,439 | 2,1,4,12 | 456, 179 | 104548486933/104988672000 | 2185299581/2195030016 |
| 439,440 | 2,3,8,12 | 368, 456 | 2178093457/2187264000 | 318689519/320108544 |
| 439,441 | 5,10,1,2 | 494, 456 | 104548484939/104988672000 | 15297096757/15365210112 |
| 439,449 | — | 456, 977 | 34849492321/34996224000 | 5099031839/5121736704 |
| 439,456 | — | 251, 544 | 3267139687/3280896000 | 478034201/480162816 |
| 439,457 | — | 40, 527 | 104548468987/104988672000 | 15297094277/15365210112 |
| 439,460 | — | 150, 662 | 26137116499/26247168000 | 546324779/548757504 |
| 439,465 | — | 73, 614 | 104548461011/104988672000 | 15297093037/15365210112 |
| 439,468 | — | 480, 1005 | 5227422901/5249433600 | 3824273143/3841302528 |
| 439,470 | — | 332, 571 | 5808247557/5832704000 | 849838459/853622784 |
| 439,473 | — | 297, 992 | 6969896869/6999244800 | 5099030599/5121736704 |
| 439,475 | — | 184, 914 | 104548451041/104988672000 | 15297091487/15365210112 |
| 439,480 | — | 147, 943 | 13068555757/13123584000 | 1912136339/1920651264 |
| 439,483 | — | 91, 610 | 20909688613/20997734400 | 15297090247/15365210112 |
| 439,484 | — | 67, 871 | 26137110517/26247168000 | 3824272523/3841302528 |
| 439,486 | — | 26, 788 | 52274220037/52494336000 | 7648544891/7682605056 |
| 439,490 | — | 143, 634 | 52274218043/52494336000 | 7648544581/7682605056 |

The shared verifier reconstructs all 21 graphs, checks their labels and connectivity, solves every induced bipartite matching independently, and checks that the reconstructed final list equals the archived [edge list](parity_edges.txt).

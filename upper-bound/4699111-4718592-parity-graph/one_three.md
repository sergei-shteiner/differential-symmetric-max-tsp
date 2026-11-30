# Four equality ports with unequal polarity classes

Consider a checker with four independent, single-incidence exterior wires. A used wire earns one half locally. Each observed bit differing from its legal prediction costs one half. All internal rewards are 0, 1 or 2. The local certificate must upper-bound the score plus the smaller discrepancy to the two legal profiles for every internal linear forest and compatible exterior mask. The two honest choices reach the same local ceiling. Their positive internal subgraphs may be disconnected and may have arbitrary numbers of cities.

If the legal profiles occupy port 0 alone in mode A and ports 1,2,3 in mode B, **the common ceiling is at least 8.5**. In particular this change of polarity cannot make a four-wire checker cheaper than the previous eight-unit construction.

Let $i$ be the number of occupied ports in the singleton class, and $j$ the number in the other class. Exterior reward plus the smaller discrepancy equals

$$\frac{i+j+\min(1-i+j,3-j+i)}{2}
  =\frac12+\min(j,1+i).$$

For any forest $F$ the largest value occurs when every port of degree below two is occupied. Write $K$ for the internal reward in mode A. The necessary and sufficient local inequality is

$$w(F)+\min(\#\text{free among }1,2,3,\ 1+[0\text{ is free}])\le K.$$

The required honest forest rewards are $K$ and $K-1$, respectively. In mode A all three inactive ports have positive internal degree two. Removing any positive edge touching one of them releases one exterior slot, or two when both ends are inactive. The displayed inequality forces its reward to be at least the number of these incidences. So $K\ge6$.

As in the [two-versus-two proof](../7163-7188-paired-contacts/forest_profiles.md), retain only the positive edges of the two honest forests. In mode B the inactive singleton must have degree two, and the other three vertices have degree at most one. Match exclusive nonport vertices across the forests until the smaller set is exhausted. No witness has two of its own vertices identified. A forest of the merged graph lifts, preserving all port degrees and its total reward, by choosing a maximal-weight representative of each selected edge. Therefore identified edges with unequal rewards would contradict the original bound on one honest forest. An extra edge compatible with the entire A witness immediately violates the bound. An extra positive edge compatible with the entire B witness also violates it: at least one of its three initially free ports stays free after adding one edge, so the penalty remains at least one. These are the fast rejection tests used in the [shared gluing checker](../7163-7188-paired-contacts/forest_profiles.cpp).

Enumeration of both polarities, including either order of their nonport counts, gives the following completely finite result.

| $K$ | A templates | B templates | Gluings | Unions needing full forest enumeration | Feasible |
|---:|---:|---:|---:|---:|---:|
| 6 | 64 | 872 | 2,386,686 | 2,166 | 0 |
| 7 | 557 | 2,817 | 508,715,862 | 201,768 | 0 |

The [driver](one_three.py) reproduces the enumeration with Python and a C++17 compiler. For $K\le7$ there are at most $2K-6$ nonports in A and $2(K-1)-2$ in B; after gluing the common support has at most 14 vertices. The result excludes $K=6,7$ and hence gives the claimed lower bound $H=K+1/2\ge8.5$. Attainability at 8.5 is open in this check.

The alternative zero-versus-four polarity has $H\ge8$ directly. In the empty-exterior honest state, all four ports are saturated; deleting one internal edge releases up to two of them. The sum of their eight incidences gives the bound. Together with the [two-versus-two certificate](../7163-7188-paired-contacts/forest_profiles.md), every split of four rail ports has cost at least eight in this model.

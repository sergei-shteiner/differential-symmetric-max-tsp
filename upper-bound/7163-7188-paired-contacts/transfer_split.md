# Changing how a circle edge splits its reward

Consider the weighted construction with rail reward 1 and source weight $1/2$ per violated circle equality. The splitting identities are local to the tour compiler. They hold independently of the existence of any particular family of source amplifiers, including the [weighted premise under review](transfer_weighted.md). Fix an orientation on each circle. The accounting below permits separate choices for each edge, on each of the two checker rails. A circle site is either one rail of a checker or the rail of a contact. Write $p_i\in\{0,1\}$ for its predicted activity and $s_e\in\{0,1\}$ for the actual use of an edge.

On an oriented edge $e=ij$ choose a real $t_e\in[-1/2,1/2]$. Charge $1/2+t_e$ for $1\to0$ and $1/2-t_e$ for $0\to1$. The directed charge minus the ordinary half-unit error is $t_e(p_i-p_j)$. Over a circle the difference is exactly
$$
\sum_i (t_{\rm out(i)}-t_{\rm in(i)})p_i.
$$
For constant $t_e$ this vanishes. For varying $t_e$ subtracting the displayed site bias recovers the ordinary source error for every prediction. One can equally put the bias into the mode-dependent right hand side of a local certificate.

## Normal form of the local inequality

Write $\theta=1/2+t_e$ at the outgoing end of $e$ and $\theta=1/2-t_e$ at the incoming end. Charge $\theta$ for a missing predicted edge ($p=1,s=0$) and $1-\theta$ for an unexpected edge ($p=0,s=1$). Given a disagreement at the ends this pays exactly its directed charge, whichever value the common observation takes. Let $\beta$ denote the actual fraction of the physical edge's unit reward credited to this port. The two endpoint fractions of an edge sum to one. Set $r=\beta-\theta$, so residuals on the two ends sum to zero.

On a single port a four-case identity gives
$$
\beta s+\theta p(1-s)+(1-\theta)(1-p)s
=\theta p+s(1-p)+r s.
$$
For the two legs of any selected rail the coefficients $\theta$ sum to $1+t_{\rm out}-t_{\rm in}$. The site bias cancels this last difference. For a checker with fixed internal forest $F$ and all four observations, its minimum local score plus corrected decoding charge is therefore
$$
w(F)+1+\min(s_0+s_1,s_2+s_3)+\sum_{i=0}^{3}r_i s_i .
$$
In particular *all* location-dependent directed prices with $\beta=\theta$ give the same state-by-state certificate as splitting every physical reward equally. Reversing either circle has no effect.

## Tight honest profiles force off-diagonal residuals to vanish

Suppose every device certificate is tight on each of its two honest profiles. This includes honest internal linear forests with any number of components. Each checker port $i$ is used in one of them. Starting in that profile keep the internal forest and remove just the external incidence at $i$. This is a permitted local degree state. The smaller of the two observed rail counts remains zero. The normal-form score changes by $-r_i$, hence the upper bound on this state forces $r_i\ge0$.

The same observation applies to a circle port of a weighted contact. In its honest active profile the signal count is zero. With both or just one circle leg observed, choosing the active label gives the same corrected rail contribution of one. The idle label gives the number of observed circle legs plus one for the signal mismatch, hence cannot improve that minimum. Removing a circle incidence therefore again changes the minimum only by $-r_i$.

As each edge joins two ports with $r_i\ge0$ and the two residuals sum to zero, both residuals vanish. For a checker the remaining honest upper bound is $1+w(F)$ in each mode, so the internal reward of the two honest forests must be equal. This obstruction covers separate orientations, varying directed prices along a circle and two different circulations for charge and financial allocation, within this additive, mode-tight certificate. Certificates allowing honest slack or using correlations between distinct blocks require a further argument.

The [Lean 4.14 identities](transfer_split.lean) use doubled integer units. A common denominator gives the same result for all rational choices. The algebra above also covers arbitrary real splits.

import exact_branch
import finite_guarantee

namespace RouteGuarantee
open DifferentialTSP
variable {V : Type} [DecidableEq V]

/-- The function never consults the extremal tours. Large-case candidates
    are delayed so an implementation can skip them entirely for small n. -/
def select (w : V → V → Int) (depot : V) (stops : List V)
    (candidates : Unit → Tour stops × Tour stops) : Tour stops :=
  if 10000 ≤ stops.length+1 then
    let pair := candidates ()
    FiniteGuarantee.better (tourCost w depot) pair.1 pair.2
  else ExactBranch.exactTour w depot stops

omit [DecidableEq V] in
private theorem select_shift (w : V → V → Int) (u v : V → Int) (depot : V) {stops : List V}
    (a b : Tour stops) :
    FiniteGuarantee.better (tourCost w depot) a b =
      FiniteGuarantee.better (tourCost (AssignmentCenter.residual w u v) depot) a b := by
  unfold FiniteGuarantee.better
  simp only [AssignmentCenter.residual_tour]
  split <;> split <;> first | rfl | omega

/-- The remaining graph and subroutine hypotheses are confined to the
    large branch. Every score for a route is computed from its actual edges.
    Specialize lo and hi to extremal tours to recover the differential bound. -/
theorem route77 (w : V → V → Int) (depot : V) (stops : List V)
    (candidates : Unit → Tour stops × Tour stops) (lo hi : Tour stops)
    (large_case : 10000 ≤ stops.length+1 →
      ∃ (u v : V → Int) (mu Q S : Int),
      let score := tourCost (AssignmentCenter.residual w u v) depot (stops := stops)
      0 ≤ score lo ∧ score lo ≤ score hi ∧ mu ≤ score hi ∧
      (stops.length : Int)*(2*score lo-mu) ≤ 2*score lo ∧
      399*score hi ≤ 400*Q ∧ ((stops.length : Int)-2)*(Q-S) ≤ Q ∧
      ((stops.length : Int)+13)*(3*S+mu-4*score (candidates ()).2) ≤ 123*score hi ∧
      4*score hi ≤ 5*score (candidates ()).1) :
    77*tourCost w depot hi + 23*tourCost w depot lo ≤
      100*tourCost w depot (select w depot stops candidates) := by
  by_cases h : 10000 ≤ stops.length+1
  · obtain ⟨u, v, mu, Q, S, h0, h1, h2, h3, h4, h5, h6, h7⟩ := large_case h
    rw [select, if_pos h, select_shift w u v]
    exact FiniteGuarantee.large_tour77 w u v depot lo hi _ _ mu Q S
      (by omega) h0 h1 h2 h3 h4 h5 h6 h7
  · rw [select, if_neg h]
    exact ExactBranch.guarantee77 w depot lo hi

#print axioms route77

end RouteGuarantee

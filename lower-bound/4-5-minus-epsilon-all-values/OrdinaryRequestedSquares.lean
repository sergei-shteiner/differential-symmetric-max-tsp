import OrdinaryExchangeSquares
import Mathlib.Data.Finset.Card

/-! A square visited twice by one eligible whole triangle in the relaxed
cover. Label its outgoing triangle vertex 0 and the transferred rim neighbour
1. Transfer the outgoing crossing edge to G₁ and the rim edge 01 to G₂.
This cuts that triangle and protects every other whole cycle visiting the
square, even when other vertices have selected half-edges. The statement
also allows a matching rim whose far endpoint selects an unpaired half. -/
namespace OrdinaryRequestedSquares
open OrdinaryColors OrdinaryExchangeSquares PathSplice
abbrev Corner := Fin 4

/-- The three possible pairings of four corners. -/
def mate (d : Fin 3) : Corner → Corner := if d=0 then
  fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
else if d=1 then fun i => match i with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
else fun i => match i with | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1

private theorem partners : ∀ (d : Fin 3) (q j : Corner), q≠0 → q≠mate d 0 →
    j≠0 → j≠q → mate d j=0 ∨ mate d j=q := by decide

private theorem eq_edge (a b c d : Nat) : edge a b=edge c d ↔
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by simp only [edge,Prod.mk.injEq]; omega

/-- A rounded edge has at least one selected incidence in the split graph.
A whole-cycle city has both of its selected incidences on its own cycle. -/
def Closed (inc : Nat → Finset Nat) (c : Finset Nat) := ∀ x ∈ c, inc x ⊆ c

theorem no_rounded_crossing (inc : Nat → Finset Nat) (base : Finset Edge)
    (fromPort : ∀ x y, edge x y ∈ base → y ∈ inc x ∨ x ∈ inc y)
    {c t : Finset Nat} (hc : Closed inc c) (ht : Closed inc t) (dis : Disjoint c t)
    {x y : Nat} (hx : x∈c) (hy : y∈t) : edge x y ∉ base := by
  intro found
  rcases fromPort x y found with h|h
  · exact Finset.disjoint_left.mp dis (hc x hx h) hy
  · exact Finset.disjoint_left.mp dis hx (ht y hy h)

/-- Two original incidences on a simple cycle exhaust the city's demand. -/
theorem closed_of_two (inc : Nat → Finset Nat) (c : Finset Nat)
    (cap : ∀ x ∈ c, (inc x).card ≤ 2)
    (cycle : ∀ x ∈ c, ∃ a ∈ c, ∃ b ∈ c, a≠b ∧ a∈inc x ∧ b∈inc x) : Closed inc c := by
  intro x hx
  obtain ⟨a,ha,b,hb,ab,ia,ib⟩ := cycle x hx
  have sub : ({a,b} : Finset Nat) ⊆ inc x := by
    intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [ab] using cap x hx)
  rw [← eq]; intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl <;> assumption

/-- Actual multiset of G₂ after a single square's exchange. The rounded
cover is simple before adding the perfect matching. -/
def after (matching base : Finset Edge) (cut side : Edge) : Multiset Edge :=
  matching.val + (base.erase cut).val + {side}

private theorem multiplicity (matching base : Finset Edge) (cut side e : Edge) :
    (after matching base cut side).count e =
      (if e∈matching then 1 else 0) + (if e≠cut ∧ e∈base then 1 else 0) +
      (if e=side then 1 else 0) := by
  classical
  rw [after,Multiset.count_add,Multiset.count_add,Multiset.count_eq_of_nodup matching.nodup,
    Multiset.count_eq_of_nodup (base.erase cut).nodup,Multiset.count_singleton]
  simp only [Finset.mem_val,Finset.mem_erase]

/-- For either orientation, label the outgoing vertex 0, the other
triangle vertex q, and the third, external city y. Any disjoint whole cycle
meeting the square has a corner at which *every* incident edge is simple
after the exchange. This is stronger than leaving its requested matching
edge undoubled. Further edge removals can only decrease multiplicities. -/
theorem handles_requests (site : Corner → Nat) (inject : Function.Injective site)
    (d : Fin 3) (q : Corner) (y : Nat) (different : q≠0) (twoEdges : q≠mate d 0)
    (exterior : ∀ j, y≠site j) (inc : Nat → Finset Nat) (matching base : Finset Edge)
    (partnerEdge : ∀ j z, edge (site j) z ∈ matching ↔ z=site (mate d j))
    (fromPort : ∀ a b, edge a b ∈ base → b∈inc a ∨ a∈inc b)
    (rim : edge (site 0) (site 1) ∈ matching → ∃ z ∈ inc (site 1), site 1 ∉ inc z)
    (whole : Closed inc {site 0,site q,y}) (outgoing : edge (site 0) y ∈ base) :
    let cut := edge (site 0) y
    let side := edge (site 0) (site 1)
    cut ∈ base ∧ (after matching base cut side).count cut = 0 ∧
    ∀ c : Finset Nat, Closed inc c → (∀ x ∈ c, ∀ z ∈ inc x, x ∈ inc z) → Disjoint c {site 0,site q,y} →
      ∀ j, site j∈c → ∀ z, (after matching base cut side).count (edge (site j) z) ≤ 1 := by
  dsimp only
  let tri : Finset Nat := {site 0,site q,y}
  have t0 : site 0 ∈ tri := by simp [tri]
  have tq : site q ∈ tri := by simp [tri]
  have om : edge (site 0) y ∉ matching := fun h => exterior _ ((partnerEdge _ _).mp h)
  have os : edge (site 0) y ≠ edge (site 0) (site 1) := by
    rw [Ne,eq_edge]; have := exterior 1; have := exterior 0; tauto
  refine ⟨outgoing,by simp [multiplicity,om,os],?_⟩
  intro c hc reciprocal dis j hj z
  have dis' : Disjoint c tri := dis
  have diff0 : j ≠ 0 := fun h => Finset.disjoint_left.mp dis' (h ▸ hj) t0
  have diffq : j ≠ q := fun h => Finset.disjoint_left.mp dis' (h ▸ hj) tq
  have mateIn : site (mate d j) ∈ tri := by
    rcases partners d q j different twoEdges diff0 diffq with h|h
    · rw [h]; exact t0
    · rw [h]; exact tq
  have distinct : site j ≠ site 0 := fun h => diff0 (inject h)
  have noAddedMatch (hs : edge (site j) z = edge (site 0) (site 1)) : edge (site 0) (site 1) ∉ matching := by
    have onSide : site j = site 1 := by rw [eq_edge] at hs; tauto
    intro member
    obtain ⟨v,hv,missing⟩ := rim member
    exact missing (reciprocal _ (onSide ▸ hj) _ hv)
  rw [multiplicity]
  by_cases hm : edge (site j) z ∈ matching
  · have eq := (partnerEdge j z).mp hm
    have nb := no_rounded_crossing inc base fromPort hc whole dis hj (eq ▸ mateIn)
    have ns : edge (site j) z ≠ edge (site 0) (site 1) := fun h => noAddedMatch h (h ▸ hm)
    simp [hm,nb,ns]
  · by_cases hs : edge (site j) z = edge (site 0) (site 1)
    · have eq : z = site 0 := by rw [eq_edge] at hs; tauto
      have nb := no_rounded_crossing inc base fromPort hc whole dis hj (eq ▸ t0)
      have unmatched := noAddedMatch hs
      rw [hs] at nb ⊢
      simp [nb,unmatched]
    · simp [hm,hs]; split <;> decide

/-- Section 9 property 5 for any set of incoming transfers. At most one
incoming cover arc can be selected at each city. The only possible second
incidence is at the chosen tail, which also meets the transferred side. -/
theorem transfer_degrees (incoming : Corner → Nat) (cap : ∀ j, incoming j ≤ 1) (j : Corner) :
    incoming j + (if j=0 then 1 else 0) ≤ 1 + (if j=0 ∨ j=1 then 1 else 0) := by
  by_cases h : j=0
  · subst j; simpa using cap 0
  · simp [h]; split <;> have := cap j <;> omega

end OrdinaryRequestedSquares
#print axioms OrdinaryRequestedSquares.no_rounded_crossing
#print axioms OrdinaryRequestedSquares.closed_of_two
#print axioms OrdinaryRequestedSquares.handles_requests
#print axioms OrdinaryRequestedSquares.transfer_degrees

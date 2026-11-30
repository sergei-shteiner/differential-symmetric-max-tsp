import WheelProofFlip
import Mathlib.Tactic.Linarith

/-! Global minimization of the deficiency permits a simultaneous checker and
contact flip. The full set of checker-colour transitions participates in the
matching-avoidance estimate when marked gaps are nonconsecutive. -/
namespace DirectEndpoints
open Finset WheelProofCuts WheelProofCircle WheelProofMatching WheelProofFlip
open scoped BigOperators

def minority (d c : ℕ) := min c (d-c)

def improves (lam : ℚ) (C B q C' B' q' : ℕ) : Prop :=
  (C':ℚ)+B'-lam*q' < C+B-lam*q ∨
  ((C':ℚ)+B'-lam*q' = C+B-lam*q ∧ (C'<C ∨ (C'=C ∧ B'<B)))

theorem minority_lipschitz {d c c' : ℕ} (lo : c≤c'+1) (hi : c'≤c+1) :
    minority d c ≤ minority d c'+1 := by unfold minority; omega

theorem flip_improves {lam : ℚ} (nonneg : 0≤lam) (unit : lam≤1)
    {C B q C' B' q' : ℕ} (circle : C'≤C) (matching : B'+1=B) (contacts : q≤q'+1) :
    improves lam C B q C' B' q' := by
  have cp : (C':ℚ)≤C := by exact_mod_cast circle
  have bp : (B':ℚ)+1=B := by exact_mod_cast matching
  have qp : (q:ℚ)≤q'+1 := by exact_mod_cast contacts
  have diff := mul_le_mul_of_nonneg_left qp nonneg
  have le : (C':ℚ)+B'-lam*q' ≤ C+B-lam*q := by nlinarith
  rcases lt_or_eq_of_le le with lt|eq
  · exact Or.inl lt
  · exact Or.inr ⟨eq,by omega⟩

def put {I : Type*} [DecidableEq I] (s : Finset I) (j : I) (value : Bool) :=
  if value then insert j s else s.erase j

theorem put_mem {I : Type*} [DecidableEq I] (s : Finset I) (j k : I) (value : Bool) :
    decide (k ∈ put s j value) = if k=j then value else decide (k∈s) := by
  by_cases h : k=j <;> cases value <;> simp_all [put]

theorem put_card {I : Type*} [DecidableEq I] (s : Finset I) (j : I) (value : Bool) :
    s.card ≤ (put s j value).card+1 ∧ (put s j value).card ≤ s.card+1 := by
  cases value <;> by_cases h : j∈s <;> simp_all [put,card_erase_of_mem,card_insert_of_not_mem] <;> omega

theorem put_subset {I : Type*} [DecidableEq I] {s marks : Finset I} (hs : s⊆marks)
    {j : I} (hj : j∈marks) (value : Bool) : put s j value ⊆ marks := by
  cases value
  · exact (erase_subset j s).trans hs
  · exact insert_subset hj hs

/-- On the incoming and outgoing gaps use an unchanged neighbour as the new
contact colour, if the gap is marked. This is a truth table on actual
subdivided-edge cut sizes. -/
theorem local_flip : ∀ (left x right markL markR cL cR : Bool),
    (left ≠ x ∨ right ≠ x) →
    arcCut markL left (!x) left + arcCut markR (!x) right right +
      (if left≠x ∧ right≠x then 2 else 0) ≤
      arcCut markL left x cL + arcCut markR x right cR := by decide

theorem circle_switch {m n : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m)
    (marks : Finset (Fin (m+1))) (s : Finset (Slots n)) (c : Finset (Fin (m+1)))
    (hc : c⊆ marks) (i : Fin (m+1)) (j : Fin (m+1)) (hj : prev j=i)
    (separate : ¬(i∈marks ∧ j∈marks))
    (boundary : decide (e (prev i)∈s) ≠ decide (e i∈s) ∨
      decide (e j∈s) ≠ decide (e i∈s)) :
    ∃ c' ⊆ marks, minority marks.card c.card ≤ minority marks.card c'.card+1 ∧
       circleCut (cycleArcs e marks) (toggle s (e i)) c' +
        (if decide (e (prev i)∈s) ≠ decide (e i∈s) ∧ decide (e j∈s) ≠ decide (e i∈s)
        then 2 else 0) ≤ circleCut (cycleArcs e marks) s c := by
  classical
  have ji : j≠i := fun h => WheelProofExistence.prev_ne hm j (hj.trans h.symm)
  have pi : prev i ≠ i := WheelProofExistence.prev_ne hm i
  let left := decide (e (prev i)∈s)
  let right := decide (e j∈s)
  let c' := if i∈marks then put c i left else if j∈marks then put c j right else c
  have sub : c'⊆marks := by
    dsimp [c']; split_ifs with hi hj' <;> first | apply put_subset hc (by assumption) | exact hc
  have card : minority marks.card c.card ≤ minority marks.card c'.card+1 := by
    apply minority_lipschitz
    · dsimp [c']; split_ifs <;> first | exact (put_card ..).1 | omega
    · dsimp [c']; split_ifs <;> first | exact (put_card ..).2 | omega
  refine ⟨c',sub,card,?_⟩
  let weight (s₀ : Finset (Slots n)) (c₀ : Finset (Fin (m+1))) (k : Fin (m+1)) :=
    arcCut (decide (k∈marks)) (decide (e (prev k)∈s₀)) (decide (e k∈s₀)) (decide (k∈c₀))
  let newW := weight (toggle s (e i)) c'
  let oldW := weight s c
  let penalty := if left ≠ decide (e i∈s) ∧ right ≠ decide (e i∈s) then 2 else 0
  change (∑ k, newW k) + penalty ≤ ∑ k, oldW k
  have other (k : Fin (m+1)) (ki : k≠i) (kj : k≠j) : newW k = oldW k := by
    have pk : prev k≠i := fun hh => kj ((prevEquiv m).injective (hh.trans hj.symm))
    have keep : decide (k∈c') = decide (k∈c) := by
      dsimp [c']; split_ifs <;> simp [put_mem,ki,kj]
    dsimp [newW,oldW,weight]
    simp only [toggle_mem,Equiv.apply_eq_iff_eq,if_neg pk,if_neg ki,keep]
  have loc : newW i + newW j + penalty ≤ oldW i + oldW j := by
    have base := local_flip left (decide (e i∈s)) right (decide (i∈marks)) (decide (j∈marks))
      (decide (i∈c)) (decide (j∈c)) boundary
    dsimp [newW,oldW,weight,penalty]
    simp only [toggle_mem,Equiv.apply_eq_iff_eq,if_neg pi,if_neg ji,if_pos rfl,hj]
    by_cases hi : i∈marks <;> by_cases hJ : j∈marks
    · exact False.elim (separate ⟨hi,hJ⟩)
    all_goals simpa [c',hi,hJ,put_mem,ji,Ne.symm ji,left,right,arcCut] using base
  let outside := (univ.erase i).erase j
  have same : (∑ k ∈ outside, newW k) = ∑ k ∈ outside, oldW k := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨kj,inside⟩ := mem_erase.mp hk
    exact other k (mem_erase.mp inside).1 kj
  have sum_parts (f : Fin (m+1)→ℕ) :
      (∑ k ∈ outside, f k) + f j + f i = ∑ k, f k := by
    rw [show (∑ k ∈ outside, f k) + f j = ∑ k ∈ univ.erase i, f k from
      sum_erase_add _ _ (mem_erase.mpr ⟨ji,mem_univ _⟩)]
    exact sum_erase_add _ _ (mem_univ i)
  have a := sum_parts newW
  have b := sum_parts oldW
  omega

/-- Both endpoints of every checker-colour change have a noncrossing
matching edge, including when the changing checker gap contains a contact. -/
theorem forced_endpoint {m n : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m)
    (marks : Finset (Fin (m+1))) (π : Equiv.Perm (Slots n)) (s : Finset (Slots n))
    (c : Finset (Fin (m+1))) (hc : c⊆marks) (lam : ℚ) (nonneg : 0≤lam) (unit : lam≤1)
    (i j : Fin (m+1)) (hj : prev j=i) (separate : ¬(i∈marks ∧ j∈marks))
    (boundary : decide (e (prev i)∈s) ≠ decide (e i∈s) ∨ decide (e j∈s) ≠ decide (e i∈s))
    (minimal : ∀ s' c', c'⊆marks → ¬ improves lam (circleCut (cycleArcs e marks) s c)
      (crosses (s.map π.toEmbedding)) (minority marks.card c.card)
      (circleCut (cycleArcs e marks) s' c') (crosses (s'.map π.toEmbedding)) (minority marks.card c'.card)) :
    matchInc π s (e i) = 0 := by
  by_contra bad
  obtain ⟨c',sub,q,circ⟩ := circle_switch e hm marks s c hc i j hj separate boundary
  have matchingEq := flip_match (s.map π.toEmbedding) (π (e i))
  rw [←map_toggle] at matchingEq
  have one : matchInc π s (e i) = 1 := by
    unfold matchInc cross at bad ⊢
    split at bad <;> simp_all
  change crosses ((toggle s (e i)).map π.toEmbedding) + 2*matchInc π s (e i) =
    crosses (s.map π.toEmbedding)+1 at matchingEq
  exact minimal (toggle s (e i)) c' sub (flip_improves nonneg unit (by omega) (by omega) q)

/-- A checker cannot be alone in a checker-colour run, even when one
incident gap contains a contact. This makes endpoints on each side distinct. -/
theorem no_singleton {m n : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m)
    (marks : Finset (Fin (m+1))) (π : Equiv.Perm (Slots n)) (s : Finset (Slots n))
    (c : Finset (Fin (m+1))) (hc : c⊆marks) (lam : ℚ) (nonneg : 0≤lam) (unit : lam≤1)
    (i j : Fin (m+1)) (hj : prev j=i) (separate : ¬(i∈marks ∧ j∈marks))
    (minimal : ∀ s' c', c'⊆marks → ¬ improves lam (circleCut (cycleArcs e marks) s c)
      (crosses (s.map π.toEmbedding)) (minority marks.card c.card)
      (circleCut (cycleArcs e marks) s' c') (crosses (s'.map π.toEmbedding)) (minority marks.card c'.card)) :
    ¬(decide (e (prev i)∈s) ≠ decide (e i∈s) ∧ decide (e j∈s) ≠ decide (e i∈s)) := by
  intro singleton
  obtain ⟨c',sub,q,circ⟩ := circle_switch e hm marks s c hc i j hj separate (Or.inl singleton.1)
  rw [if_pos singleton] at circ
  have matched := flip_match (s.map π.toEmbedding) (π (e i))
  rw [←map_toggle] at matched
  replace matched : crosses ((toggle s (e i)).map π.toEmbedding) ≤ crosses (s.map π.toEmbedding)+1 := by omega
  have cp : (circleCut (cycleArcs e marks) (toggle s (e i)) c' : ℚ)+2 ≤
      circleCut (cycleArcs e marks) s c := by exact_mod_cast circ
  have bp : (crosses ((toggle s (e i)).map π.toEmbedding) : ℚ) ≤ crosses (s.map π.toEmbedding)+1 := by
    exact_mod_cast matched
  have qp : (minority marks.card c.card : ℚ) ≤ minority marks.card c'.card+1 := by exact_mod_cast q
  have qmul := mul_le_mul_of_nonneg_left qp nonneg
  apply minimal _ _ sub
  unfold improves
  rcases lt_or_eq_of_le (by linarith [show lam*(↑(minority marks.card c'.card)+1) =
      lam*(minority marks.card c'.card)+lam by ring] :
      (circleCut (cycleArcs e marks) (toggle s (e i)) c' : ℚ) +
      crosses ((toggle s (e i)).map π.toEmbedding) - lam*minority marks.card c'.card ≤
      circleCut (cycleArcs e marks) s c + crosses (s.map π.toEmbedding) - lam*minority marks.card c.card) with lt|eq
  · exact Or.inl lt
  · exact Or.inr ⟨eq, Or.inl (by omega)⟩

end DirectEndpoints

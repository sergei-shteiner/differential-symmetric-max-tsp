import Std

namespace LiftedSyndrome

def score (pins : List Nat) (odd : Nat → Bool) : Nat :=
  (pins.filter odd).length

def flip (u : Nat) (odd : Nat → Bool) (x : Nat) : Bool :=
  if x = u then !(odd x) else odd x

theorem score_congr (pins : List Nat) {a b : Nat → Bool}
    (h : ∀ x ∈ pins, a x = b x) : score pins a = score pins b := by
  induction pins with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    unfold score at ht ⊢
    cases he : a x <;> simp [List.filter, he, ← hx, ht]

theorem flip_outside (pins : List Nat) (odd : Nat → Bool) (u : Nat)
    (hu : u ∉ pins) : score pins (flip u odd) = score pins odd := by
  apply score_congr
  intro x hx
  have : x ≠ u := fun e => hu (e ▸ hx)
  simp [flip, this]

theorem flip_one (pins : List Nat) (odd : Nat → Bool) (u : Nat)
    (distinct : pins.Nodup) : score pins odd ≤ score pins (flip u odd) + 1 := by
  induction pins with
  | nil => simp [score]
  | cons x xs ih =>
    have ⟨hx, ht⟩ := List.nodup_cons.mp distinct
    by_cases e : x = u
    · subst x
      have same := flip_outside xs odd u hx
      unfold score at same ⊢
      cases b : odd u <;> simp [List.filter, flip, b, same] <;> omega
    · have bound := ih ht
      unfold score at bound ⊢
      cases b : odd x <;> simp [List.filter, flip, e, b] <;> omega

def flipEdges : List (Nat × Nat) → (Nat → Bool) → (Nat → Bool)
  | [], odd => odd
  | (u,v) :: es, odd => flipEdges es (flip v (flip u odd))

/-- Flips can destroy at most one pinned odd vertex per edge when the pins
are independent, for every initial parity function and every list of flips. -/
theorem edge_damage (pins : List Nat) (distinct : pins.Nodup)
    (es : List (Nat × Nat)) (odd : Nat → Bool)
    (indep : ∀ e ∈ es, e.1 ∉ pins ∨ e.2 ∉ pins) :
    score pins odd ≤ score pins (flipEdges es odd) + es.length := by
  induction es generalizing odd with
  | nil => simp [flipEdges]
  | cons e es ih =>
    rcases e with ⟨u,v⟩
    have disj := indep (u,v) (by simp)
    have tail := ih (flip v (flip u odd))
      (fun e he => indep e (by simp [he]))
    have localBound : score pins odd ≤ score pins (flip v (flip u odd)) + 1 := by
      rcases disj with hu | hv
      · have same := flip_outside pins odd u hu
        have bound := flip_one pins (flip u odd) v distinct
        omega
      · rw [flip_outside pins (flip u odd) v hv]
        exact flip_one pins odd u distinct
    simp only [flipEdges, List.length_cons]
    omega

theorem initially_odd (pins : List Nat) (odd : Nat → Bool)
    (h : ∀ x ∈ pins, odd x = true) : score pins odd = pins.length := by
  rw [score_congr pins (b := fun _ => true) h]
  simp [score]

/-- An edge cover projection preserves independence of any set of base vertices. -/
theorem pullback_independent {Base Lift : Type} (project : Lift → Base)
    (baseEdge : Base → Base → Prop) (liftEdge : Lift → Lift → Prop)
    (respectsEdges : ∀ u v, liftEdge u v → baseEdge (project u) (project v))
    (chosen : Base → Prop)
    (indep : ∀ u v, baseEdge u v → chosen u → ¬chosen v) :
    ∀ u v, liftEdge u v → chosen (project u) → ¬chosen (project v) :=
  fun u v huv hu => indep (project u) (project v) (respectsEdges u v huv) hu

end LiftedSyndrome

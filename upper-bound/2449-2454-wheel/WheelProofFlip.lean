import WheelProofMinimal

/-! Flip one genuine labelled checker of the subdivided cycle. Every
ordinary edge incident to that checker uses one of its two circle arcs;
the matching pair containing it uses exactly one further edge. -/
namespace WheelProofFlip
open Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofExistence WheelProofMinimal
open scoped BigOperators

variable {α : Type*} [DecidableEq α] {n : ℕ}

def toggle (s : Finset α) (v : α) := if v ∈ s then s.erase v else insert v s

theorem toggle_mem (s : Finset α) (v x : α) :
    decide (x ∈ toggle s v) = (if x=v then !decide (x ∈ s) else decide (x ∈ s)) := by
  by_cases h : v ∈ s <;> by_cases e : x=v <;> simp_all [toggle]

theorem map_toggle (π : Equiv.Perm α) (s : Finset α) (v : α) :
    (toggle s v).map π.toEmbedding = toggle (s.map π.toEmbedding) (π v) := by
  ext x
  have h := toggle_mem s v (π.symm x)
  have h' := toggle_mem (s.map π.toEmbedding) (π v) x
  simp only [mem_map_equiv] at h' ⊢
  have eq : (π.symm x = v) ↔ x = π v := π.symm_apply_eq
  have ev : decide (π.symm x ∈ toggle s v) = decide (x ∈ toggle (s.map π.toEmbedding) (π v)) := by
    rw [h,h']; by_cases z : x=π v
    · simp [z,eq.mpr z]
    · simp [z,mt eq.mp z]
  exact ⟨fun z => of_decide_eq_true (ev ▸ decide_eq_true z), fun z => of_decide_eq_true (ev.symm ▸ decide_eq_true z)⟩

def matchInc (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (v : Slots n) :=
  cross (pairLabels n (s.map π.toEmbedding) (π v).1)

theorem flip_match (s : Finset (Slots n)) (v : Slots n) :
    crosses (toggle s v) + 2 * cross (pairLabels n s v.1) = crosses s + 1 := by
  obtain ⟨j,b⟩ := v
  have localEq (i : Fin n) :
      cross (pairLabels n (toggle s (j,b)) i) + (if i=j then 2 * cross (pairLabels n s i) else 0) =
      cross (pairLabels n s i) + (if i=j then 1 else 0) := by
    by_cases hi : i=j
    · subst i
      cases b <;> by_cases h : (j,false) ∈ s <;> by_cases h' : (j,true) ∈ s <;>
        simp [cross, pairLabels, toggle, h, h']
    · cases b <;> by_cases h : (j,false) ∈ s <;> by_cases h' : (j,true) ∈ s <;>
        simp [cross, pairLabels, toggle, h, h', hi, Ne.symm hi]
  have h := Finset.sum_congr (rfl : (univ : Finset (Fin n)) = univ) (fun i _ => localEq i)
  simpa [Finset.sum_add_distrib, crosses] using h

def srcCross (m x y c : Bool) := if m then edgeCut x c else edgeCut x y
def dstCross (m x y c : Bool) := if m then edgeCut c y else edgeCut x y

def incident (as ad m x y c : Bool) :=
  (if as then srcCross m x y c else 0) + (if ad then dstCross m x y c else 0)

theorem piece_flip : ∀ (as ad m x y c : Bool), (as && ad) = false →
    arcCut m (if as then !x else x) (if ad then !y else y) c + 2*incident as ad m x y c =
      arcCut m x y c + bit as + bit ad := by decide

def inc {I : Type*} [DecidableEq I] (a : Arcs I n) (s : Finset (Slots n)) (c : Finset I)
    (v : Slots n) (i : I) := incident (decide (a.src i = v)) (decide (a.dst i = v))
      (decide (i ∈ a.marks)) (decide (a.src i ∈ s)) (decide (a.dst i ∈ s)) (decide (i ∈ c))

def prevEquiv (m : ℕ) : Equiv.Perm (Fin (m+1)) where
  toFun := prev
  invFun := Fin.snoc Fin.succ 0
  left_inv i := by induction i using Fin.cases <;> simp [prev]
  right_inv i := by induction i using Fin.lastCases <;> simp [prev]

theorem flip_circle {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m) (marks : Finset (Fin (m+1)))
    (s : Finset (Slots n)) (c : Finset (Fin (m+1))) (v : Slots n) :
    circleCut (cycleArcs e marks) (toggle s v) c + 2*(∑ i, inc (cycleArcs e marks) s c v i) =
      circleCut (cycleArcs e marks) s c + 2 := by
  let a := cycleArcs e marks
  have step (i : Fin (m+1)) := piece_flip (decide (a.src i = v)) (decide (a.dst i = v))
    (decide (i ∈ marks)) (decide (a.src i ∈ s)) (decide (a.dst i ∈ s)) (decide (i ∈ c))
  have nog (i : Fin (m+1)) : (decide (a.src i = v) && decide (a.dst i = v)) = false := by
    by_cases h : a.src i = v
    · have ne : a.dst i ≠ v := fun hh => prev_ne hm i (e.injective (h.trans hh.symm))
      simp [ne]
    · simp [h]
  have combined := Finset.sum_congr (rfl : (univ : Finset (Fin (m+1))) = univ) (fun i _ => step i (nog i))
  have one (p : Fin (m+1) ≃ Slots n) : (∑ i, bit (decide (p i=v))) = 1 := by
    rw [p.sum_comp (fun x => bit (decide (x=v)))]; simp [bit]
  have src : (∑ i, bit (decide (a.src i=v)))=1 := one ((prevEquiv m).trans e)
  have dst : (∑ i, bit (decide (a.dst i=v)))=1 := one e
  change circleCut a (toggle s v) c + 2*(∑ i, inc a s c v i) = circleCut a s c + 2
  simp only [circleCut, inc, toggle_mem, decide_eq_true_eq]
  simp only [sum_add_distrib, ← Finset.mul_sum, src, dst] at combined
  simpa only [Nat.add_assoc, Nat.reduceAdd, decide_eq_true_eq] using combined

theorem cubic_bound {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m) (marks : Finset (Fin (m+1)))
    (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (c : Finset (Fin (m+1)))
    (h : minimal (cycleArcs e marks) π s c) (v : Slots n) :
    (∑ i, inc (cycleArcs e marks) s c v i) + matchInc π s v ≤ 1 := by
  have cm := flip_match (s.map π.toEmbedding) (π v)
  rw [← map_toggle] at cm
  have cc := flip_circle e hm marks s c v
  have minV := h (toggle s v)
  simp only [raw, boundary, asLayer, permute] at minV
  unfold matchInc
  omega

def ordinary {I : Type*} [Fintype I] [DecidableEq I] (a : Arcs I n) (s : Finset (Slots n)) :=
  univ.filter fun i => i ∉ a.marks ∧ decide (a.src i ∈ s) ≠ decide (a.dst i ∈ s)

def endpoint {I : Type*} (a : Arcs I n) (s : Finset (Slots n)) (side : Bool) (i : I) :=
  if decide (a.src i ∈ s) = side then a.src i else a.dst i

def ends {I : Type*} [Fintype I] [DecidableEq I] (a : Arcs I n) (s : Finset (Slots n)) (side : Bool) :=
  (ordinary a s).image (endpoint a s side)

theorem endpoint_side {I : Type*} [Fintype I] [DecidableEq I] {a : Arcs I n} {s : Finset (Slots n)}
    {i : I} (hi : i ∈ ordinary a s) (side : Bool) : decide (endpoint a s side i ∈ s) = side := by
  have ho := (mem_filter.mp hi).2.2
  cases side <;> by_cases l : a.src i ∈ s <;> by_cases r : a.dst i ∈ s <;> simp_all [endpoint]

theorem endpoint_inc {I : Type*} [Fintype I] [DecidableEq I] {a : Arcs I n} {s : Finset (Slots n)}
    {i : I} (hi : i ∈ ordinary a s) (c : Finset I) (side : Bool) :
    1 ≤ inc a s c (endpoint a s side i) i := by
  obtain ⟨hm,diff⟩ := (mem_filter.mp hi).2
  have away : a.src i ≠ a.dst i := fun h => diff (by rw [h])
  cases side <;> by_cases l : a.src i ∈ s <;> by_cases r : a.dst i ∈ s <;>
    simp_all [endpoint, inc, incident, srcCross, dstCross, edgeCut, Ne.symm away]

theorem minimal_endpoints {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m) (marks : Finset (Fin (m+1)))
    (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (c : Finset (Fin (m+1)))
    (h : minimal (cycleArcs e marks) π s c) (side : Bool) :
    (ends (cycleArcs e marks) s side).card = (ordinary (cycleArcs e marks) s).card ∧
    ∀ v ∈ ends (cycleArcs e marks) s side, decide (v ∈ s) = side ∧ matchInc π s v = 0 := by
  let a := cycleArcs e marks
  have lower (v : Slots n) (i : Fin (m+1)) (hi : i ∈ ordinary a s) (hv : v=endpoint a s side i) :
      1 ≤ inc a s c v i := hv ▸ endpoint_inc hi c side
  have cubic (v : Slots n) : (∑ i, inc a s c v i) + matchInc π s v ≤ 1 := cubic_bound e hm marks π s c h v
  constructor
  · apply card_image_of_injOn
    intro i hi j hj eq
    by_contra ne
    let v := endpoint a s side i
    have i1 := lower v i hi rfl
    have j1 := lower v j hj eq
    have sub := Finset.sum_le_sum_of_subset_of_nonneg (f := inc a s c v)
      (subset_univ ({i,j} : Finset (Fin (m+1)))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at sub
    have lim := cubic v
    omega
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    refine ⟨endpoint_side hi side, ?_⟩
    have one := lower (endpoint a s side i) i hi rfl
    have sub := single_le_sum (f := inc a s c (endpoint a s side i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have lim := cubic (endpoint a s side i)
    change matchInc π s (endpoint a s side i) = 0
    omega

end WheelProofFlip

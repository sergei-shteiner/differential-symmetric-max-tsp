import WheelProofCircle

/-! If the explicitly counted failing permutations fit the stated finite
budget, some matching simultaneously avoids every original checker edge
and expands every contact cut. The complement argument permits budgeting
only checker subsets of size at most half the checker population. -/
namespace WheelProofExistence
open Finset WheelProofMatching WheelProofCuts WheelProofCircle
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

def opposite {j : ℕ} (s : Layer (Slots n) j) : Layer (Slots n) (2*n-j) :=
  ⟨s.1ᶜ, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_compl, (mem_powersetCard.mp s.2).2]; simp [Slots, Nat.mul_comm]⟩⟩

theorem crosses_compl (s : Finset (Slots n)) : crosses sᶜ = crosses s := by
  refine sum_congr rfl (fun i _ => ?_)
  by_cases h : (i,false) ∈ s <;> by_cases h' : (i,true) ∈ s <;>
    simp [cross, pairLabels, h, h']

theorem boundary_compl {j : ℕ} (a : Arcs I n) (π : Equiv.Perm (Slots n))
    (s : Layer (Slots n) j) (c : Finset I) :
    boundary a π (opposite s) (a.marks \ c) = boundary a π s c := by
  have m : (permute π (opposite s)).1 = (permute π s).1ᶜ := by
    ext x; simp [permute, opposite, Finset.mem_map_equiv]
  rw [boundary, boundary, m, crosses_compl]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  by_cases mark : i ∈ a.marks <;> by_cases selected : i ∈ c <;>
    by_cases left : a.src i ∈ s.1 <;> by_cases right : a.dst i ∈ s.1 <;>
    simp [opposite, arcCut, edgeCut, mark, selected, left, right]

theorem bad_compl {j : ℕ} (a : Arcs I n) (π : Equiv.Perm (Slots n))
    (s : Layer (Slots n) j) (h : badAt a π s) : badAt a π (opposite s) := by
  obtain ⟨c,hc,hb⟩ := h
  have sub := mem_powerset.mp hc
  refine ⟨a.marks \ c, mem_powerset.mpr sdiff_subset, ?_⟩
  rw [boundary_compl, card_sdiff sub, Nat.sub_sub_self (card_le_card sub), min_comm]
  exact hb

/-- A layer event can restrict its witnesses in any way. To apply the
budget one only needs the union over all layers that could contain them. -/
theorem avoid_layers (B : ℕ → Finset (Equiv.Perm (Slots n))) (forbidden : Finset (Layer (Slots n) 2))
    (budget : (2*n).choose 2 * (∑ j ∈ range (n+1), (B j).card) +
       forbidden.card * (Fintype.card (Equiv.Perm (Slots n)) * n) <
       (2*n).choose 2 * Fintype.card (Equiv.Perm (Slots n))) :
    ∃ π : Equiv.Perm (Slots n), (∀ e ∈ forbidden, permute π e ∉ slotPairs n) ∧
      ∀ j ≤ n, π ∉ B j := by
  classical
  let U := (range (n+1)).biUnion B
  let V := univ.filter (fun π : Equiv.Perm (Slots n) => ∃ e ∈ forbidden, permute π e ∈ slotPairs n)
  have countU : U.card ≤ ∑ j ∈ range (n+1), (B j).card := card_biUnion_le
  have ratV := forbidden_union forbidden
  have countV : (2*n).choose 2 * V.card ≤ forbidden.card * (Fintype.card (Equiv.Perm (Slots n)) * n) := by
    have count {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
        (∑ x : X, (if p x then 1 else 0 : ℚ≥0)) = (univ.filter p).card := by simp
    rw [count] at ratV
    exact_mod_cast ratV
  have less : (U ∪ V).card < Fintype.card (Equiv.Perm (Slots n)) := by
    by_contra! h
    have hu := Nat.mul_le_mul_left ((2*n).choose 2) countU
    have hp := (Nat.mul_le_mul_left ((2*n).choose 2) (h.trans (card_union_le U V)))
    rw [Nat.mul_add] at hp
    omega
  have existsOut : ∃ π : Equiv.Perm (Slots n), π ∉ U ∪ V := by
    by_contra! h
    have all : U ∪ V = univ := by ext x; simp [h x]
    simp [all] at less
  obtain ⟨π,hπ⟩ := existsOut
  have noU : π ∉ U := fun h => hπ (mem_union_left _ h)
  have noV : π ∉ V := fun h => hπ (mem_union_right _ h)
  refine ⟨π, ?_, ?_⟩
  · intro e he hm; apply noV; exact mem_filter.mpr ⟨mem_univ _, e, he, hm⟩
  · intro j hj h; apply noU; exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), h⟩

/-- Counts range over all labelled checker permutations, with no independence
assumption between the graph being simple and being an amplifier. -/
theorem exists_from_budget (a : Arcs I n) (forbidden : Finset (Layer (Slots n) 2))
    (budget : (2*n).choose 2 * (∑ j ∈ range (n+1), (failingPerms (j := j) a).card) +
       forbidden.card * (Fintype.card (Equiv.Perm (Slots n)) * n) <
       (2*n).choose 2 * Fintype.card (Equiv.Perm (Slots n))) :
    ∃ π : Equiv.Perm (Slots n), (∀ e ∈ forbidden, permute π e ∉ slotPairs n) ∧
      ∀ (j : ℕ) (s : Layer (Slots n) j) (c : Finset I), c ⊆ a.marks →
        min c.card (a.marks.card-c.card) ≤ boundary a π s c := by
  classical
  obtain ⟨π, avoid, noB⟩ := avoid_layers (fun j => failingPerms (j := j) a) forbidden budget
  refine ⟨π, avoid, ?_⟩
  have half {j : ℕ} (hj : j ≤ n) (s : Layer (Slots n) j) : ¬badAt a π s := by
    intro hb; apply noB j hj
    exact mem_filter.mpr ⟨mem_univ _, s, hb⟩
  intro j s c sub
  by_contra! hb
  have bad : badAt a π s := ⟨c, mem_powerset.mpr sub, hb⟩
  by_cases h : j ≤ n
  · exact half h s bad
  · exact half (by omega) (opposite s) (bad_compl a π s bad)

theorem prev_ne {m : ℕ} (hm : 0 < m) (i : Fin (m+1)) : prev i ≠ i := by
  induction i using Fin.cases with
  | zero => intro h; have v := congrArg Fin.val h; change m = 0 at v; omega
  | succ i => intro h; have v := congrArg Fin.val h; change i.val = i.val+1 at v; omega

def checkerEdge {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0 < m) (i : Fin (m+1)) : Layer (Slots n) 2 :=
  ⟨{e (prev i), e i}, mem_powersetCard.mpr ⟨subset_univ _, by simp [e.injective.ne (prev_ne hm i)]⟩⟩

def forbiddenEdges {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0 < m) (marks : Finset (Fin (m+1))) :=
  (univ \ marks).image (checkerEdge e hm)

theorem forbidden_card {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0 < m) (marks : Finset (Fin (m+1))) :
    (forbiddenEdges e hm marks).card ≤ m+1 - marks.card := by
  calc
    _ ≤ (univ \ marks).card := card_image_le
    _ = _ := by simp [card_sdiff (subset_univ _)]

/-- A concrete ordered checker cycle: the only forbidden matches are exactly
its unsubdivided arcs. The conclusion quantifies over every checker subset
and every contact subset and permits no duplicated original checker edge. -/
theorem exists_wheel {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0 < m)
    (marks : Finset (Fin (m+1)))
    (budget : (2*n).choose 2 * (∑ j ∈ range (n+1),
      (failingPerms (j := j) (cycleArcs e marks)).card) +
      (m+1-marks.card) * (Fintype.card (Equiv.Perm (Slots n)) * n) <
      (2*n).choose 2 * Fintype.card (Equiv.Perm (Slots n))) :
    ∃ π : Equiv.Perm (Slots n),
      (∀ i ∉ marks, permute π (checkerEdge e hm i) ∉ slotPairs n) ∧
      ∀ (j : ℕ) (s : Layer (Slots n) j) (c : Finset (Fin (m+1))), c ⊆ marks →
        min c.card (marks.card-c.card) ≤ boundary (cycleArcs e marks) π s c := by
  have hc := Nat.mul_le_mul_right (Fintype.card (Equiv.Perm (Slots n)) * n) (forbidden_card e hm marks)
  obtain ⟨π,avoid,expand⟩ := exists_from_budget (cycleArcs e marks) (forbiddenEdges e hm marks)
    ((Nat.add_le_add_left hc _).trans_lt budget)
  refine ⟨π, ?_, expand⟩
  intro i hi
  apply avoid
  exact mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _,hi⟩, rfl⟩

end WheelProofExistence

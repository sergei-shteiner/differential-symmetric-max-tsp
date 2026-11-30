import WheelProofExistence
import Mathlib.Data.Finset.Max

/-! Minimal witnesses for the density-6.4 two-regime argument. Minimising
checker colours may move the witness to a different cardinality layer.
Only the union across all such layers is used below. -/
namespace WheelProofMinimal
open Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofExistence
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

def asLayer (s : Finset (Slots n)) : Layer (Slots n) s.card :=
  ⟨s, mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩

def raw (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (c : Finset I) :=
  boundary a π (asLayer s) c

def minimal (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (c : Finset I) :=
  ∀ x : Finset (Slots n), raw a π s c ≤ raw a π x c

def witness (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (c : Finset I) :=
  c ⊆ a.marks ∧ raw a π s c < min c.card (a.marks.card-c.card) ∧ minimal a π s c

theorem raw_boundary {j : ℕ} (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) j)
    (c : Finset I) : raw a π s.1 c = boundary a π s c := rfl

theorem raw_compl (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (c : Finset I) :
    raw a π sᶜ (a.marks \ c) = raw a π s c := boundary_compl a π (asLayer s) c

theorem witness_compl (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Finset (Slots n))
    (c : Finset I) (h : witness a π s c) : witness a π sᶜ (a.marks \ c) := by
  refine ⟨sdiff_subset, ?_, ?_⟩
  · rw [raw_compl, card_sdiff h.1, Nat.sub_sub_self (card_le_card h.1), min_comm]
    exact h.2.1
  · intro x
    rw [raw_compl]
    have w := raw_compl a π xᶜ c
    rw [compl_compl] at w
    rw [w]; exact h.2.2 xᶜ

noncomputable def restricted (a : Arcs I n) (j : ℕ) (high : Bool) : Finset (Equiv.Perm (Slots n)) := by
  classical
  exact univ.filter fun π => ∃ s : Layer (Slots n) j, ∃ c : Finset I, witness a π s.1 c ∧
    decide (2*n ≤ 64 * crosses (permute π s).1) = high

theorem hit_some_layer {j : ℕ} (a : Arcs I n) (π : Equiv.Perm (Slots n)) (s : Layer (Slots n) j)
    (hb : badAt a π s) : ∃ l ≤ n, ∃ high : Bool, π ∈ restricted a l high := by
  classical
  obtain ⟨c,hc,h⟩ := hb
  obtain ⟨v, _, hv⟩ := (univ : Finset (Finset (Slots n))).exists_min_image (fun x => raw a π x c)
    ⟨s.1, mem_univ _⟩
  have w : witness a π v c := ⟨mem_powerset.mp hc,
    lt_of_le_of_lt (hv s.1 (mem_univ _)) h, fun x => hv x (mem_univ _)⟩
  have put (v : Finset (Slots n)) (c : Finset I) (w : witness a π v c) (sz : v.card ≤ n) :
      ∃ l ≤ n, ∃ high : Bool, π ∈ restricted a l high := by
    let t := asLayer v
    refine ⟨v.card,sz,decide (2*n ≤ 64 * crosses (permute π t).1),?_⟩
    exact mem_filter.mpr ⟨mem_univ _, t, c, w, rfl⟩
  by_cases small : v.card ≤ n
  · exact put v c w small
  · apply put vᶜ (a.marks \ c) (witness_compl a π v c w)
    rw [card_compl]; have card : Fintype.card (Slots n)=2*n := by simp [Slots, Nat.mul_comm]
    omega

/-- The high/low bounds need only certify *minimizing* witnesses in their
own layers. This conclusion nevertheless quantifies over every graph cut. -/
theorem exists_restricted {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0 < m)
    (marks : Finset (Fin (m+1)))
    (budget : (2*n).choose 2 * (∑ j ∈ range (n+1),
      ((restricted (cycleArcs e marks) j true).card + (restricted (cycleArcs e marks) j false).card)) +
      (m+1-marks.card) * (Fintype.card (Equiv.Perm (Slots n)) * n) <
      (2*n).choose 2 * Fintype.card (Equiv.Perm (Slots n))) :
    ∃ π : Equiv.Perm (Slots n),
      (∀ i ∉ marks, permute π (checkerEdge e hm i) ∉ slotPairs n) ∧
      ∀ (j : ℕ) (s : Layer (Slots n) j) (c : Finset (Fin (m+1))), c ⊆ marks →
        min c.card (marks.card-c.card) ≤ boundary (cycleArcs e marks) π s c := by
  classical
  let a := cycleArcs e marks
  let B j := restricted a j true ∪ restricted a j false
  have counts : (∑ j ∈ range (n+1), (B j).card) ≤ ∑ j ∈ range (n+1),
      ((restricted a j true).card+(restricted a j false).card) := sum_le_sum fun _ _ => card_union_le _ _
  have fc := Nat.mul_le_mul_right (Fintype.card (Equiv.Perm (Slots n)) * n) (forbidden_card e hm marks)
  obtain ⟨π,avoid,clean⟩ := avoid_layers B (forbiddenEdges e hm marks)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ counts) fc).trans_lt budget)
  refine ⟨π, ?_, ?_⟩
  · intro i hi; apply avoid; exact mem_image.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _,hi⟩, rfl⟩
  · intro j s c sub
    by_contra! h
    obtain ⟨l,hl,hi,hreg⟩ := hit_some_layer a π s ⟨c,mem_powerset.mpr sub,h⟩
    apply clean l hl
    cases hi
    · exact mem_union_right _ hreg
    · exact mem_union_left _ hreg

end WheelProofMinimal

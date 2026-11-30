import WheelProofFlip
import WheelProofSampler
import WheelRows64

/-! Conditional high-crossing probabilities as sums over the raw matching
space, with explicit crossing endpoints on either side of a checker cut. -/
namespace WheelProofHigh
open Finset LocalCut WheelProofMatching WheelProofSampler WheelProofCuts WheelProofMinimal WheelProofFlip WheelProofCircle
open scoped BigOperators
set_option maxHeartbeats 250000

variable {A B : Type*} [Fintype A] [Fintype B]

def L (f : Matching (A ⊕ B)) : Finset A := univ.filter fun x => (f.1 (.inl x)).isRight

def R (f : Matching (A ⊕ B)) : Finset B := univ.filter fun x => (f.1 (.inr x)).isLeft

theorem ids (f : Matching (A ⊕ B)) : hasEndpoints (L f) (R f) f := by
  constructor <;> intro x <;> simp [L,R]

theorem equal_counts (f : Matching (A ⊕ B)) : (L f).card = (R f).card := by
  let g (x : A ⊕ B) := (if x.isLeft && (f.1 x).isRight then 1 else 0 : ℕ)
  let h (x : A ⊕ B) := (if x.isRight && (f.1 x).isLeft then 1 else 0 : ℕ)
  have rev : (∑ x, g x) = ∑ x, h x := Fintype.sum_equiv f.1 _ _ (fun x => by
    simp only [g,h,f.2.1,Bool.and_comm])
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at rev
  simpa [g,h,L,R] using rev

variable [DecidableEq A] [DecidableEq B]

noncomputable def enum (U : Finset A) (V : Finset B) (b : ℕ) : Finset (Matching (A ⊕ B)) := by
  classical
  exact univ.filter fun f => (L f, R f) ∈ (U.powersetCard b).product (V.powersetCard b)

theorem count_semantics (U : Finset A) (V : Finset B) (b : ℕ) :
    matchingCount U V b = (enum U V b).card := by
  classical
  have point (p : Finset A × Finset B) (f : Matching (A ⊕ B)) :
      (L f,R f)=p ↔ hasEndpoints p.1 p.2 f := by
    constructor
    · rintro rfl; exact ids f
    · intro z
      have w := unique_endpoints (L f) p.1 (R f) p.2 f (ids f) z
      exact Prod.ext w.1 w.2
  have multiplicity (p : Finset A × Finset B) : fibreSize p.1 p.2 =
      (univ.filter (fun f : Matching (A ⊕ B) => (L f,R f)=p)).card := by
    unfold fibreSize
    let V := univ.filter (fun f : Matching (A ⊕ B) => (L f,R f)=p)
    have mem (f : Matching (A ⊕ B)) : f ∈ V ↔ hasEndpoints p.1 p.2 f := by
      change (_ ∈ Finset.filter _ _ ↔ _); rw [mem_filter]; exact (and_iff_right (mem_univ _)).trans (point p f)
    let key := fun f : Matching (A ⊕ B) => hasEndpoints p.1 p.2 f
    have any (inst : Fintype (Subtype key)) : @Fintype.card (Subtype key) inst = V.card :=
      @Fintype.card_of_subtype _ key V mem inst
    exact any _
  calc
    _ = ∑ p ∈ (U.powersetCard b).product (V.powersetCard b),
        (univ.filter (fun f : Matching (A ⊕ B) => (L f,R f)=p)).card := sum_congr rfl (fun p _ => multiplicity p)
    _ = _ := sum_card_fiberwise_eq_card_filter univ _ (fun f : Matching (A ⊕ B) => (L f,R f))

omit [DecidableEq A] [DecidableEq B] in
theorem pmem (U : Finset A) (V : Finset B) (b : ℕ) (f : Matching (A ⊕ B)) :
    (L f,R f) ∈ (U.powersetCard b).product (V.powersetCard b) ↔
      (L f).card=b ∧ L f ⊆ U ∧ R f ⊆ V := by
  constructor
  · intro h; obtain ⟨u,v⟩ := Finset.mem_product.mp h
    exact ⟨(mem_powersetCard.mp u).2,(mem_powersetCard.mp u).1,(mem_powersetCard.mp v).1⟩
  · rintro ⟨sz,u,v⟩; exact Finset.mem_product.mpr ⟨mem_powersetCard.mpr ⟨u,sz⟩,
      mem_powersetCard.mpr ⟨v,(equal_counts f).symm.trans sz⟩⟩

/-- The two populations counted by `conditional_high` are precisely all
uniform involutions at this crossing count, with or without disjointness. -/
theorem count_high (S : Finset A) (T : Finset B) (b j : ℕ) (sj : S.card=j) (tj : T.card=j)
    (a0 : 0 < Fintype.card A) (b0 : 0 < Fintype.card B)
    (hi : Fintype.card A + Fintype.card B ≤ 64*b) :
    ((univ.filter (fun f : Matching (A ⊕ B) => (L f).card=b ∧ Disjoint (L f) S ∧ Disjoint (R f) T)).card)*1024^j ≤
    ((univ.filter (fun f : Matching (A ⊕ B) => (L f).card=b)).card)*961^j := by
  classical
  by_cases bs : b ≤ Fintype.card A
  · by_cases bt : b ≤ Fintype.card B
    · have h := conditional_high S T b j sj tj bs bt a0 b0 hi
      rw [count_semantics, count_semantics] at h
      have left : enum (univ \ S) (univ \ T) b =
          univ.filter (fun f : Matching (A ⊕ B) => (L f).card=b ∧ Disjoint (L f) S ∧ Disjoint (R f) T) := by
        apply Finset.ext; intro f
        simp only [enum,mem_filter,mem_univ,true_and]
        rw [pmem]
        simp [subset_sdiff]
      have right : enum (univ : Finset A) (univ : Finset B) b =
          univ.filter (fun f : Matching (A ⊕ B) => (L f).card=b) := by
        apply Finset.ext; intro f; simp only [enum,mem_filter,mem_univ,true_and]
        rw [pmem]; simp
      simpa only [left,right] using h
    · have none (f : Matching (A⊕B)) : (L f).card ≠ b := by rw [equal_counts]; exact fun h => bt (h ▸ (R f).card_le_univ)
      simp [none]
  · have none (f : Matching (A⊕B)) : (L f).card ≠ b := fun h => bs (h ▸ (L f).card_le_univ)
    simp [none]

end WheelProofHigh

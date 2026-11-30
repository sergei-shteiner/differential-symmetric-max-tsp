import WheelProofHigh

/-! The endpoint law on the two abstract vertex types is applied to the
actual selected and unselected vertices of each checker subset. -/
namespace WheelPartition
open Finset WheelProofMatching WheelProofCuts WheelProofCircle WheelProofMinimal WheelProofFlip
open WheelProofSampler WheelProofHigh LocalCut
variable {n : ℕ}
abbrev split (s : Finset (Slots n)) := Equiv.sumCompl (fun x => x ∈ s)
def pulled (s : Finset (Slots n)) (π : Equiv.Perm (Slots n)) :=
  relabel (split s).symm (sample π)

theorem left_iff (s : Finset (Slots n)) (π : Equiv.Perm (Slots n)) (x : ↥s) :
    x ∈ L (pulled s π) ↔ (sample π).1 x.val ∉ s := by
  change _ ∈ (univ.filter _) ↔ _
  simp only [mem_filter,mem_univ,true_and]
  change ((split s).symm ((sample π).1 x.val)).isRight = true ↔ _
  by_cases h : (sample π).1 x.val ∈ s <;>
    simp [split,Equiv.sumCompl_apply_symm_of_pos,Equiv.sumCompl_apply_symm_of_neg,h]

theorem right_iff (s : Finset (Slots n)) (π : Equiv.Perm (Slots n)) (x : {v // v ∉ s}) :
    x ∈ R (pulled s π) ↔ (sample π).1 x.val ∈ s := by
  change _ ∈ (univ.filter _) ↔ _
  simp only [mem_filter,mem_univ,true_and]
  change ((split s).symm ((sample π).1 x.val)).isLeft = true ↔ _
  by_cases h : (sample π).1 x.val ∈ s <;>
    simp [split,Equiv.sumCompl_apply_symm_of_pos,Equiv.sumCompl_apply_symm_of_neg,h]

theorem left_count (s : Finset (Slots n)) (π : Equiv.Perm (Slots n)) :
    (L (pulled s π)).card = crosses (permute π (asLayer s)).1 := by
  rw [← sample_cross]
  let f := sample π
  have eq : L (pulled s π) = (univ.filter (fun x : Slots n => f.1 x ∉ s)).subtype (fun x => x ∈ s) := by
    ext i
    simpa [f] using (left_iff s π i)
  rw [eq,card_subtype]
  change _ = ∑ x : Slots n, (if x ∈ s ∧ f.1 x ∉ s then 1 else 0)
  rw [Finset.sum_boole]
  apply congrArg Finset.card
  ext x
  simp [and_comm]

theorem match_ok (s : Finset (Slots n)) (π : Equiv.Perm (Slots n)) (v : Slots n)
    (w : matchInc π s v=0) : ((sample π).1 v ∈ s ↔ v ∈ s) := by
  obtain ⟨⟨i,b⟩,eq⟩ := π.symm.surjective v
  subst v
  change (π.symm (flipSlot (π (π.symm (i,b)))) ∈ s ↔ π.symm (i,b) ∈ s)
  simp only [Equiv.apply_symm_apply]
  change cross (pairLabels n (s.map π.toEmbedding) (π (π.symm (i,b))).1) = 0 at w
  simp only [Equiv.apply_symm_apply,cross,pairLabels,Finset.mem_map_equiv] at w
  cases b <;> simp [flipSlot] <;>
    by_cases x : π.symm (i,false) ∈ s <;> by_cases y : π.symm (i,true) ∈ s <;> simp_all

variable {I : Type*} [Fintype I] [DecidableEq I]
def banL (a : Arcs I n) (s : Finset (Slots n)) := (ends a s true).subtype (fun x => x∈s)
def banR (a : Arcs I n) (s : Finset (Slots n)) := (ends a s false).subtype (fun x => x∉s)

theorem sizes (s : Finset (Slots n)) :
    Fintype.card (↥s)=s.card ∧ Fintype.card {v : Slots n // v∉s}=2*n-s.card := by
  have h : Fintype.card {x // x∈s}=s.card := Fintype.card_coe s
  refine ⟨h,?_⟩
  rw [Fintype.card_subtype_compl (fun x => x∈s),h]
  simp [Slots,Nat.mul_comm]

theorem avoids {m : ℕ} (e : Fin (m+1) ≃ Slots n) (hm : 0<m) (marks : Finset (Fin (m+1)))
    (π : Equiv.Perm (Slots n)) (s : Finset (Slots n)) (c : Finset (Fin (m+1)))
    (h : minimal (cycleArcs e marks) π s c) :
    let a := cycleArcs e marks
    (banL a s).card=(ordinary a s).card ∧ (banR a s).card=(ordinary a s).card ∧
    Disjoint (L (pulled s π)) (banL a s) ∧ Disjoint (R (pulled s π)) (banR a s) := by
  let a := cycleArcs e marks
  obtain ⟨l,la⟩ := minimal_endpoints e hm marks π s c h true
  obtain ⟨r,ra⟩ := minimal_endpoints e hm marks π s c h false
  have lsub : ∀ x ∈ ends a s true, x∈s := fun x hx => of_decide_eq_true (la x hx).1
  have rsub : ∀ x ∈ ends a s false, x∉s := fun x hx => of_decide_eq_false (ra x hx).1
  dsimp only
  refine ⟨?_,?_,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  · simpa only [banL,Finset.card_subtype,Finset.filter_true_of_mem lsub] using l
  · simpa only [banR,Finset.card_subtype,Finset.filter_true_of_mem rsub] using r
  · intro x cross banned
    have tied := match_ok s π x (la _ (by simpa [banL] using banned)).2
    exact (left_iff s π x).mp cross (tied.mpr x.property)
  · intro x cross banned
    have tied := match_ok s π x (ra _ (by simpa [banR] using banned)).2
    exact x.property (tied.mp ((right_iff s π x).mp cross))
end WheelPartition

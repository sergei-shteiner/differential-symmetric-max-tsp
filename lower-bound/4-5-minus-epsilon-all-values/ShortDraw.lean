import ShortSigned
import LayerMatching

/-! Extract the actual partial matching of cities from the Birkhoff
permutation, and identify its two incidence counts with finite sums. -/
namespace CappedShortDraw
open LayerMatching CappedShortLaw
open Finset
open scoped BigOperators

abbrev Choice (n : ℕ) := Equiv.Perm (Fin n ⊕ Fin n)
abbrev Layers (n L : ℕ) := Fin n → Fin L

private def pairs {n : ℕ} (σ : Choice n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => selected σ ij.1 ij.2)

private noncomputable def arcs {n : ℕ} (σ : Choice n) : List (ℕ × ℕ) :=
  (pairs σ).toList.map (fun ij => (ij.1.val,ij.2.val))

private theorem lift_mem {n : ℕ} (σ : Choice n) (e : ℕ×ℕ) :
    e ∈ arcs σ ↔ ∃ i j : Fin n, selected σ i j ∧ i.val=e.1 ∧ j.val=e.2 := by
  constructor
  · intro mem
    obtain ⟨⟨i,j⟩,hp,h⟩ := List.mem_map.mp mem
    have hs : selected σ i j := by simpa [pairs,Finset.mem_toList] using hp
    exact ⟨i,j,hs,congrArg Prod.fst h,congrArg Prod.snd h⟩
  · rintro ⟨i,j,h,ei,ej⟩
    exact List.mem_map.mpr ⟨(i,j),by simpa [pairs,Finset.mem_toList],Prod.ext ei ej⟩

private theorem nd_ends {n : ℕ} (σ : Choice n) :
    ((arcs σ).map Prod.fst).Nodup ∧ ((arcs σ).map Prod.snd).Nodup := by
  have H (p : Fin n × Fin n) (hp : p ∈ (pairs σ).toList) : selected σ p.1 p.2 := by
    simpa [pairs,Finset.mem_toList] using hp
  constructor
  · simp only [arcs,List.map_map,Function.comp_def]
    apply (pairs σ).nodup_toList.map_on
    rintro ⟨i,j⟩ hp ⟨k,l⟩ hq (h : i.val=k.val)
    have eq := Fin.ext h; subst k
    exact Prod.ext rfl ((endpoints_unique σ).1 i j l (H _ hp) (H _ hq))
  · simp only [arcs,List.map_map,Function.comp_def]
    apply (pairs σ).nodup_toList.map_on
    rintro ⟨i,j⟩ hp ⟨k,l⟩ hq (h : j.val=l.val)
    have eq := Fin.ext h; subst l
    exact Prod.ext ((endpoints_unique σ).2 i k j (H _ hp) (H _ hq)) rfl

private theorem count_unique {T : Type*} [Fintype T] [DecidableEq T] (p : T → Prop)
    [DecidablePred p] (unique : ∀ a b, p a → p b → a=b) (ls : List ℕ)
    (i : ℕ) (nd : ls.Nodup) (hit : i ∈ ls ↔ ∃ a, p a) :
    ls.count i = ∑ a, if p a then 1 else 0 := by
  classical
  by_cases yes : ∃ a, p a
  · obtain ⟨a,ha⟩ := yes
    rw [List.count_eq_one_of_mem nd (hit.mpr ⟨a,ha⟩),Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ ne; exact if_neg (fun hb => ne (unique _ _ hb ha))
    · simp
  · rw [List.count_eq_zero_of_not_mem (fun mem => yes (hit.mp mem))]
    symm; exact Finset.sum_eq_zero (fun b _ => if_neg (fun hb => yes ⟨b,hb⟩))

private theorem count_source {n : ℕ} (σ : Choice n) (i : Fin n) :
    ((arcs σ).map Prod.fst).count i.val = ∑ j, if selected σ i j then 1 else 0 := by
  apply count_unique _ (fun j k => (endpoints_unique σ).1 i j k) _ _ (nd_ends σ).1
  constructor
  · intro h
    obtain ⟨e,he,equal⟩ := List.mem_map.mp h
    obtain ⟨k,j,sel,ei,_⟩ := (lift_mem σ e).mp he
    exact ⟨j,Fin.ext (ei.trans equal) ▸ sel⟩
  · rintro ⟨j,sel⟩
    exact List.mem_map.mpr ⟨(i.val,j.val),(lift_mem _ _).mpr ⟨i,j,sel,rfl,rfl⟩,rfl⟩

private theorem count_target {n : ℕ} (σ : Choice n) (j : Fin n) :
    ((arcs σ).map Prod.snd).count j.val = ∑ i, if selected σ i j then 1 else 0 := by
  apply count_unique _ (fun i k => (endpoints_unique σ).2 i k j) _ _ (nd_ends σ).2
  constructor
  · intro h
    obtain ⟨e,he,equal⟩ := List.mem_map.mp h
    obtain ⟨i,k,sel,_,ej⟩ := (lift_mem σ e).mp he
    exact ⟨i,Fin.ext (ej.trans equal) ▸ sel⟩
  · rintro ⟨i,sel⟩
    exact List.mem_map.mpr ⟨(i.val,j.val),(lift_mem _ _).mpr ⟨i,j,sel,rfl,rfl⟩,rfl⟩

/-- Assign an empty set of arcs to atoms of mass zero. Positive atoms consist
of edges of positive marginal, so every retained edge is a valid layer step. -/
noncomputable def draw {n L : ℕ} (w : ℕ → ℕ → ℤ) (x : Layers n L)
    (f : Choice n → ℚ) (y : Fin n → Fin n → ℚ) (nn : ∀ σ, 0 ≤ f σ)
    (marginal : ∀ i j, (∑ σ, if selected σ i j then f σ else 0) = y i j)
    (legal : ∀ i j : Fin n, 0 < y i j → (x i).val+1=(x j).val ∧ w i j = 0)
    (σ : Choice n) : Draw n L w where
  layer := fun v => if h : v < n then (x ⟨v,h⟩).val else 0
  levels := fun v hv => by simpa only [dif_pos hv] using (x ⟨v,hv⟩).isLt
  arcs := if 0 < f σ then arcs σ else []
  sources := by split <;> first | exact (nd_ends σ).1 | exact List.nodup_nil
  targets := by split <;> first | exact (nd_ends σ).2 | exact List.nodup_nil
  valid := by
    intro e he
    split at he
    · rename_i pos
      obtain ⟨i,j,sel,src,tgt⟩ := (lift_mem σ e).mp he
      have value : f σ ≤ y i j := by
        rw [← marginal]
        have b := Finset.single_le_sum (s := Finset.univ)
          (f := fun t => if selected t i j then f t else 0)
          (fun t _ => by dsimp only; split <;> first | exact nn _ | exact le_rfl) (Finset.mem_univ σ)
        exact (show f σ = (if selected σ i j then f σ else 0) from (if_pos sel).symm) ▸ b
      obtain ⟨rank,cheap⟩ := legal i j (lt_of_lt_of_le pos value)
      rw [← src,← tgt]; exact ⟨i.isLt,j.isLt,by simpa only [dif_pos i.isLt,dif_pos j.isLt] using rank,cheap⟩
    · simp at he

theorem layer_draw {n L} (w) (x : Layers n L) (f y nn marginal legal) (σ : Choice n) (i : Fin n) :
    (draw w x f y nn marginal legal σ).layer i = (x i).val := by simp [draw,i.isLt]

/-- Mass-weighted number of outgoing selected edges, conditional on labels. -/
theorem source_mass {n L} (w) (x : Layers n L) (f y nn marginal legal) (i : Fin n) :
    (∑ σ, f σ * ((((draw w x f y nn marginal legal σ).arcs.map Prod.fst).count i.val : ℕ) : ℚ))
      = ∑ j, y i j := by
  classical
  have pw (σ : Choice n) : f σ * ((((draw w x f y nn marginal legal σ).arcs.map Prod.fst).count i.val : ℕ) : ℚ) =
      ∑ j, if selected σ i j then f σ else 0 := by
    by_cases h : 0 < f σ
    · simp only [draw,if_pos h,count_source,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        Finset.mul_sum,mul_ite,mul_one,mul_zero]
    · have eq : f σ = 0 := le_antisymm (le_of_not_gt h) (nn _)
      simp [eq]
  simp only [pw]; rw [Finset.sum_comm]; simp only [marginal]

theorem target_mass {n L} (w) (x : Layers n L) (f y nn marginal legal) (j : Fin n) :
    (∑ σ, f σ * ((((draw w x f y nn marginal legal σ).arcs.map Prod.snd).count j.val : ℕ) : ℚ))
      = ∑ i, y i j := by
  classical
  have pw (σ : Choice n) : f σ * ((((draw w x f y nn marginal legal σ).arcs.map Prod.snd).count j.val : ℕ) : ℚ) =
      ∑ i, if selected σ i j then f σ else 0 := by
    by_cases h : 0 < f σ
    · simp only [draw,if_pos h,count_target,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
        Finset.mul_sum,mul_ite,mul_one,mul_zero]
    · have eq : f σ = 0 := le_antisymm (le_of_not_gt h) (nn _)
      simp [eq]
  simp only [pw]; rw [Finset.sum_comm]; simp only [marginal]

end CappedShortDraw
#print axioms CappedShortDraw.layer_draw
#print axioms CappedShortDraw.source_mass
#print axioms CappedShortDraw.target_mass
